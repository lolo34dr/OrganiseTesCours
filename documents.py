"""Course documents: structured rich text, SQLite storage and portable exports.

No third-party packages are required. DOCX export implements a small, explicit
subset of Office Open XML. DOCX import retains text and simple formatting only.
"""
import datetime
import html
import json
from pathlib import Path
import re
import sqlite3
import tkinter as tk
from tkinter import colorchooser, filedialog, font, messagebox, ttk
from xml.etree import ElementTree as ET
import zipfile


DEFAULT_STYLE = {'family': 'Arial', 'size': 12, 'bold': False, 'italic': False,
                 'underline': False, 'strike': False, 'color': '#24324b',
                 'highlight': '#ffffff', 'align': 'left'}


def ensure_schema(conn):
    conn.execute('''CREATE TABLE IF NOT EXISTS documents (
        id INTEGER PRIMARY KEY, course_id INTEGER NOT NULL, title TEXT NOT NULL,
        content TEXT NOT NULL, updated_at TEXT NOT NULL)''')
    conn.execute('CREATE INDEX IF NOT EXISTS documents_course ON documents(course_id)')
    conn.commit()


def normalize_document(value):
    """Validate untrusted imports before they reach Tk, SQL or an exporter."""
    if not isinstance(value, dict) or value.get('version') != 1:
        raise ValueError('Format de document non reconnu (version 1 attendue).')
    runs = value.get('runs')
    if not isinstance(runs, list) or len(runs) > 50000:
        raise ValueError('Document invalide ou trop complexe.')
    result, length = [], 0
    for run in runs:
        if not isinstance(run, dict) or not isinstance(run.get('text'), str):
            raise ValueError('Contenu de document invalide.')
        text = run['text']
        length += len(text)
        if length > 2_000_000 or '\x00' in text:
            raise ValueError('Document trop volumineux ou contenant des caractères invalides.')
        raw = run.get('style', {})
        if not isinstance(raw, dict):
            raise ValueError('Mise en forme invalide.')
        style = dict(DEFAULT_STYLE)
        for key in ('bold', 'italic', 'underline', 'strike'):
            style[key] = bool(raw.get(key, False))
        size = raw.get('size', 12)
        if not isinstance(size, int) or isinstance(size, bool) or not 6 <= size <= 96:
            raise ValueError('La taille de police doit être comprise entre 6 et 96.')
        style['size'] = size
        family = raw.get('family', 'Arial')
        if not isinstance(family, str) or not family.strip() or len(family) > 100:
            raise ValueError('Nom de police invalide.')
        style['family'] = family
        for key in ('color', 'highlight'):
            color = raw.get(key, DEFAULT_STYLE[key])
            if not isinstance(color, str) or not re.fullmatch(r'#[0-9a-fA-F]{6}', color):
                raise ValueError('Couleur invalide.')
            style[key] = color
        if raw.get('align', 'left') not in ('left', 'center', 'right', 'justify'):
            raise ValueError('Alignement invalide.')
        style['align'] = raw.get('align', 'left')
        if text:
            if result and result[-1]['style'] == style:
                result[-1]['text'] += text
            else:
                result.append({'text': text, 'style': style})
    return {'version': 1, 'runs': result}


def store_document(conn, course_id, title, content, document_id=None):
    title = title.strip()
    if not title or len(title) > 200:
        raise ValueError('Le titre doit contenir entre 1 et 200 caractères.')
    content = normalize_document(content)
    if not conn.execute('SELECT 1 FROM courses WHERE id=?', (course_id,)).fetchone():
        raise ValueError('Le cours associé a été supprimé.')
    timestamp = datetime.datetime.now(datetime.timezone.utc).isoformat(timespec='seconds')
    with conn:
        if document_id is None:
            cursor = conn.execute('INSERT INTO documents(course_id,title,content,updated_at) VALUES(?,?,?,?)',
                                  (course_id, title, json.dumps(content, ensure_ascii=False), timestamp))
            return cursor.lastrowid
        cursor = conn.execute('UPDATE documents SET title=?, content=?, updated_at=? WHERE id=? AND course_id=?',
                              (title, json.dumps(content, ensure_ascii=False), timestamp, document_id, course_id))
        if cursor.rowcount != 1:
            raise ValueError('Ce document a été supprimé. Créez un nouveau document pour conserver le texte.')
    return document_id


def paragraphs(document):
    """Yield paragraphs with their styled runs, retaining empty lines."""
    current = []
    for run in normalize_document(document)['runs']:
        parts = run['text'].split('\n')
        for index, text in enumerate(parts):
            if text:
                current.append({'text': text, 'style': run['style']})
            if index != len(parts) - 1:
                yield current, run['style']['align']
                current = []
    yield current, current[-1]['style']['align'] if current else 'left'


def export_html(document, title):
    blocks = []
    for runs, align in paragraphs(document):
        spans = []
        for run in runs:
            s = run['style']
            decoration = ' '.join(x for enabled, x in [(s['underline'], 'underline'), (s['strike'], 'line-through')] if enabled) or 'none'
            css = (f"font-family:{s['family']};font-size:{s['size']}pt;"
                   f"font-weight:{'bold' if s['bold'] else 'normal'};font-style:{'italic' if s['italic'] else 'normal'};"
                   f"color:{s['color']};background-color:{s['highlight']};text-decoration:{decoration}")
            spans.append(f'<span style="{html.escape(css, quote=True)}">{html.escape(run["text"])}</span>')
        blocks.append(f'<p style="text-align:{align};white-space:pre-wrap">{"".join(spans) or "<br>"}</p>')
    return ('<!doctype html><html lang="fr"><meta charset="utf-8"><title>' + html.escape(title) +
            '</title><style>body{max-width:800px;margin:48px auto;padding:24px;font-family:Arial}p{min-height:1em;margin:0 0 8px}'
            '@media print{body{margin:0;padding:0;max-width:none}@page{size:A4;margin:20mm}}</style><body>' + ''.join(blocks) + '</body></html>')


def export_docx(document, path):
    """Export text formatting and paragraph alignment to a valid DOCX package."""
    namespace = 'http://schemas.openxmlformats.org/wordprocessingml/2006/main'
    ET.register_namespace('w', namespace)
    def node(parent, name, **attributes):
        return ET.SubElement(parent, f'{{{namespace}}}{name}', {f'{{{namespace}}}{k}': str(v) for k, v in attributes.items()})
    root = ET.Element(f'{{{namespace}}}document')
    body = node(root, 'body')
    for runs, align in paragraphs(document):
        paragraph = node(body, 'p')
        properties = node(paragraph, 'pPr')
        node(properties, 'jc', val={'justify': 'both'}.get(align, align))
        for run in runs:
            s = run['style']
            r = node(paragraph, 'r')
            properties = node(r, 'rPr')
            node(properties, 'rFonts', ascii=s['family'], hAnsi=s['family'])
            node(properties, 'sz', val=s['size'] * 2)
            for key, tag in [('bold', 'b'), ('italic', 'i'), ('strike', 'strike')]:
                if s[key]:
                    node(properties, tag)
            if s['underline']:
                node(properties, 'u', val='single')
            node(properties, 'color', val=s['color'][1:])
            node(properties, 'shd', val='clear', fill=s['highlight'][1:])
            text = node(r, 't')
            text.set('{http://www.w3.org/XML/1998/namespace}space', 'preserve')
            text.text = run['text']
    section = node(body, 'sectPr')
    node(section, 'pgSz', w=11906, h=16838)
    node(section, 'pgMar', top=1134, right=1134, bottom=1134, left=1134)
    with zipfile.ZipFile(path, 'w', zipfile.ZIP_DEFLATED) as archive:
        archive.writestr('[Content_Types].xml', '<?xml version="1.0" encoding="UTF-8"?><Types xmlns="http://schemas.openxmlformats.org/package/2006/content-types"><Default Extension="rels" ContentType="application/vnd.openxmlformats-package.relationships+xml"/><Default Extension="xml" ContentType="application/xml"/><Override PartName="/word/document.xml" ContentType="application/vnd.openxmlformats-officedocument.wordprocessingml.document.main+xml"/></Types>')
        archive.writestr('_rels/.rels', '<?xml version="1.0" encoding="UTF-8"?><Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships"><Relationship Id="rId1" Type="http://schemas.openxmlformats.org/officeDocument/2006/relationships/officeDocument" Target="word/document.xml"/></Relationships>')
        archive.writestr('word/document.xml', ET.tostring(root, encoding='utf-8', xml_declaration=True))


def import_docx(path):
    """Read text and basic formatting; no macros, relationships or external data."""
    ns = {'w': 'http://schemas.openxmlformats.org/wordprocessingml/2006/main'}
    w = '{' + ns['w'] + '}'
    def read_xml(archive, name):
        info = archive.getinfo(name)
        if info.file_size > 10_000_000:
            raise ValueError('Document Word trop volumineux (XML limité à 10 Mo).')
        return ET.fromstring(archive.read(name))

    def properties(parent, style):
        result = dict(style)
        if parent is None:
            return result
        for key, tag in [('bold', 'b'), ('italic', 'i'), ('strike', 'strike')]:
            element = parent.find('w:' + tag, ns)
            if element is not None:
                result[key] = element.get(w + 'val', 'true') not in ('false', '0', 'off')
        element = parent.find('w:u', ns)
        if element is not None:
            result['underline'] = element.get(w + 'val', 'single') != 'none'
        element = parent.find('w:sz', ns)
        if element is not None:
            result['size'] = max(6, min(96, round(int(element.get(w + 'val', '24')) / 2)))
        element = parent.find('w:rFonts', ns)
        if element is not None:
            result['family'] = element.get(w + 'ascii', element.get(w + 'hAnsi', result['family']))
        for tag, attribute, key in [('color', 'val', 'color'), ('shd', 'fill', 'highlight')]:
            element = parent.find('w:' + tag, ns)
            if element is not None and re.fullmatch('[0-9a-fA-F]{6}', element.get(w + attribute, '')):
                result[key] = '#' + element.get(w + attribute)
        return result

    try:
        with zipfile.ZipFile(path) as archive:
            root = read_xml(archive, 'word/document.xml')
            default = dict(DEFAULT_STYLE)
            styles = {}
            if 'word/styles.xml' in archive.namelist():
                style_xml = read_xml(archive, 'word/styles.xml')
                default = properties(style_xml.find('w:docDefaults/w:rPrDefault/w:rPr', ns), default)
                styles = {element.get(w + 'styleId'): element for element in style_xml.findall('w:style', ns)}
            def apply_named(style_id, base, seen=()):
                if style_id not in styles or style_id in seen or len(seen) > 32:
                    return dict(base)
                element = styles[style_id]
                parent = element.find('w:basedOn', ns)
                if parent is not None:
                    base = apply_named(parent.get(w + 'val'), base, (*seen, style_id))
                result = properties(element.find('w:rPr', ns), base)
                align = element.find('w:pPr/w:jc', ns)
                if align is not None:
                    result['align'] = {'both': 'justify', 'start': 'left', 'end': 'right'}.get(align.get(w + 'val'), align.get(w + 'val'))
                    if result['align'] not in ('left', 'center', 'right', 'justify'):
                        result['align'] = 'left'
                return result
            runs = []
            for paragraph in root.findall('.//w:body//w:p', ns):
                base = dict(default)
                named = paragraph.find('w:pPr/w:pStyle', ns)
                if named is not None:
                    base = apply_named(named.get(w + 'val'), base)
                align = paragraph.find('w:pPr/w:jc', ns)
                if align is not None:
                    base['align'] = {'both': 'justify', 'start': 'left', 'end': 'right'}.get(align.get(w + 'val'), align.get(w + 'val'))
                    if base['align'] not in ('left', 'center', 'right', 'justify'):
                        base['align'] = 'left'
                for run in paragraph.findall('.//w:r', ns):
                    text = ''.join(child.text or '' if child.tag == w + 't' else '\t' if child.tag == w + 'tab' else '\n' if child.tag in (w + 'br', w + 'cr') else '' for child in run)
                    if not text:
                        continue
                    style = dict(base)
                    named = run.find('w:rPr/w:rStyle', ns)
                    if named is not None:
                        style = apply_named(named.get(w + 'val'), style)
                    style = properties(run.find('w:rPr', ns), style)
                    runs.append({'text': text, 'style': style})
                runs.append({'text': '\n', 'style': base})
            if runs and runs[-1]['text'] == '\n':
                runs.pop()
            return normalize_document({'version': 1, 'runs': runs})
    except (zipfile.BadZipFile, KeyError, ET.ParseError, OverflowError) as error:
        raise ValueError('Fichier DOCX invalide ou non pris en charge.') from error


class DocumentEditor(tk.Toplevel):
    def __init__(self, parent, conn, course_id, document_id=None, on_saved=None):
        super().__init__(parent)
        self.conn, self.course_id, self.document_id = conn, course_id, document_id
        self.on_saved = on_saved
        self.styles, self.fonts = {}, {}
        self.pending_style = dict(DEFAULT_STYLE)
        self.restoring = False
        self.history, self.history_index = [], -1
        self.timer = None
        self.geometry('1120x800')
        self.minsize(1050, 620)
        self.protocol('WM_DELETE_WINDOW', self.request_close)
        self.rowconfigure(3, weight=1)
        self.columnconfigure(0, weight=1)
        header = ttk.Frame(self, padding=12)
        header.grid(row=0, column=0, sticky='ew')
        header.columnconfigure(1, weight=1)
        ttk.Label(header, text='Document', font=('Arial', 16, 'bold')).grid(row=0, column=0, padx=(0, 14))
        self.title_var = tk.StringVar(value='Sans titre')
        ttk.Entry(header, textvariable=self.title_var).grid(row=0, column=1, sticky='ew')
        ttk.Button(header, text='Enregistrer · Ctrl+S', command=self.save).grid(row=0, column=2, padx=8)
        tools = ttk.Frame(self, padding=(12, 0))
        tools.grid(row=1, column=0, sticky='ew')
        for label, command in [('Importer', self.import_file), ('Exporter', self.export_file), ('Annuler', self.undo), ('Rétablir', self.redo), ('Rechercher / remplacer', self.find_dialog)]:
            ttk.Button(tools, text=label, command=command).pack(side='left', padx=(0, 5))
        ribbon = ttk.Frame(self, padding=12)
        ribbon.grid(row=2, column=0, sticky='ew')
        self.family_var = tk.StringVar(value='Arial')
        families = sorted(set(font.families(self)), key=str.casefold)
        family_box = ttk.Combobox(ribbon, values=families, textvariable=self.family_var, width=17, state='readonly')
        family_box.grid(row=0, column=0, padx=3)
        family_box.bind('<<ComboboxSelected>>', lambda e: self.format_selection(family=self.family_var.get()))
        self.size_var = tk.StringVar(value='12')
        size_box = ttk.Combobox(ribbon, values=(8, 10, 11, 12, 14, 16, 18, 24, 32, 48), textvariable=self.size_var, width=4, state='readonly')
        size_box.grid(row=0, column=1, padx=3)
        size_box.bind('<<ComboboxSelected>>', lambda e: self.format_selection(size=int(self.size_var.get())))
        for col, (label, key) in enumerate([('Gras', 'bold'), ('Italique', 'italic'), ('Souligné', 'underline'), ('Barré', 'strike')], 2):
            ttk.Button(ribbon, text=label, command=lambda k=key: self.toggle(k)).grid(row=0, column=col, padx=2)
        ttk.Button(ribbon, text='Couleur', command=lambda: self.choose_color('color')).grid(row=0, column=6, padx=2)
        ttk.Button(ribbon, text='Surligner', command=lambda: self.choose_color('highlight')).grid(row=0, column=7, padx=2)
        line = ttk.Frame(ribbon)
        line.grid(row=1, column=0, columnspan=8, sticky='w', pady=(6, 0))
        for label, align in [('Gauche', 'left'), ('Centrer', 'center'), ('Droite', 'right')]:
            ttk.Button(line, text=label, command=lambda a=align: self.format_selection(paragraph=True, align=a)).pack(side='left', padx=2)
        for label, size in [('Texte', 12), ('Titre 1', 26), ('Titre 2', 20)]:
            ttk.Button(line, text=label, command=lambda n=size: self.format_selection(paragraph=True, size=n, bold=n != 12)).pack(side='left', padx=2)
        ttk.Button(line, text='Liste à puces', command=self.bullet_list).pack(side='left', padx=2)
        ttk.Button(line, text='1. Liste', command=lambda: self.bullet_list(numbered=True)).pack(side='left', padx=2)
        ttk.Button(line, text='Effacer le format', command=lambda: self.format_selection(**DEFAULT_STYLE)).pack(side='left', padx=2)
        page = ttk.Frame(self, padding=(20, 0))
        page.grid(row=3, column=0, sticky='nsew')
        page.rowconfigure(0, weight=1)
        page.columnconfigure(0, weight=1)
        self.text = tk.Text(page, wrap='word', font=('Arial', 12), background='white', foreground='#24324b',
                            padx=40, pady=30, spacing1=4, spacing3=4, relief='flat', exportselection=False)
        self.text.grid(row=0, column=0, sticky='nsew')
        scroll = ttk.Scrollbar(page, command=self.text.yview)
        scroll.grid(row=0, column=1, sticky='ns')
        self.text.configure(yscrollcommand=scroll.set)
        context = tk.Menu(self, tearoff=False)
        for label, event in [('Couper', '<<Cut>>'), ('Copier', '<<Copy>>'), ('Coller', '<<Paste>>'), ('Tout sélectionner', '<<SelectAll>>')]:
            context.add_command(label=label, command=lambda sequence=event: self.text.event_generate(sequence))
        self.text.bind('<Button-3>', lambda event: context.tk_popup(event.x_root, event.y_root))
        self.status_var = tk.StringVar()
        ttk.Label(self, textvariable=self.status_var, padding=10).grid(row=4, column=0, sticky='ew')
        content = {'version': 1, 'runs': []}
        if document_id is not None:
            row = conn.execute('SELECT title, content FROM documents WHERE id=? AND course_id=?', (document_id, course_id)).fetchone()
            if row is None:
                self.destroy()
                raise ValueError('Document introuvable.')
            self.title_var.set(row[0])
            content = normalize_document(json.loads(row[1]))
        self.restore(content)
        self.saved_state = self.state_value()
        self.record()
        self.title_var.trace_add('write', lambda *args: self.update_status())
        self.text.bind('<<Modified>>', self.on_modified)
        self.text.bind('<KeyRelease>', lambda e: self.sync_toolbar() if e.keysym in ('Left', 'Right', 'Up', 'Down', 'Home', 'End', 'Next', 'Prior') else None)
        self.text.bind('<ButtonRelease-1>', lambda e: self.sync_toolbar())
        self.text.bind('<KeyPress>', self.type_with_style, add='+')
        for sequence, callback in [('<Control-s>', self.save), ('<Control-z>', self.undo), ('<Control-y>', self.redo),
                                   ('<Control-f>', self.find_dialog), ('<Control-b>', lambda: self.toggle('bold')),
                                   ('<Control-i>', lambda: self.toggle('italic')), ('<Control-u>', lambda: self.toggle('underline'))]:
            self.bind(sequence, lambda e, cb=callback: (cb(), 'break')[1])
        self.update_status()
        self.text.focus_set()

    def style_tag(self, style):
        style = dict(style)
        key = json.dumps(style, sort_keys=True)
        for tag, value in self.styles.items():
            if json.dumps(value, sort_keys=True) == key:
                return tag
        tag = f'fmt{len(self.styles)}'
        self.styles[tag] = style
        self.fonts[tag] = font.Font(self, family=style['family'], size=style['size'], weight='bold' if style['bold'] else 'normal',
                                   slant='italic' if style['italic'] else 'roman', underline=style['underline'], overstrike=style['strike'])
        self.text.tag_configure(tag, font=self.fonts[tag], foreground=style['color'], background=style['highlight'],
                                justify=style['align'] if style['align'] != 'justify' else 'left')
        return tag

    def snapshot(self):
        runs, active = [], set()
        for kind, value, index in self.text.dump('1.0', 'end-1c', text=True, tag=True):
            if kind == 'tagon':
                active.add(value)
            elif kind == 'tagoff':
                active.discard(value)
            elif kind == 'text':
                style = next((self.styles[t] for t in active if t in self.styles), DEFAULT_STYLE)
                if runs and runs[-1]['style'] == style:
                    runs[-1]['text'] += value
                else:
                    runs.append({'text': value, 'style': dict(style)})
        return {'version': 1, 'runs': runs}

    def restore(self, content):
        self.restoring = True
        self.text.delete('1.0', 'end')
        for run in content['runs']:
            self.text.insert('end-1c', run['text'], (self.style_tag(run['style']),))
        self.text.edit_modified(False)
        self.restoring = False

    def state_value(self):
        return (self.title_var.get(), self.snapshot())

    def update_status(self):
        value = self.state_value()
        dirty = value != self.saved_state
        text = ''.join(r['text'] for r in value[1]['runs'])
        self.title(('● ' if dirty else '') + (self.title_var.get() or 'Sans titre') + ' — Éditeur de documents')
        self.status_var.set(f'{len(text.split())} mots  ·  {len(text)} caractères  ·  ' + ('Modifications non enregistrées' if dirty else 'Enregistré dans les cours' if self.document_id else 'Nouveau document'))

    def on_modified(self, event=None):
        if not self.text.edit_modified():
            return
        self.text.edit_modified(False)
        if not self.restoring and self.timer is None:
            self.timer = self.after_idle(self.record)

    def record(self):
        if self.timer:
            self.after_cancel(self.timer)
            self.timer = None
        content = self.snapshot()
        if self.history_index < 0 or content != self.history[self.history_index]:
            self.history = self.history[:self.history_index + 1] + [content]
            self.history = self.history[-100:]
            self.history_index = len(self.history) - 1
        if hasattr(self, 'saved_state'):
            self.update_status()

    def undo(self):
        self.record()
        if self.history_index > 0:
            self.history_index -= 1
            self.restore(self.history[self.history_index])
            self.update_status()

    def redo(self):
        if self.history_index + 1 < len(self.history):
            self.history_index += 1
            self.restore(self.history[self.history_index])
            self.update_status()

    def style_at(self, index):
        return next((dict(self.styles[t]) for t in reversed(self.text.tag_names(index)) if t in self.styles), dict(DEFAULT_STYLE))

    def sync_toolbar(self):
        self.pending_style = self.style_at('insert')
        self.family_var.set(self.pending_style['family'])
        self.size_var.set(str(self.pending_style['size']))

    def selection(self):
        try:
            return self.text.index('sel.first'), self.text.index('sel.last')
        except tk.TclError:
            return None

    def format_selection(self, paragraph=False, **changes):
        self.record()
        selected = self.selection()
        if paragraph:
            start, end = selected or (self.text.index('insert'), self.text.index('insert'))
            # A selection ending at the next line's start excludes that next paragraph.
            last = f'{end}-1c' if selected else end
            selected = (self.text.index(f'{start} linestart'), self.text.index(f'{last} lineend+1c'))
        self.pending_style.update(changes)
        if selected:
            start, end = selected
            # Work by text runs, rather than one Tcl call per character.
            segments = []
            for kind, value, index in self.text.dump(start, end, text=True):
                if kind == 'text':
                    length = self.tk.call('string', 'length', value)
                    right = self.text.index(f'{index}+{length}c')
                    segments.append((index, right, dict(self.style_at(index), **changes)))
            for left, right, style in segments:
                for tag in self.styles:
                    self.text.tag_remove(tag, left, right)
                self.text.tag_add(self.style_tag(style), left, right)
        self.record()
        self.text.focus_set()

    def toggle(self, key):
        selected = self.selection()
        style = self.style_at(selected[0]) if selected else self.pending_style
        self.format_selection(**{key: not style[key]})

    def choose_color(self, key):
        color = colorchooser.askcolor(initialcolor=self.pending_style[key], parent=self)[1]
        if color:
            self.format_selection(**{key: color})

    def type_with_style(self, event):
        if event.char and event.char.isprintable() and not event.state & 0x0C:
            if self.selection():
                self.text.delete('sel.first', 'sel.last')
            self.text.insert('insert', event.char, (self.style_tag(self.pending_style),))
            return 'break'
        return None

    def bullet_list(self, numbered=False):
        self.record()
        start, end = self.selection() or (self.text.index('insert'), self.text.index('insert'))
        first = int(start.split('.')[0])
        last = int(self.text.index(f'{end}-1c' if self.selection() else end).split('.')[0])
        for line in range(last, first - 1, -1):
            prefix = f'{line - first + 1}. ' if numbered else '• '
            if not self.text.get(f'{line}.0', f'{line}.{len(prefix)}') == prefix:
                self.text.insert(f'{line}.0', prefix, (self.style_tag(self.pending_style),))
        self.record()

    def find_next(self, term, case_sensitive=False):
        self.text.tag_remove('search', '1.0', 'end')
        if not term:
            return False
        start = self.text.index('sel.last') if self.selection() else self.text.index('insert')
        found = self.text.search(term, start, stopindex='end', nocase=not case_sensitive)
        if not found:
            found = self.text.search(term, '1.0', stopindex=start, nocase=not case_sensitive)
        if not found:
            self.status_var.set('Aucune occurrence trouvée.')
            return False
        end = self.text.index(f'{found}+{len(term)}c')
        self.text.tag_remove('sel', '1.0', 'end')
        self.text.tag_add('sel', found, end)
        self.text.mark_set('insert', found)
        self.text.see(found)
        return True

    def replace_all(self, term, replacement, case_sensitive=False):
        if not term:
            return 0
        self.record()
        count, position = 0, '1.0'
        while True:
            found = self.text.search(term, position, stopindex='end-1c', nocase=not case_sensitive)
            if not found:
                break
            style = self.style_at(found)
            self.text.delete(found, f'{found}+{len(term)}c')
            self.text.insert(found, replacement, (self.style_tag(style),))
            position = self.text.index(f'{found}+{len(replacement)}c')
            count += 1
        self.record()
        return count

    def find_dialog(self):
        dialog = tk.Toplevel(self)
        dialog.title('Rechercher et remplacer')
        dialog.transient(self)
        term, replacement = tk.StringVar(), tk.StringVar()
        match_case = tk.BooleanVar()
        for row, (label, variable) in enumerate([('Rechercher', term), ('Remplacer par', replacement)]):
            ttk.Label(dialog, text=label).grid(row=row, column=0, padx=12, pady=8)
            ttk.Entry(dialog, textvariable=variable, width=32).grid(row=row, column=1, padx=12)
        ttk.Checkbutton(dialog, text='Respecter la casse', variable=match_case).grid(row=2, column=1)
        ttk.Button(dialog, text='Suivant', command=lambda: self.find_next(term.get(), match_case.get())).grid(row=3, column=0, padx=12, pady=12)
        result = tk.StringVar()
        def replace():
            result.set(f'{self.replace_all(term.get(), replacement.get(), match_case.get())} remplacement(s)')
        ttk.Button(dialog, text='Tout remplacer', command=replace).grid(row=3, column=1, padx=12)
        ttk.Label(dialog, textvariable=result).grid(row=4, column=0, columnspan=2, pady=8)

    def save(self):
        try:
            self.document_id = store_document(self.conn, self.course_id, self.title_var.get(), self.snapshot(), self.document_id)
        except (ValueError, sqlite3.Error) as error:
            messagebox.showerror('Enregistrement impossible', str(error), parent=self)
            return False
        self.saved_state = self.state_value()
        self.update_status()
        if self.on_saved:
            self.on_saved()
        return True

    def import_file(self):
        path = filedialog.askopenfilename(parent=self, title='Importer dans ce document', filetypes=[('Document OrganiseTesCours', '*.otdoc'), ('Word (texte et styles simples)', '*.docx'), ('Texte UTF-8', '*.txt')])
        if not path:
            return
        try:
            if Path(path).stat().st_size > 10_000_000:
                raise ValueError('Fichier trop volumineux (10 Mo maximum).')
            if Path(path).suffix.lower() == '.docx':
                if not messagebox.askyesno('Import Word simplifié', 'Importer le texte et les styles simples ? Les images, tableaux, en-têtes, commentaires et la mise en page avancée ne sont pas conservés.', parent=self):
                    return
                content = import_docx(path)
            else:
                text = Path(path).read_text(encoding='utf-8-sig')
                content = normalize_document(json.loads(text)) if Path(path).suffix.lower() == '.otdoc' else normalize_document({'version': 1, 'runs': [{'text': text}]})
            if self.snapshot()['runs'] and not messagebox.askyesno('Importer', 'Remplacer le contenu actuel ? Vous pourrez annuler cette opération.', parent=self):
                return
            self.record()
            self.restore(content)
            self.record()
        except (ValueError, OSError) as error:
            messagebox.showerror('Import impossible', str(error), parent=self)

    def export_file(self):
        path = filedialog.asksaveasfilename(parent=self, title='Exporter le document', initialfile='document.docx', defaultextension='.docx',
                                          filetypes=[('Word (export)', '*.docx'), ('Page HTML / impression', '*.html'), ('Document modifiable', '*.otdoc'), ('Texte brut', '*.txt')])
        if not path:
            return
        try:
            content = normalize_document(self.snapshot())
            suffix = Path(path).suffix.lower()
            if suffix == '.docx':
                export_docx(content, path)
            elif suffix == '.html':
                Path(path).write_text(export_html(content, self.title_var.get()), encoding='utf-8')
            elif suffix == '.otdoc':
                Path(path).write_text(json.dumps(content, ensure_ascii=False, indent=2), encoding='utf-8')
            elif suffix == '.txt':
                Path(path).write_text(''.join(r['text'] for r in content['runs']), encoding='utf-8')
            else:
                raise ValueError('Choisissez un format DOCX, HTML, OTDOC ou TXT.')
            self.status_var.set('Export effectué. Le format HTML peut être imprimé en PDF depuis votre navigateur.')
        except (ValueError, OSError) as error:
            messagebox.showerror('Export impossible', str(error), parent=self)

    def destroy(self):
        if self.timer:
            self.after_cancel(self.timer)
            self.timer = None
        super().destroy()

    def request_close(self):
        if self.state_value() != self.saved_state:
            answer = messagebox.askyesnocancel('Document modifié', 'Enregistrer les modifications avant de fermer ?', parent=self)
            if answer is None or (answer and not self.save()):
                return False
        self.destroy()
        return True


class DocumentLibrary(tk.Toplevel):
    def __init__(self, parent, course_id):
        super().__init__(parent)
        self.app, self.course_id = parent, course_id
        self.title('Documents du cours')
        self.geometry('720x420')
        self.columnconfigure(0, weight=1)
        self.rowconfigure(1, weight=1)
        ttk.Label(self, text='Vos documents', font=('Arial', 18, 'bold'), padding=12).grid(row=0, column=0, sticky='w')
        self.tree = ttk.Treeview(self, columns=('updated',), show='tree headings', selectmode='browse')
        self.tree.heading('#0', text='Titre')
        self.tree.heading('updated', text='Dernier enregistrement (UTC)')
        self.tree.grid(row=1, column=0, sticky='nsew', padx=12)
        scrollbar = ttk.Scrollbar(self, command=self.tree.yview)
        scrollbar.grid(row=1, column=1, sticky='ns')
        self.tree.configure(yscrollcommand=scrollbar.set)
        self.tree.bind('<Double-1>', lambda e: self.open_selected())
        tools = ttk.Frame(self, padding=12)
        tools.grid(row=2, column=0, sticky='w')
        for label, callback in [('Nouveau document', lambda: self.app.open_document(self.course_id, on_saved=self.refresh)), ('Ouvrir', self.open_selected), ('Dupliquer', self.duplicate), ('Supprimer', self.delete)]:
            ttk.Button(tools, text=label, command=callback).pack(side='left', padx=4)
        self.refresh()

    def refresh(self):
        if not self.winfo_exists():
            return
        self.tree.delete(*self.tree.get_children())
        for did, title, updated in self.app.conn.execute('SELECT id,title,updated_at FROM documents WHERE course_id=? ORDER BY updated_at DESC, id DESC', (self.course_id,)):
            self.tree.insert('', 'end', iid=str(did), text=title, values=(updated.replace('T', ' ')[:19],))

    def selected_id(self):
        selection = self.tree.selection()
        return int(selection[0]) if selection else None

    def open_selected(self):
        if self.selected_id() is not None:
            self.app.open_document(self.course_id, self.selected_id(), self.refresh)

    def duplicate(self):
        did = self.selected_id()
        if did is None:
            return
        title, content = self.app.conn.execute('SELECT title,content FROM documents WHERE id=?', (did,)).fetchone()
        try:
            store_document(self.app.conn, self.course_id, (title[:190] + ' (copie)'), json.loads(content))
            self.refresh()
        except (ValueError, sqlite3.Error) as error:
            messagebox.showerror('Copie impossible', str(error), parent=self)

    def delete(self):
        did = self.selected_id()
        if did is None:
            return
        if any(e.winfo_exists() and e.document_id == did for e in self.app.document_editors):
            messagebox.showinfo('Document ouvert', 'Fermez ce document avant de le supprimer.', parent=self)
            return
        if messagebox.askyesno('Supprimer', 'Supprimer définitivement ce document ?', parent=self):
            with self.app.conn:
                self.app.conn.execute('DELETE FROM documents WHERE id=?', (did,))
            self.refresh()
