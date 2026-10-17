"""
Gestionnaire de cours simple (Python + Tkinter)
Fichier: main.py
Fonctionnalités :
- Ajouter / éditer / supprimer des cours (matière, description, professeur, date d'échéance)
- Ajouter des ressources (fichiers Word, PDF, images...) liées à un cours
- Ouvrir une ressource avec l'application par défaut du système
- Recherche / filtrage par nom de cours
- Sauvegarde automatique dans une base SQLite locale (courses.db)
- Import / export JSON pour partage

Améliorations :
- Copie des fichiers ajoutés dans la base SQLite (champ BLOB) compressés avec gzip
- Migration automatique du schéma (ajout des colonnes si l'ancienne table existait)
- Lors de l'ouverture d'une ressource, extraction depuis la base dans un fichier temporaire puis ouverture
- Vérification automatique des mises à jour à chaque lancement (URL configurable)

Usage : si vous possedez cette version veuillez la compiler avec pyinstaller :
    pyinstaller --onefile --windowed main.py
Dépendances : Python 3 (builtin: tkinter, sqlite3, gzip). Optionnel : tkcalendar pour un sélecteur de date plus pratique
    pip install tkcalendar

Auteur : Généré par l'assistant (modifié pour stocker les fichiers compressés dans la DB)
"""

import os
import sys
import json
import sqlite3
import datetime
import platform
import subprocess
import tkinter as tk
from tkinter import ttk, filedialog, messagebox
import gzip
import tempfile
import threading
import queue
import urllib.request
import urllib.error
import webbrowser
import base64
import zlib
from documents import DocumentEditor, DocumentLibrary, ensure_schema, normalize_document

# Version locale de l'application
CURRENT_VERSION = '7.0'
# URL fournie (vérifiée à chaque lancement)
UPDATE_URL = 'https://raw.githubusercontent.com/lolo34dr/OrganiseTesCours/refs/heads/main/version.json'

USE_TKCALENDAR = False
try:
    from tkcalendar import DateEntry
    USE_TKCALENDAR = True
except Exception:
    DateEntry = None

DB_FILE = 'courses.db'

def init_db():
    conn = sqlite3.connect(DB_FILE)
    c = conn.cursor()
    c.execute('''
        CREATE TABLE IF NOT EXISTS courses (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            name TEXT NOT NULL,
            teacher TEXT,
            description TEXT,
            due_date TEXT,
            done INTEGER DEFAULT 0
        )
    ''')
    c.execute('''
        CREATE TABLE IF NOT EXISTS resources (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            course_id INTEGER,
            path TEXT,
            note TEXT
        )
    ''')
    if 'priority' not in {row[1] for row in c.execute('PRAGMA table_info(courses)')}:
        c.execute("ALTER TABLE courses ADD COLUMN priority TEXT NOT NULL DEFAULT 'Normale'")
    conn.commit()
    migrate_resources_table(conn)
    ensure_schema(conn)
    return conn

def migrate_resources_table(conn):
    c = conn.cursor()
    info = c.execute("PRAGMA table_info(resources)").fetchall()
    cols = [row[1] for row in info]
    changed = False
    if 'filename' not in cols:
        try:
            c.execute("ALTER TABLE resources ADD COLUMN filename TEXT")
            changed = True
        except Exception:
            pass
    if 'data' not in cols:
        try:
            c.execute("ALTER TABLE resources ADD COLUMN data BLOB")
            changed = True
        except Exception:
            pass
    if changed:
        conn.commit()

    try:
        rows = c.execute("SELECT id, path FROM resources WHERE data IS NULL").fetchall()
        for rid, path in rows:
            if path and os.path.exists(path) and os.path.isfile(path):
                try:
                    with open(path, 'rb') as f:
                        raw = f.read()
                    comp = gzip.compress(raw)
                    filename = os.path.basename(path)
                    c.execute("UPDATE resources SET filename=?, data=? WHERE id=?", (filename, sqlite3.Binary(comp), rid))
                except Exception:
                    pass
        conn.commit()
    except Exception:
        pass

def open_file_with_default(path):
    if not os.path.exists(path):
        raise FileNotFoundError(path)
    system = platform.system()
    if system == 'Windows':
        os.startfile(path)
    elif system == 'Darwin':
        subprocess.run(['open', path])
    else:
        subprocess.run(['xdg-open', path])

# --- update check helpers ---

def _notify_update_on_ui(root, remote_info):
    if not isinstance(remote_info, dict) or 'version' not in remote_info:
        return
    if _compare_versions(CURRENT_VERSION, str(remote_info['version'])) >= 0:
        return
    # The application now has multiple modules: replacing main.py alone breaks it.
    # Never replace code or restart while course documents can be unsaved.
    message = (f"Version {remote_info['version']} disponible.\n\n"
               "Enregistrez vos documents et sauvegardez vos cours, puis fermez l’application.\n"
               "Dans le dossier du projet : git pull origin main\n"
               "Relancez ensuite : python main.py\n\n"
               "Ouvrir la page GitHub pour télécharger le projet complet ?")
    if messagebox.askyesno('Mise à jour disponible', message, parent=root):
        webbrowser.open('https://github.com/lolo34dr/OrganiseTesCours')


def _compare_versions(a, b):
    """Compare semantic-like versions 'a' and 'b'.
    Retourne : -1 si a<b, 0 si égal, 1 si a>b
    """
    try:
        pa = [int(x) for x in str(a).split('.') if x.isdigit()]
        pb = [int(x) for x in str(b).split('.') if x.isdigit()]
    except Exception:
        # fallback simple
        if str(a) == str(b):
            return 0
        return -1
    # comparer longueur
    n = max(len(pa), len(pb))
    pa += [0] * (n - len(pa))
    pb += [0] * (n - len(pb))
    for i in range(n):
        if pa[i] < pb[i]:
            return -1
        elif pa[i] > pb[i]:
            return 1
    return 0


def _fetch_update_info(url, timeout=6):
    """
    Récupère le JSON depuis `url`.
    Si le JSON est un objet -> retourne le dict.
    Si le JSON est une valeur simple (ex: "1.1" ou 1.1) -> retourne {'version': '1.1'}.
    Retourne None en cas d'erreur réseau / parse.
    """
    req = urllib.request.Request(url, headers={'User-Agent': 'OrganiseTesCours-Updater/1.0'})
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            raw = resp.read()
            # essayer de décoder en utf-8, puis loader JSON
            try:
                parsed = json.loads(raw.decode('utf-8'))
            except Exception:
                return None

            # Si le JSON est un dict, renvoyer tel quel
            if isinstance(parsed, dict):
                return parsed
            # Si c'est une valeur simple (float/int/str), normaliser en dict contenant 'version'
            if isinstance(parsed, (int, float, str)):
                return {'version': str(parsed)}
            # Si c'est une liste ou autre, on ignore (mais on peut essayer la première valeur)
            if isinstance(parsed, list) and len(parsed) > 0:
                first = parsed[0]
                if isinstance(first, dict):
                    return first
                if isinstance(first, (int, float, str)):
                    return {'version': str(first)}
            return None
    except Exception:
        # network / timeout / parsing -> on ignore silencieusement (retour None)
        return None


def start_update_check(root):
    result = queue.Queue()
    def worker():
        result.put(_fetch_update_info(UPDATE_URL))
    def poll():
        try:
            info = result.get_nowait()
        except queue.Empty:
            root._update_job = root.after(150, poll)
        else:
            root._update_job = None
            if info:
                _notify_update_on_ui(root, info)
    threading.Thread(target=worker, daemon=True).start()
    root._update_job = root.after(150, poll)


class CourseManagerApp(tk.Tk):
    def __init__(self, conn):
        super().__init__()
        self.conn = conn
        self.document_editors = []
        self._resize_job = None
        self.title('OrganiseTesCours — Votre espace de travail')
        self.configure(background='#f4f6fb')
        style = ttk.Style(self)
        style.theme_use('clam')
        style.configure('.', font=('DejaVu Sans', 10), background='#f4f6fb', foreground='#24324b')
        style.configure('TButton', padding=(12, 8))
        style.configure('TEntry', padding=6)
        style.configure('Treeview', background='white', fieldbackground='white', rowheight=32)
        style.configure('Treeview.Heading', font=('DejaVu Sans', 10, 'bold'), padding=8)
        style.map('Treeview', background=[('selected', '#315cbb')], foreground=[('selected', 'white')])
        style.configure('Title.TLabel', font=('DejaVu Sans', 22, 'bold'))
        self.geometry('1280x800')
        self.minsize(1080, 680)
        self.columnconfigure(0, weight=1)
        self.rowconfigure(0, weight=0)
        self.create_widgets()
        self.load_courses()
        self.bind('<Configure>', self.on_root_resize)
        self.bind('<Control-n>', lambda event: self.add_course_dialog())
        self.bind('<Control-s>', lambda event: self.save_current_course())
        self.bind('<Control-f>', lambda event: self.search_entry.focus_set())
        self.protocol('WM_DELETE_WINDOW', self.close_app)

        # démarrer la vérification de mise à jour à chaque lancement
        try:
            start_update_check(self)
        except Exception:
            # si la vérification échoue, on l'ignore (pas critique)
            pass

    # ... le reste de la classe est identique à la version précédente (fonctions CRUD, import/export, etc.)
    # pour des raisons de lisibilité dans le canevas, le code complet suit ci-dessous.

    def create_widgets(self):
        header = ttk.Frame(self, padding=(20, 16))
        header.grid(row=0, column=0, sticky='ew')
        ttk.Label(header, text='OrganiseTesCours', style='Title.TLabel').pack(anchor='w')
        ttk.Label(header, text='Planifiez vos échéances, suivez vos progrès et retrouvez vos ressources.').pack(anchor='w', pady=(4, 12))
        self.dashboard_var = tk.StringVar()
        ttk.Label(header, textvariable=self.dashboard_var, font=('DejaVu Sans', 11, 'bold')).pack(anchor='w')
        top_frame = ttk.Frame(self)
        top_frame.grid(row=1, column=0, sticky='ew', padx=8, pady=6)
        top_frame.columnconfigure(1, weight=1)

        ttk.Label(top_frame, text='Recherche :').grid(row=0, column=0, sticky='w')
        self.search_var = tk.StringVar()
        search_entry = self.search_entry = ttk.Entry(top_frame, textvariable=self.search_var)
        search_entry.grid(row=0, column=1, sticky='ew', padx=6)
        search_entry.bind('<KeyRelease>', lambda e: self.load_courses())

        btns = ttk.Frame(top_frame)
        btns.grid(row=0, column=2, sticky='e')
        ttk.Button(btns, text='Ajouter un cours', command=self.add_course_dialog).pack(side='left', padx=6)
        ttk.Button(btns, text='Importer (JSON)', command=self.import_json).pack(side='left', padx=6)
        ttk.Button(btns, text='Exporter (JSON)', command=self.export_json).pack(side='left', padx=6)

        ttk.Button(btns, text='Sauvegarder la base', command=self.backup_database).pack(side='left', padx=6)
        filters = ttk.Frame(top_frame)
        filters.grid(row=1, column=0, columnspan=3, sticky='w', pady=10)
        self.filter_var = tk.StringVar(value='Tous')
        self.sort_var = tk.StringVar(value='Échéance')
        for label, variable, values in [('Afficher', self.filter_var, ('Tous', 'À faire', 'Terminés', 'En retard', 'Cette semaine')), ('Trier par', self.sort_var, ('Échéance', 'Nom', 'Priorité'))]:
            ttk.Label(filters, text=label).pack(side='left', padx=(6, 8))
            box = ttk.Combobox(filters, textvariable=variable, values=values, state='readonly', width=16)
            box.pack(side='left', padx=(0, 16))
            box.bind('<<ComboboxSelected>>', lambda event: self.load_courses())

        paned = ttk.Panedwindow(self, orient='horizontal')
        paned.grid(row=2, column=0, sticky='nsew', padx=8, pady=6)
        self.rowconfigure(2, weight=1)

        left_frame = ttk.Frame(paned)
        left_frame.columnconfigure(0, weight=1)
        left_frame.rowconfigure(0, weight=1)
        paned.add(left_frame, weight=1)

        self.tree = ttk.Treeview(left_frame, columns=('teacher', 'due', 'priority', 'done'), show='tree headings', selectmode='browse')
        self.tree.heading('#0', text='Nom')
        self.tree.heading('teacher', text='Professeur')
        self.tree.heading('due', text='Échéance')
        self.tree.heading('done', text='Statut')
        self.tree.heading('priority', text='Priorité')
        self.tree.column('priority', width=90, anchor='center')
        self.tree.tag_configure('overdue', foreground='#b42318', background='#fff0ee')
        self.tree.tag_configure('done', foreground='#39715b')
        self.tree.column('#0', anchor='w')
        self.tree.column('teacher', anchor='w')
        self.tree.column('due', width=120, anchor='center')
        self.tree.column('done', width=60, anchor='center')
        self.tree.grid(row=0, column=0, sticky='nsew')
        self.tree.bind('<<TreeviewSelect>>', lambda e: self.on_course_select())

        vsb = ttk.Scrollbar(left_frame, orient='vertical', command=self.tree.yview)
        vsb.grid(row=0, column=1, sticky='ns')
        self.tree.configure(yscrollcommand=vsb.set)

        right_frame = ttk.Frame(paned)
        right_frame.columnconfigure(0, weight=1)
        right_frame.rowconfigure(1, weight=1)
        paned.add(right_frame, weight=3)

        details = ttk.LabelFrame(right_frame, text='Détails du cours')
        details.grid(row=0, column=0, sticky='ew', padx=6, pady=6)
        details.columnconfigure(1, weight=1)
        details.rowconfigure(2, weight=1)

        self.name_var = tk.StringVar()
        self.teacher_var = tk.StringVar()
        self.description_text = tk.Text(details, height=6, wrap='word', font=('DejaVu Sans', 11), relief='flat', padx=10, pady=10, undo=True)

        ttk.Label(details, text='Nom :').grid(row=0, column=0, sticky='w', padx=4, pady=2)
        ttk.Entry(details, textvariable=self.name_var).grid(row=0, column=1, sticky='ew', padx=4, pady=2)
        ttk.Label(details, text='Professeur :').grid(row=1, column=0, sticky='w', padx=4, pady=2)
        ttk.Entry(details, textvariable=self.teacher_var).grid(row=1, column=1, sticky='ew', padx=4, pady=2)

        ttk.Label(details, text='Description :').grid(row=2, column=0, sticky='nw', padx=4, pady=2)
        self.description_text.grid(row=2, column=1, sticky='nsew', padx=4, pady=2)

        ttk.Label(details, text='Échéance (YYYY-MM-DD) :').grid(row=3, column=0, sticky='w', padx=4, pady=2)
        if USE_TKCALENDAR:
            self.due_widget = DateEntry(details, date_pattern='yyyy-mm-dd')
        else:
            self.due_var = tk.StringVar()
            self.due_widget = ttk.Entry(details, textvariable=self.due_var)
        self.due_widget.grid(row=3, column=1, sticky='w', padx=4, pady=2)

        self.priority_var = tk.StringVar(value='Normale')
        ttk.Label(details, text='Priorité :').grid(row=4, column=0, sticky='w', padx=4, pady=6)
        ttk.Combobox(details, textvariable=self.priority_var, values=('Basse', 'Normale', 'Haute'), state='readonly').grid(row=4, column=1, sticky='w', padx=4)
        btn_frame = ttk.Frame(details)
        btn_frame.grid(row=5, column=0, columnspan=2, sticky='e', pady=6)
        ttk.Button(btn_frame, text='Enregistrer', command=self.save_current_course).pack(side='left', padx=4)
        ttk.Button(btn_frame, text='Supprimer', command=self.delete_current_course).pack(side='left', padx=4)
        ttk.Button(btn_frame, text='Marquer comme fait', command=self.toggle_done).pack(side='left', padx=4)

        ttk.Button(btn_frame, text='Documents / éditeur', command=self.open_documents).pack(side='left', padx=4)

        res_frame = ttk.LabelFrame(right_frame, text='Ressources liées')
        res_frame.grid(row=1, column=0, sticky='nsew', padx=6, pady=6)
        res_frame.columnconfigure(0, weight=1)
        res_frame.rowconfigure(0, weight=1)

        self.res_tree = ttk.Treeview(res_frame, columns=('path','note'), show='headings', selectmode='browse')
        self.res_tree.heading('path', text='Fichier')
        self.res_tree.heading('note', text='Note')
        self.res_tree.column('path', anchor='w')
        self.res_tree.column('note', anchor='w')
        self.res_tree.grid(row=0, column=0, sticky='nsew')

        res_vsb = ttk.Scrollbar(res_frame, orient='vertical', command=self.res_tree.yview)
        res_vsb.grid(row=0, column=1, sticky='ns')
        self.res_tree.configure(yscrollcommand=res_vsb.set)

        rbtn_frame = ttk.Frame(res_frame)
        rbtn_frame.grid(row=2, column=0, sticky='ew', pady=6)
        ttk.Button(rbtn_frame, text='Ajouter fichier', command=self.add_resource).pack(side='left', padx=4)
        ttk.Button(rbtn_frame, text='Ouvrir', command=self.open_selected_resource).pack(side='left', padx=4)
        ttk.Button(rbtn_frame, text='Supprimer ressource', command=self.delete_selected_resource).pack(side='left', padx=4)

        self.status_var = tk.StringVar()
        status = ttk.Label(self, textvariable=self.status_var, relief='sunken', anchor='w')
        status.grid(row=3, column=0, sticky='ew')

    def load_courses(self):
        selected = self.tree.selection()
        q = self.search_var.get().strip().casefold()
        today = datetime.date.today().isoformat()
        week = (datetime.date.today() + datetime.timedelta(days=7)).isoformat()
        rows = self.conn.execute('SELECT id, name, teacher, due_date, done, priority FROM courses').fetchall()
        total = len(rows)
        completed = sum(bool(r[4]) for r in rows)
        overdue = sum(bool(r[3] and r[3] < today and not r[4]) for r in rows)
        self.dashboard_var.set(f'{total} cours   •   {total - completed} à faire   •   {completed} terminés   •   {overdue} en retard')
        mode = self.filter_var.get()
        rows = [r for r in rows if (not q or q in f'{r[1]} {r[2] or ""}'.casefold())
                and (mode != 'À faire' or not r[4]) and (mode != 'Terminés' or r[4])
                and (mode != 'En retard' or (r[3] and r[3] < today and not r[4]))
                and (mode != 'Cette semaine' or (r[3] and today <= r[3] <= week and not r[4]))]
        order = self.sort_var.get()
        rows.sort(key=lambda r: (r[1].casefold(), r[0]) if order == 'Nom' else
                  ({'Haute': 0, 'Normale': 1, 'Basse': 2}.get(r[5], 1), r[3] or '9999', r[0]) if order == 'Priorité' else
                  (r[3] or '9999', r[1].casefold(), r[0]))
        self.tree.delete(*self.tree.get_children())
        for cid, name, teacher, due, done, priority in rows:
            tag = 'done' if done else 'overdue' if due and due < today else ''
            self.tree.insert('', 'end', iid=str(cid), text=name, values=(teacher or '', due or '—', priority, 'Terminé' if done else 'À faire'), tags=(tag,))
        if selected and self.tree.exists(selected[0]):
            self.tree.selection_set(selected[0])
        self.status_var.set(f'{len(rows)} cours affichés' if rows else 'Aucun cours — ajoutez un cours ou ajustez les filtres.')

    def on_course_select(self):
        sel = self.tree.selection()
        if not sel:
            return
        course_id = int(sel[0])
        c = self.conn.cursor()
        c.execute('SELECT name, teacher, description, due_date, done FROM courses WHERE id=?', (course_id,))
        row = c.fetchone()
        if not row:
            return
        name, teacher, desc, due, done = row
        self.priority_var.set(self.conn.execute('SELECT priority FROM courses WHERE id=?', (course_id,)).fetchone()[0])
        self.current_course_id = course_id
        self.name_var.set(name)
        self.teacher_var.set(teacher or '')
        self.description_text.delete('1.0', 'end')
        self.description_text.insert('1.0', desc or '')
        if USE_TKCALENDAR:
            if due:
                try:
                    dt = datetime.datetime.strptime(due, '%Y-%m-%d').date()
                    self.due_widget.set_date(dt)
                except Exception:
                    pass
            else:
                self.due_widget.set_date(datetime.date.today())
        else:
            self.due_var.set(due or '')
        self.load_resources(course_id)

    def load_resources(self, course_id):
        c = self.conn.cursor()
        c.execute('SELECT id, COALESCE(filename, path) AS fname, note FROM resources WHERE course_id=?', (course_id,))
        rows = c.fetchall()
        for item in self.res_tree.get_children():
            self.res_tree.delete(item)
        for r in rows:
            _id, fname, note = r
            display_fname = fname if fname else ''
            if len(display_fname) > 120:
                display_fname = '...' + display_fname[-117:]
            self.res_tree.insert('', 'end', iid=str(_id), values=(display_fname, note or ''))
        self.status_var.set(f'{len(rows)} ressources chargées')
        self.schedule_column_resize()

    def add_course_dialog(self):
        dialog = tk.Toplevel(self)
        dialog.title('Nouveau cours')
        dialog.geometry('480x500')
        dialog.minsize(420, 440)
        dialog.transient(self)
        dialog.grab_set()
        name_var, teacher_var = tk.StringVar(), tk.StringVar()
        due_var, priority_var = tk.StringVar(), tk.StringVar(value='Normale')
        fields = [('Nom du cours *', name_var), ('Professeur', teacher_var), ('Échéance (YYYY-MM-DD, facultatif)', due_var)]
        for index, (label, variable) in enumerate(fields):
            ttk.Label(dialog, text=label).pack(anchor='w', padx=16, pady=(10, 4))
            entry = ttk.Entry(dialog, textvariable=variable)
            entry.pack(fill='x', padx=16)
            if index == 0:
                entry.focus_set()
        ttk.Label(dialog, text='Priorité').pack(anchor='w', padx=16, pady=(10, 4))
        ttk.Combobox(dialog, values=('Basse', 'Normale', 'Haute'), textvariable=priority_var, state='readonly').pack(fill='x', padx=16)
        ttk.Label(dialog, text='Description').pack(anchor='w', padx=16, pady=(10, 4))
        desc = tk.Text(dialog, height=5, wrap='word', font=('Arial', 11), undo=True)
        desc.pack(fill='both', expand=True, padx=16)

        def create_course():
            name, due = name_var.get().strip(), due_var.get().strip() or None
            if not name:
                messagebox.showwarning('Nom requis', 'Le nom du cours est requis.', parent=dialog)
                return
            if due:
                try:
                    due = datetime.datetime.strptime(due, '%Y-%m-%d').date().isoformat()
                except ValueError:
                    messagebox.showerror('Date invalide', 'Utilisez le format YYYY-MM-DD.', parent=dialog)
                    return
            with self.conn:
                cursor = self.conn.execute('INSERT INTO courses(name,teacher,description,due_date,priority) VALUES(?,?,?,?,?)',
                                           (name, teacher_var.get().strip(), desc.get('1.0', 'end').strip(), due, priority_var.get()))
            dialog.destroy()
            self.search_var.set('')
            self.filter_var.set('Tous')
            self.load_courses()
            self.tree.selection_set(str(cursor.lastrowid))
            self.tree.see(str(cursor.lastrowid))
            self.on_course_select()
            self.status_var.set('Cours créé. Vous pouvez maintenant ajouter des documents.')

        ttk.Button(dialog, text='Créer le cours', command=create_course).pack(pady=12)

    def save_current_course(self):
        if not hasattr(self, 'current_course_id'):
            messagebox.showinfo('Info', 'Aucun cours sélectionné')
            return
        name = self.name_var.get().strip()
        if not name:
            messagebox.showwarning('Nom requis', 'Indiquez un nom pour ce cours.')
            return
        teacher = self.teacher_var.get().strip()
        description = self.description_text.get('1.0', 'end').strip()
        if USE_TKCALENDAR:
            due = self.due_widget.get_date().strftime('%Y-%m-%d')
        else:
            due = self.due_var.get().strip()
            if due == '':
                due = None
            else:
                try:
                    datetime.datetime.strptime(due, '%Y-%m-%d')
                except Exception:
                    messagebox.showerror('Erreur', 'Format de date invalide (attendu YYYY-MM-DD)')
                    return
        c = self.conn.cursor()
        c.execute('UPDATE courses SET name=?, teacher=?, description=?, due_date=?, priority=? WHERE id=?', (name, teacher, description, due, self.priority_var.get(), self.current_course_id))
        self.conn.commit()
        self.load_courses()
        self.status_var.set('Cours enregistré')

    def delete_current_course(self):
        if not hasattr(self, 'current_course_id'):
            messagebox.showinfo('Info', 'Aucun cours sélectionné')
            return
        if any(editor.winfo_exists() and editor.course_id == self.current_course_id for editor in self.document_editors):
            messagebox.showinfo('Documents ouverts', 'Fermez les documents de ce cours avant de le supprimer.')
            return
        if not messagebox.askyesno('Confirmer', 'Supprimer ce cours, ses documents et toutes ses ressources ?'):
            return
        c = self.conn.cursor()
        c.execute('DELETE FROM courses WHERE id=?', (self.current_course_id,))
        c.execute('DELETE FROM resources WHERE course_id=?', (self.current_course_id,))
        c.execute('DELETE FROM documents WHERE course_id=?', (self.current_course_id,))
        self.conn.commit()
        delattr(self, 'current_course_id')
        self.load_courses()
        self.description_text.delete('1.0', 'end')
        self.name_var.set('')
        self.teacher_var.set('')
        if not USE_TKCALENDAR:
            self.due_var.set('')
        self.priority_var.set('Normale')
        for window in self.winfo_children():
            if isinstance(window, DocumentLibrary) and not self.conn.execute('SELECT 1 FROM courses WHERE id=?', (window.course_id,)).fetchone():
                window.destroy()
        self.status_var.set('Cours supprimé')

    def toggle_done(self):
        if not hasattr(self, 'current_course_id'):
            messagebox.showinfo('Info', 'Aucun cours sélectionné')
            return
        c = self.conn.cursor()
        c.execute('SELECT done FROM courses WHERE id=?', (self.current_course_id,))
        done = c.fetchone()[0]
        new = 0 if done else 1
        c.execute('UPDATE courses SET done=? WHERE id=?', (new, self.current_course_id))
        self.conn.commit()
        self.load_courses()
        self.status_var.set('Statut modifié')

    def add_resource(self):
        if not hasattr(self, 'current_course_id'):
            messagebox.showinfo('Info', "Sélectionnez d'un cours avant d'ajouter une ressource")
            return
        paths = filedialog.askopenfilenames(title='Sélectionner des fichiers')
        if not paths:
            return
        note = simple_input(self, 'Note (optionnelle) pour ces fichiers :')
        c = self.conn.cursor()
        added = 0
        for p in paths:
            try:
                with open(p, 'rb') as f:
                    raw = f.read()
                comp = gzip.compress(raw)
                filename = os.path.basename(p)
                c.execute('INSERT INTO resources (course_id, path, filename, data, note) VALUES (?,?,?,?,?)', (
                    self.current_course_id, os.path.abspath(p), filename, sqlite3.Binary(comp), note
                ))
                added += 1
            except Exception:
                try:
                    filename = os.path.basename(p)
                    c.execute('INSERT INTO resources (course_id, path, filename, note) VALUES (?,?,?,?)', (
                        self.current_course_id, os.path.abspath(p), filename, note
                    ))
                    added += 1
                except Exception:
                    pass
        self.conn.commit()
        self.load_resources(self.current_course_id)
        self.status_var.set(f'{added} fichier(s) ajoutés (copiés et compressés dans la DB)')

    def open_selected_resource(self):
        sel = self.res_tree.selection()
        if not sel:
            messagebox.showinfo('Info', 'Aucune ressource sélectionnée')
            return
        res_id = int(sel[0])
        c = self.conn.cursor()
        c.execute('SELECT path, filename, data FROM resources WHERE id=?', (res_id,))
        row = c.fetchone()
        if not row:
            messagebox.showerror('Erreur', 'Ressource introuvable')
            return
        orig_path, filename, data = row
        if data:
            try:
                raw = gzip.decompress(data)
            except Exception:
                raw = None
            if raw is not None:
                suffix = ''
                if filename and '.' in filename:
                    suffix = os.path.splitext(filename)[1]
                tmp = tempfile.NamedTemporaryFile(delete=False, suffix=suffix)
                try:
                    tmp.write(raw)
                    tmp.flush()
                    tmp.close()
                    open_file_with_default(tmp.name)
                    self.status_var.set('Fichier extrait et ouvert depuis la DB')
                    return
                except Exception as e:
                    try:
                        os.unlink(tmp.name)
                    except Exception:
                        pass
                    messagebox.showerror('Erreur', f"Impossible d'ouvrir le fichier extrait : {e}")
                    return
        if orig_path and os.path.exists(orig_path):
            try:
                open_file_with_default(orig_path)
                self.status_var.set('Fichier ouvert depuis le chemin d\'origine')
                return
            except Exception as e:
                messagebox.showerror('Erreur', f"Impossible d'ouvrir le fichier : {e}")
                return
        messagebox.showerror('Erreur', 'Aucune donnée disponible pour cette ressource')

    def delete_selected_resource(self):
        sel = self.res_tree.selection()
        if not sel:
            messagebox.showinfo('Info', 'Aucune ressource sélectionnée')
            return
        res_id = int(sel[0])
        if not messagebox.askyesno('Confirmer', 'Supprimer cette ressource ?'):
            return
        c = self.conn.cursor()
        c.execute('DELETE FROM resources WHERE id=?', (res_id,))
        self.conn.commit()
        self.load_resources(self.current_course_id)
        self.status_var.set('Ressource supprimée')

    def open_documents(self):
        if not hasattr(self, 'current_course_id'):
            messagebox.showinfo('Documents', 'Sélectionnez un cours pour ouvrir ses documents.')
            return
        DocumentLibrary(self, self.current_course_id)

    def open_document(self, course_id, document_id=None, on_saved=None):
        self.document_editors = [editor for editor in self.document_editors if editor.winfo_exists()]
        for editor in self.document_editors:
            if document_id is not None and editor.document_id == document_id:
                editor.lift()
                editor.focus_force()
                return editor
        try:
            editor = DocumentEditor(self, self.conn, course_id, document_id, on_saved)
            self.document_editors.append(editor)
            return editor
        except (ValueError, sqlite3.Error) as error:
            messagebox.showerror('Document', str(error))

    def export_json(self):
        path = filedialog.asksaveasfilename(defaultextension='.json', filetypes=[('JSON', '*.json')], title='Exporter cours, documents et fichiers')
        if not path:
            return
        try:
            courses = []
            for cid, name, teacher, desc, due, done, priority in self.conn.execute('SELECT id,name,teacher,description,due_date,done,priority FROM courses'):
                resources = [{'path': p, 'note': note, 'filename': filename,
                              'data_base64': base64.b64encode(blob).decode('ascii') if blob is not None else None}
                             for p, note, filename, blob in self.conn.execute('SELECT path,note,filename,data FROM resources WHERE course_id=?', (cid,))]
                documents = [{'title': title, 'content': json.loads(content)} for title, content in
                             self.conn.execute('SELECT title,content FROM documents WHERE course_id=? ORDER BY id', (cid,))]
                courses.append(dict(name=name, teacher=teacher, description=desc, due_date=due, done=done,
                                    priority=priority, resources=resources, documents=documents))
            with open(path, 'w', encoding='utf-8') as output:
                json.dump({'format_version': 2, 'exported_at': datetime.datetime.now(datetime.timezone.utc).isoformat(), 'courses': courses}, output, ensure_ascii=False, indent=2)
            self.status_var.set('Export terminé : cours, documents et pièces jointes inclus.')
        except (OSError, ValueError, sqlite3.Error) as error:
            messagebox.showerror('Export impossible', str(error))

    def import_json(self):
        path = filedialog.askopenfilename(title='Importer des cours (les cours existants sont conservés)', filetypes=[('JSON', '*.json')])
        if not path:
            return
        try:
            if os.path.getsize(path) > 100_000_000:
                raise ValueError('Fichier trop volumineux (100 Mo maximum).')
            with open(path, 'r', encoding='utf-8-sig') as source:
                data = json.load(source)
            if not isinstance(data, dict) or not isinstance(data.get('courses'), list):
                raise ValueError('Le fichier doit contenir une liste « courses ».')
            if data.get('format_version', 1) not in (1, 2):
                raise ValueError('Version de sauvegarde non prise en charge.')
            prepared = []
            # Validate everything before starting the transaction.
            for obj in data['courses']:
                if not isinstance(obj, dict) or not isinstance(obj.get('name'), str) or not obj['name'].strip():
                    raise ValueError('Chaque cours doit avoir un nom non vide.')
                due = obj.get('due_date') or None
                if due:
                    datetime.date.fromisoformat(due)
                if obj.get('priority', 'Normale') not in ('Basse', 'Normale', 'Haute'):
                    raise ValueError('Priorité invalide.')
                if obj.get('done', 0) not in (0, 1):
                    raise ValueError('Statut de cours invalide.')
                for field in ('teacher', 'description'):
                    if obj.get(field) is not None and not isinstance(obj[field], str):
                        raise ValueError('Description ou professeur invalide.')
                resources = []
                for resource in obj.get('resources', []):
                    for field in ('path', 'note', 'filename'):
                        if resource.get(field) is not None and not isinstance(resource[field], str):
                            raise ValueError('Métadonnées de pièce jointe invalides.')
                    encoded = resource.get('data_base64')
                    blob = base64.b64decode(encoded, validate=True) if encoded is not None else None
                    if blob is not None:
                        # Verify the gzip stream with a bound on expanded size.
                        import io
                        with gzip.GzipFile(fileobj=io.BytesIO(blob)) as attachment:
                            if len(attachment.read(50_000_001)) > 50_000_000:
                                raise ValueError('Une pièce jointe dépasse 50 Mo décompressés.')
                    resources.append((resource.get('path'), resource.get('note'), resource.get('filename'), blob))
                documents = []
                for document in obj.get('documents', []):
                    title = document['title']
                    if not isinstance(title, str) or not 1 <= len(title.strip()) <= 200:
                        raise ValueError('Titre de document invalide.')
                    documents.append((title.strip(), json.dumps(normalize_document(document['content']), ensure_ascii=False)))
                prepared.append((obj, due, resources, documents))
            with self.conn:
                for obj, due, resources, documents in prepared:
                    cursor = self.conn.execute('INSERT INTO courses(name,teacher,description,due_date,done,priority) VALUES(?,?,?,?,?,?)',
                                               (obj['name'].strip(), obj.get('teacher'), obj.get('description'), due, obj.get('done', 0), obj.get('priority', 'Normale')))
                    cid = cursor.lastrowid
                    self.conn.executemany('INSERT INTO resources(course_id,path,note,filename,data) VALUES(?,?,?,?,?)', [(cid, *r) for r in resources])
                    timestamp = datetime.datetime.now(datetime.timezone.utc).isoformat(timespec='seconds')
                    self.conn.executemany('INSERT INTO documents(course_id,title,content,updated_at) VALUES(?,?,?,?)', [(cid, title, content, timestamp) for title, content in documents])
            self.load_courses()
            messagebox.showinfo('Import terminé', f'{len(prepared)} cours ajoutés avec leurs documents et fichiers.')
        except (OSError, ValueError, TypeError, KeyError, AttributeError, sqlite3.Error, EOFError, zlib.error) as error:
            messagebox.showerror('Import impossible', str(error))

    def backup_database(self):
        path = filedialog.asksaveasfilename(title='Sauvegarde complète (cours et fichiers)', defaultextension='.db', initialfile=f'cours-{datetime.date.today()}.db', filetypes=[('Base SQLite', '*.db')])
        if not path:
            return
        source = self.conn.execute('PRAGMA database_list').fetchone()[2]
        if source and os.path.realpath(source) == os.path.realpath(path):
            messagebox.showerror('Sauvegarde', 'Choisissez un fichier différent de la base utilisée.')
            return
        try:
            with sqlite3.connect(path) as destination:
                self.conn.backup(destination)
            self.status_var.set('Sauvegarde complète créée : cours et pièces jointes inclus.')
        except sqlite3.Error as error:
            messagebox.showerror('Sauvegarde impossible', str(error))

    def close_app(self):
        for editor in self.document_editors:
            if editor.winfo_exists() and not editor.request_close():
                return
        self.conn.close()
        self.destroy()

    def adjust_columns(self):
        try:
            total = self.tree.winfo_width()
            if total <= 0:
                return
            name_w = int(total * 0.5)
            rest = max(total - name_w - 90, 180)
            teacher_w = int(rest * 0.45)
            due_w = int(rest * 0.35)
            done_w = max(60, rest - teacher_w - due_w)
            self.tree.column('#0', width=name_w)
            self.tree.column('teacher', width=max(100, teacher_w))
            self.tree.column('due', width=max(100, due_w))
            self.tree.column('done', width=done_w)

            rtotal = self.res_tree.winfo_width()
            if rtotal > 0:
                self.res_tree.column('path', width=int(rtotal * 0.72))
                self.res_tree.column('note', width=int(rtotal * 0.28))
        except Exception:
            pass

    def schedule_column_resize(self):
        if self._resize_job is not None:
            self.after_cancel(self._resize_job)
        self._resize_job = self.after(80, self.finish_column_resize)

    def finish_column_resize(self):
        self._resize_job = None
        self.adjust_columns()

    def on_root_resize(self, event):
        if event.widget is self:
            self.schedule_column_resize()

    def destroy(self):
        if getattr(self, '_update_job', None) is not None:
            self.after_cancel(self._update_job)
            self._update_job = None
        if self._resize_job is not None:
            self.after_cancel(self._resize_job)
            self._resize_job = None
        super().destroy()

def simple_input(root, prompt):
    dlg = tk.Toplevel(root)
    dlg.title('Entrée')
    dlg.geometry('400x120')
    ttk.Label(dlg, text=prompt).pack(anchor='w', padx=8, pady=6)
    var = tk.StringVar()
    ttk.Entry(dlg, textvariable=var).pack(fill='x', padx=8)
    res = {'value': None}
    def ok():
        res['value'] = var.get()
        dlg.destroy()
    ttk.Button(dlg, text='OK', command=ok).pack(pady=8)
    dlg.transient(root)
    dlg.grab_set()
    root.wait_window(dlg)
    return res['value']

if __name__ == '__main__':
    conn = init_db()
    app = CourseManagerApp(conn)
    app.mainloop()






