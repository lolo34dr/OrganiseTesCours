import json
from pathlib import Path
import sqlite3
import sys
import tempfile
import tkinter as tk
import unittest
from unittest.mock import patch
from xml.etree import ElementTree as ET
import zipfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import documents
import main


class DocumentTests(unittest.TestCase):
    def setUp(self):
        self.directory = tempfile.TemporaryDirectory()
        self.addCleanup(self.directory.cleanup)
        self.conn = sqlite3.connect(':memory:')
        self.addCleanup(self.conn.close)
        self.conn.execute('CREATE TABLE courses(id INTEGER PRIMARY KEY, name TEXT)')
        self.conn.execute("INSERT INTO courses VALUES(1, 'Français')")
        documents.ensure_schema(self.conn)
        self.root = tk.Tk()
        self.root.withdraw()
        self.addCleanup(self.root.destroy)
        self.editor = documents.DocumentEditor(self.root, self.conn, 1)
        self.root.update()

    def text(self):
        return self.editor.text.get('1.0', 'end-1c')

    def test_rich_formatting_undo_redo_storage(self):
        e = self.editor
        e.text.insert('1.0', 'Bonjour à tous\nDeuxième ligne')
        e.record()
        e.text.tag_add('sel', '1.0', '1.7')
        e.format_selection(bold=True, color='#123abc', size=20)
        self.assertTrue(e.snapshot()['runs'][0]['style']['bold'])
        e.undo()
        self.assertFalse(e.snapshot()['runs'][0]['style']['bold'])
        e.redo()
        self.assertEqual(e.snapshot()['runs'][0]['style']['color'], '#123abc')
        e.title_var.set('Mon cours')
        self.assertTrue(e.save())
        saved = e.snapshot()
        reopened = documents.DocumentEditor(self.root, self.conn, 1, e.document_id)
        self.assertEqual(reopened.snapshot(), saved)
        self.assertEqual(reopened.title_var.get(), 'Mon cours')
        reopened.destroy()

    def test_typing_pending_style_and_replacement_undo(self):
        e = self.editor
        e.toggle('bold')
        event = type('Event', (), {'char': 'A', 'state': 0})()
        e.type_with_style(event)
        self.root.update()
        self.assertTrue(e.snapshot()['runs'][0]['style']['bold'])
        e.text.insert('end-1c', ' chat CHAT')
        e.record()
        self.assertEqual(e.replace_all('chat', 'chien'), 2)
        self.assertEqual(self.text(), 'A chien chien')
        e.undo()
        self.assertEqual(self.text(), 'A chat CHAT')
        self.assertEqual(e.replace_all('chat', ''), 2)
        self.assertEqual(self.text(), 'A  ')
        e.text.mark_set('insert', '1.0')
        self.assertTrue(e.find_next('A'))
        self.assertFalse(e.find_next('inexistant'))

    def test_paragraph_alignment_and_lists(self):
        e = self.editor
        e.text.insert('1.0', 'Titre\nContenu')
        e.text.tag_add('sel', '1.0', '2.0')
        e.format_selection(paragraph=True, align='center')
        self.assertEqual(e.style_at('1.0')['align'], 'center')
        self.assertEqual(e.style_at('2.0')['align'], 'left')
        e.bullet_list()
        self.assertEqual(self.text(), '• Titre\nContenu')
        e.undo()
        self.assertEqual(self.text(), 'Titre\nContenu')

    def test_exports_and_validation(self):
        content = documents.normalize_document({'version': 1, 'runs': [
            {'text': '<Cours> & été\n', 'style': {'bold': True, 'align': 'center', 'color': '#123456'}},
            {'text': 'Suite', 'style': {'italic': True, 'size': 18}}]})
        html = documents.export_html(content, '<Titre>')
        self.assertIn('&lt;Cours&gt; &amp; été', html)
        self.assertIn('text-align:center', html)
        path = Path(self.directory.name) / 'cours.docx'
        documents.export_docx(content, path)
        with zipfile.ZipFile(path) as archive:
            self.assertIsNone(archive.testzip())
            for name in archive.namelist():
                ET.fromstring(archive.read(name))
            root = ET.fromstring(archive.read('word/document.xml'))
            ns = {'w': 'http://schemas.openxmlformats.org/wordprocessingml/2006/main'}
            self.assertEqual(''.join(n.text or '' for n in root.findall('.//w:t', ns)), '<Cours> & étéSuite')
            self.assertIsNotNone(root.find('.//w:b', ns))
            self.assertEqual(root.find('.//w:jc', ns).get('{'+ns['w']+'}val'), 'center')
        imported = documents.import_docx(path)
        self.assertEqual(''.join(r['text'] for r in imported['runs']), '<Cours> & été\nSuite')
        self.assertTrue(imported['runs'][0]['style']['bold'])
        self.assertTrue(imported['runs'][-1]['style']['italic'])
        for bad in [{'version': 2, 'runs': []}, {'version': 1, 'runs': [{'text': 'x', 'style': {'size': 999}}]}, {'version': 1, 'runs': [{'text': 'x', 'style': {'color': 'invalid'}}]}]:
            with self.assertRaises(ValueError):
                documents.normalize_document(bad)

    def test_native_import_export_and_numbered_list(self):
        e = self.editor
        e.text.insert('1.0', 'Un\nDeux')
        e.text.tag_add('sel', '1.0', 'end-1c')
        e.bullet_list(numbered=True)
        self.assertEqual(self.text(), '1. Un\n2. Deux')
        e.text.tag_remove('sel', '1.0', 'end')
        e.text.tag_add('sel', '1.0', '1.5')
        e.format_selection(italic=True)
        before = e.snapshot()
        path = Path(self.directory.name) / 'doc.otdoc'
        with patch.object(documents.filedialog, 'asksaveasfilename', return_value=str(path)):
            e.export_file()
        self.assertEqual(json.loads(path.read_text(encoding='utf-8')), before)
        e.text.delete('1.0', 'end')
        with patch.object(documents.filedialog, 'askopenfilename', return_value=str(path)):
            e.import_file()
        self.assertEqual(e.snapshot(), before)

    def test_close_cancel_and_save_failure(self):
        e = self.editor
        e.text.insert('1.0', 'Ne pas perdre')
        with patch.object(documents.messagebox, 'askyesnocancel', return_value=None):
            self.assertFalse(e.request_close())
        self.assertTrue(e.winfo_exists())
        self.conn.execute('DELETE FROM courses')
        self.conn.commit()
        with patch.object(documents.messagebox, 'showerror') as error:
            self.assertFalse(e.save())
            error.assert_called_once()
        self.assertEqual(self.text(), 'Ne pas perdre')


class CourseImportTests(unittest.TestCase):
    def setUp(self):
        self.directory = tempfile.TemporaryDirectory()
        self.addCleanup(self.directory.cleanup)
        binding = patch.object(main, 'DB_FILE', str(Path(self.directory.name) / 'courses.db'))
        binding.start()
        self.addCleanup(binding.stop)
        self.conn = main.init_db()
        self.addCleanup(self.conn.close)
        with patch.object(main, 'start_update_check'):
            self.app = main.CourseManagerApp(self.conn)
        self.addCleanup(self.app.destroy)
        self.path = Path(self.directory.name) / 'courses.json'

    def test_full_document_and_attachment_round_trip(self):
        cid = self.conn.execute("INSERT INTO courses(name) VALUES('Cours')").lastrowid
        self.conn.commit()
        content = {'version': 1, 'runs': [{'text': 'Mémo', 'style': {'bold': True}}]}
        documents.store_document(self.conn, cid, 'Révision', content)
        self.conn.execute('INSERT INTO resources(course_id, filename, data) VALUES(?,?,?)', (cid, 'test.txt', main.gzip.compress(b'document joint')))
        self.conn.commit()
        with patch.object(main.filedialog, 'asksaveasfilename', return_value=str(self.path)):
            self.app.export_json()
        with patch.object(main.filedialog, 'askopenfilename', return_value=str(self.path)), patch.object(main.messagebox, 'showinfo'):
            self.app.import_json()
        self.assertEqual(self.conn.execute('SELECT COUNT(*) FROM courses').fetchone()[0], 2)
        saved = json.loads(self.conn.execute('SELECT content FROM documents WHERE course_id=2').fetchone()[0])
        self.assertTrue(saved['runs'][0]['style']['bold'])
        self.assertEqual(main.gzip.decompress(self.conn.execute('SELECT data FROM resources WHERE course_id=2').fetchone()[0]), b'document joint')

    def test_invalid_import_does_not_create_partial_courses(self):
        for bad in [{'name': 'Invalide', 'due_date': 'invalide'}, {'name': 'Invalide', 'documents': [{'title': 'Doc', 'content': {'version': 999}}]}, {'name': 'Invalide', 'resources': [{'data_base64': '???'}]}]:
            self.path.write_text(json.dumps({'courses': [{'name': 'Valide'}, bad]}), encoding='utf-8')
            with patch.object(main.filedialog, 'askopenfilename', return_value=str(self.path)), patch.object(main.messagebox, 'showerror') as error:
                self.app.import_json()
                error.assert_called_once()
            self.assertEqual(self.conn.execute('SELECT COUNT(*) FROM courses').fetchone()[0], 0)

    def test_new_course_dialog_validates_date_and_sets_priority(self):
        self.app.add_course_dialog()
        dialog = next(child for child in self.app.winfo_children() if isinstance(child, tk.Toplevel))
        entries = [child for child in dialog.winfo_children() if isinstance(child, main.ttk.Entry) and not isinstance(child, main.ttk.Combobox)]
        button = next(child for child in dialog.winfo_children() if isinstance(child, main.ttk.Button))
        with patch.object(main.messagebox, 'showwarning') as warning:
            button.invoke()
            warning.assert_called_once()
        entries[0].insert(0, 'Nouveau cours')
        entries[2].insert(0, 'date invalide')
        with patch.object(main.messagebox, 'showerror') as error:
            button.invoke()
            error.assert_called_once()
        self.assertEqual(self.conn.execute('SELECT COUNT(*) FROM courses').fetchone()[0], 0)
        entries[2].delete(0, 'end')
        entries[2].insert(0, '2030-05-12')
        next(child for child in dialog.winfo_children() if isinstance(child, main.ttk.Combobox)).set('Haute')
        button.invoke()
        self.assertEqual(self.conn.execute('SELECT name,due_date,priority FROM courses').fetchone(), ('Nouveau cours', '2030-05-12', 'Haute'))
        self.assertEqual(self.app.current_course_id, 1)

    def test_document_library_duplicate_delete_and_open_protection(self):
        cid = self.conn.execute("INSERT INTO courses(name) VALUES('Cours')").lastrowid
        self.conn.commit()
        editor = self.app.open_document(cid)
        editor.title_var.set('Document')
        editor.text.insert('1.0', 'Contenu')
        self.assertTrue(editor.save())
        library = documents.DocumentLibrary(self.app, cid)
        library.tree.selection_set(str(editor.document_id))
        with patch.object(documents.messagebox, 'showinfo') as info:
            library.delete()
            info.assert_called_once()
        library.duplicate()
        self.assertEqual(self.conn.execute('SELECT COUNT(*) FROM documents').fetchone()[0], 2)
        self.assertEqual(self.conn.execute('SELECT title FROM documents ORDER BY id DESC LIMIT 1').fetchone()[0], 'Document (copie)')
        editor.destroy()
        library.tree.selection_set('1')
        with patch.object(documents.messagebox, 'askyesno', return_value=True):
            library.delete()
        self.assertEqual(self.conn.execute('SELECT COUNT(*) FROM documents').fetchone()[0], 1)

    def test_update_opens_complete_project_without_replacing_code(self):
        with patch.object(main.messagebox, 'askyesno', return_value=True), patch.object(main.webbrowser, 'open') as browser:
            main._notify_update_on_ui(self.app, {'version': '999.0', 'download_url': 'https://example.invalid/main.py'})
            browser.assert_called_once_with('https://github.com/lolo34dr/OrganiseTesCours')

    def test_parent_close_can_be_cancelled(self):
        cid = self.conn.execute("INSERT INTO courses(name) VALUES('Cours')").lastrowid
        self.conn.commit()
        editor = self.app.open_document(cid)
        editor.text.insert('1.0', 'Important')
        with patch.object(documents.messagebox, 'askyesnocancel', return_value=None):
            self.app.close_app()
        self.assertTrue(editor.winfo_exists())
        self.assertEqual(self.conn.execute('SELECT COUNT(*) FROM courses').fetchone()[0], 1)

if __name__ == '__main__':
    unittest.main()
