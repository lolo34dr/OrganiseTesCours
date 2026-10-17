import datetime
import os
from pathlib import Path
import sqlite3
import sys
import tempfile
import unittest
from unittest.mock import patch
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import main

class ApplicationTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.db = os.path.join(self.tmp.name, 'courses.db')
        self.binding = patch.object(main, 'DB_FILE', self.db)
        self.binding.start()
        self.addCleanup(self.binding.stop)
        self.conn = main.init_db()
        self.addCleanup(self.conn.close)

    def test_existing_database_migration(self):
        self.conn.execute('ALTER TABLE courses DROP COLUMN priority')
        self.conn.execute("INSERT INTO courses(name) VALUES ('Ancien cours')")
        self.conn.commit()
        migrated = main.init_db()
        try:
            self.assertEqual(migrated.execute('SELECT name, priority FROM courses').fetchone(), ('Ancien cours', 'Normale'))
        finally:
            migrated.close()

    def test_filters_priority_edit_and_backup(self):
        today = datetime.date.today()
        self.conn.executemany('INSERT INTO courses(name, due_date, done, priority) VALUES (?, ?, ?, ?)', [
            ('Passé', str(today - datetime.timedelta(days=1)), 0, 'Haute'),
            ('Demain', str(today + datetime.timedelta(days=1)), 0, 'Basse'),
            ('Fini', None, 1, 'Normale')])
        self.conn.execute("INSERT INTO resources(course_id, filename, data) VALUES (1, 'note.txt', ?)", (main.gzip.compress(b'contenu'),))
        self.conn.commit()
        with patch.object(main, 'start_update_check'):
            app = main.CourseManagerApp(self.conn)
        self.addCleanup(app.destroy)
        app.update()
        self.assertIn('1 en retard', app.dashboard_var.get())
        for mode, expected in [('En retard', ('1',)), ('Cette semaine', ('2',)), ('Terminés', ('3',))]:
            app.filter_var.set(mode)
            app.load_courses()
            self.assertEqual(app.tree.get_children(), expected)
        app.filter_var.set('Tous')
        app.sort_var.set('Priorité')
        app.load_courses()
        self.assertEqual(app.tree.get_children(), ('1', '3', '2'))
        app.tree.selection_set('1')
        app.on_course_select()
        app.priority_var.set('Basse')
        app.save_current_course()
        self.assertEqual(self.conn.execute('SELECT priority FROM courses WHERE id=1').fetchone()[0], 'Basse')
        with patch.object(main.messagebox, 'showwarning') as warning:
            app.name_var.set(' ')
            app.save_current_course()
            warning.assert_called_once()
        export = os.path.join(self.tmp.name, 'export.json')
        with patch.object(main.filedialog, 'asksaveasfilename', return_value=export), patch.object(main.messagebox, 'showinfo'):
            app.export_json()
        with patch.object(main.filedialog, 'askopenfilename', return_value=export), patch.object(main.messagebox, 'showinfo'):
            app.import_json()
        self.assertEqual(self.conn.execute('SELECT priority FROM courses WHERE id=4').fetchone()[0], 'Basse')
        backup = os.path.join(self.tmp.name, 'backup.db')
        with patch.object(main.filedialog, 'asksaveasfilename', return_value=backup):
            app.backup_database()
        with sqlite3.connect(backup) as saved:
            self.assertEqual(saved.execute('SELECT COUNT(*) FROM courses').fetchone()[0], 6)
            self.assertEqual(main.gzip.decompress(saved.execute('SELECT data FROM resources').fetchone()[0]), b'contenu')

if __name__ == '__main__':
    unittest.main()
