# OrganiseTesCours

Une application de bureau pour organiser ses cours et leurs documents, en français.

## Fonctionnalités

- Tableau de bord : total des cours, travail à faire, cours terminés et retards.
- Recherche par nom ou professeur ; filtres à faire, terminés, en retard et échéances des sept prochains jours.
- Tri par échéance, nom ou priorité ; priorités basse, normale et haute.
- Modification des cours, descriptions et dates, suivi du statut et pièces jointes compressées dans SQLite.
- Import/export JSON incluant les priorités. Les fichiers binaires ne sont pas inclus dans le JSON : utilisez la sauvegarde complète pour les conserver.
- Sauvegarde complète SQLite depuis la barre d’outils, incluant les pièces jointes.
- Raccourcis : Ctrl+N (nouveau), Ctrl+S (enregistrer), Ctrl+F (rechercher).

## Démarrage

Python 3 avec Tkinter et SQLite est requis. Aucun paquet pip n’est obligatoire ; `tkcalendar` est facultatif pour le sélecteur de date.

```sh
python3 main.py
```

Un environnement graphique est nécessaire. La base `courses.db` est créée dans le répertoire de travail. Les bases existantes sont migrées automatiquement pour ajouter les priorités, sans supprimer les cours. Par précaution, conservez une copie de votre base avant une mise à niveau.

Pour restaurer une sauvegarde complète, fermez l’application puis remplacez `courses.db` par le fichier sauvegardé. Conservez la base actuelle si vous souhaitez pouvoir revenir en arrière.

## Vérification

```sh
python3 -m unittest discover -s tests -v
```

Les tests utilisent des bases temporaires et vérifient la migration, les filtres, le tri, les priorités, la validation du nom, l’échange JSON et la sauvegarde des pièces jointes. Sur une machine sans bureau, démarrez Xvfb et définissez `DISPLAY` avant de les exécuter.
