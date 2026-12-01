# OrganiseTesCours 7

![Coding Time: not tracked · Lines of Code: 1629 · Lines of Comments: 76 · Repo Size: 170 KiB · Views: GitHub Traffic · Release Downloads: no assets](repo-metrics.svg)

[GitHub Traffic](https://github.com/lolo34dr/OrganiseTesCours/graphs/traffic) · [Update workflow](https://github.com/lolo34dr/OrganiseTesCours/actions/workflows/update-version.yml)

<sub>Snapshot: 2026-12-01 · Source lines counted with cloc, excluding common dependency and build directories. Downloads count GitHub release assets.</sub>

Une application de bureau en français pour organiser ses cours, ses documents et ses révisions. Python 3 avec Tkinter et SQLite suffit ; aucun paquet pip n'est obligatoire.

## Organiser les cours

- Tableau de bord : cours à faire, terminés et en retard.
- Recherche par nom ou professeur ; filtres par statut et échéances des sept prochains jours.
- Tri par échéance, nom ou priorité (basse, normale, haute).
- Création avec description, professeur, échéance et priorité ; validation des dates.
- Pièces jointes compressées et conservées dans la base SQLite.
- Sauvegarde complète SQLite et import/export JSON incluant les cours, les documents et les pièces jointes. Les imports sont vérifiés avant l'ajout des données ; les cours existants sont conservés.

## Éditeur de documents intégré

Sélectionnez un cours puis cliquez sur **Documents / éditeur**. Créez autant de documents que nécessaire, ouvrez-les par double-clic, dupliquez-les ou supprimez-les depuis la bibliothèque.

L'éditeur propose :

- Polices, tailles, gras, italique, souligné et barré.
- Couleur du texte, surlignage, titres, alignement gauche/centré/droite.
- Listes à puces et numérotées, suppression de la mise en forme.
- Copier/couper/coller, annuler/rétablir le texte **et** sa mise en forme.
- Recherche avec ou sans respect de la casse, remplacement de toutes les occurrences.
- Compteur de mots/caractères et indication des modifications non enregistrées.
- Enregistrement dans le cours, avec confirmation avant de fermer un document modifié ou l'application.

### Formats

| Format | Import | Export | Usage |
| --- | --- | --- | --- |
| OTDOC | Oui | Oui | Texte et mise en forme de l'éditeur, modifiables sans perte |
| DOCX | Texte et styles simples | Texte et styles simples | Échange avec Word ou LibreOffice |
| HTML | Non | Oui | Lecture dans un navigateur, impression ou enregistrement en PDF via le navigateur |
| TXT UTF-8 | Oui | Oui | Texte brut, sans mise en forme |

Cet éditeur n'est pas une reproduction complète de Microsoft Word. L'import DOCX demande confirmation : images, tableaux, commentaires, en-têtes et mise en page avancée ne sont pas conservés. Les tableaux sont importés sous forme de texte. Il n'y a pas de correcteur orthographique, de suivi des modifications ni de pagination interactive. Les listes sont des préfixes textuels ; elles ne se renumérotent pas automatiquement.

L'enregistrement se fait avec **Enregistrer / Ctrl+S** ; il n'y a pas d'enregistrement automatique. L'export d'un fichier ne remplace pas l'enregistrement dans le cours. Les sauvegardes incluent les données déjà enregistrées.

## Installation et lancement

Python 3 et Git doivent être installés.

```sh
git clone https://github.com/lolo34dr/OrganiseTesCours.git
cd OrganiseTesCours
python main.py
```

Sur Linux, utilisez `python3` si nécessaire. Sur Ubuntu/Debian, installez Tkinter avec `sudo apt install python3-tk`. Un environnement graphique est nécessaire. Le paquet `tkcalendar` reste facultatif pour le sélecteur de date.

Pour mettre à jour, enregistrez vos documents, sauvegardez la base puis fermez l'application :

```sh
git pull origin main
python main.py
```

Téléchargez le projet complet si vous n'utilisez pas Git : `main.py` a besoin du module `documents.py` placé à côté. La notification de mise à jour ouvre désormais le dépôt complet, sans remplacer du code pendant l'édition.

## Données et sauvegardes

La base `courses.db` est créée dans le répertoire de travail. Les anciennes bases sont migrées automatiquement pour les priorités et les documents, sans supprimer les cours. Faites une copie de la base avant une mise à niveau.

**Sauvegarder la base** inclut les cours, les pièces jointes et les documents enregistrés. Pour restaurer, fermez l'application puis remplacez `courses.db` par le fichier sauvegardé ; conservez une copie de la base précédente.

Les anciens fichiers JSON restent importables. Les anciens exports ne contenant que des chemins de fichiers ne permettent pas de récupérer leurs pièces jointes : utilisez une sauvegarde SQLite ou un nouvel export JSON pour les transférer.

## Raccourcis

| Contexte | Raccourcis |
| --- | --- |
| Cours | Ctrl+N : créer, Ctrl+S : enregistrer, Ctrl+F : rechercher |
| Éditeur | Ctrl+S : enregistrer, Ctrl+Z / Ctrl+Y : annuler / rétablir |
| Éditeur | Ctrl+B / Ctrl+I / Ctrl+U : gras / italique / souligné, Ctrl+F : rechercher |

## Vérification

```sh
python -m unittest discover -s tests -v
```

Les 14 tests utilisent des bases temporaires et une véritable interface Tk : migration, filtres, création des cours, mise en forme, historique, persistance, bibliothèque, échanges DOCX/OTDOC, sauvegardes et imports invalides. Sur une machine sans bureau, démarrez Xvfb et définissez `DISPLAY` avant de lancer les tests. La lecture et l'écriture DOCX ont également été vérifiées avec `python-docx` comme outil externe de validation ; cette bibliothèque n'est pas une dépendance de l'application.
