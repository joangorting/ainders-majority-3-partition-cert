#!/usr/bin/env python3
"""Write MANIFEST.sha256 for the package that contains this file (or for argv[1])."""
import hashlib
import os
import sys


def package_files(root):
    out = []
    for d, dirs, names in os.walk(root):
        dirs.sort()
        for x in names:
            p = os.path.relpath(os.path.join(d, x), root)
            if p != 'MANIFEST.sha256':
                out.append(p.replace(os.sep, '/'))
    return sorted(out)


def package_links(root):
    """every symbolic link in the package, to a file or to a folder; os.walk does not enter linked
    folders.  (A hard link cannot be told from the file itself; its content is hashed like any other.)"""
    out = []
    for d, dirs, names in os.walk(root):
        out += [os.path.relpath(os.path.join(d, x), root).replace(os.sep, '/')
                for x in dirs + names if os.path.islink(os.path.join(d, x))]
    return sorted(out)


def sha256(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        for b in iter(lambda: f.read(1 << 20), b''):
            h.update(b)
    return h.hexdigest()


if __name__ == '__main__':
    root = sys.argv[1] if len(sys.argv) > 1 else os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    if package_links(root):
        sys.exit('the package contains links: %s' % ', '.join(package_links(root)))
    lines = ['%s  %s\n' % (sha256(os.path.join(root, p)), p) for p in package_files(root)]
    with open(os.path.join(root, 'MANIFEST.sha256'), 'w') as f:
        f.writelines(lines)
    print(len(lines), 'files')
