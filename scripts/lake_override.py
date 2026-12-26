#!/usr/bin/env python3
"""lake_override.py DIR: a Lake packages file (lake --packages=FILE) that
takes hiss's Lean runtime from DIR, a hiss checkout's lean/ directory,
instead of the release lakefile.toml pins: for modules a newer translator
wrote, which may use runtime helpers the release does not have."""
import json
import os
import sys

ROOT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))

manifest = json.load(open(os.path.join(ROOT, "lake-manifest.json")))
manifest["packages"] = [{"type": "path", "scope": "", "name": "hiss", "manifestFile": "lake-manifest.json",
                         "inherited": False, "dir": os.path.relpath(os.path.abspath(sys.argv[1]), ROOT),
                         "configFile": "lakefile.toml"}]
json.dump(manifest, sys.stdout, indent=1)
print()
