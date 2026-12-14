#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Emit the s=6..11 strata files with the published emitter, into the PvNP-Lean
LeanReceipts lane. Does NOT overwrite existing files (the s=6 lane is kept).
Usage: python emit_strata611.py [--force s7,s8,...]
"""
import importlib.util, json, os, sys

EMITTER = r'C:\Users\Admin\Desktop\decode\PvNP-Lean\lean\scripts\gen_scan_stratum10_lean.py'
MAPS = r'C:\Users\Admin\Desktop\decode\LeanReceipts\scripts\n10_strata10_maps.json'
STRATA = r'C:\Users\Admin\Desktop\decode\LeanReceipts\scripts\n10_strata.json'
ROOT = r'C:\Users\Admin\Desktop\decode\PvNP-Lean\lean\LeanReceipts'

spec = importlib.util.spec_from_file_location('emit10', EMITTER)
mod = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)

maps = json.load(open(MAPS))
strata = json.load(open(STRATA))

force = set()
for a in sys.argv[1:]:
    if a.startswith('--force='):
        force = set(int(x) for x in a.split('=', 1)[1].split(',') if x)

for s in range(6, 12):
    rep = maps[str(s)]
    d = strata[str(s)]
    for name, text in mod.gen(s, rep, d).items():
        path = os.path.join(ROOT, name)
        exists = os.path.exists(path)
        if exists and s not in force:
            print(f'keep   {name} (exists)', flush=True)
            continue
        data = text.replace('\r\n', '\n').encode('utf-8')
        with open(path, 'wb') as f:
            f.write(data)
        print(f'wrote  {name} ({len(data)} bytes)', flush=True)
