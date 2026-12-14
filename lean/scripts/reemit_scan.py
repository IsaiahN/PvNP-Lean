#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Re-emit ONLY the Rung<s>wScan.lean files (s=6..11) after the And-chain fix."""
import importlib.util, json, os

EMITTER = r'C:\Users\Admin\Desktop\decode\PvNP-Lean\lean\scripts\gen_scan_stratum10_lean.py'
MAPS = r'C:\Users\Admin\Desktop\decode\LeanReceipts\scripts\n10_strata10_maps.json'
STRATA = r'C:\Users\Admin\Desktop\decode\LeanReceipts\scripts\n10_strata.json'
ROOT = r'C:\Users\Admin\Desktop\decode\PvNP-Lean\lean\LeanReceipts'

spec = importlib.util.spec_from_file_location('emit10', EMITTER)
mod = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)
maps = json.load(open(MAPS))
strata = json.load(open(STRATA))
for s in range(6, 12):
    name = f'Rung{s}wScan.lean'
    text = mod.gen(s, maps[str(s)], strata[str(s)])[name]
    data = text.replace('\r\n', '\n').encode('utf-8')
    with open(os.path.join(ROOT, name), 'wb') as f:
        f.write(data)
    print(f'wrote {name} ({len(data)} bytes)')
