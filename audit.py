# Copyright 2026 Khmura Ivan. SPDX-License-Identifier: Apache-2.0
"""Check archived reports, types and file hashes without invoking Lean."""
from pathlib import Path
import json
import hashlib
import re
root=Path(__file__).resolve().parent
def need(test,label):
    if not test:raise ValueError(label)
def verify():
    for index in ['SHA256SUMS','source.sha256']:
        for line in (root/index).read_text().splitlines():
            digest,name=line.split('  ',1)
            p=(root/name).resolve()
            need(p.is_relative_to(root) and hashlib.sha256(p.read_bytes()).hexdigest()==digest,name)
    cfg=json.loads((root/'config.json').read_text())
    need(len(set(cfg['theorem_names']))==15,'targets')
    need(set(cfg['permitted_axioms'])=={'propext','Quot.sound','Classical.choice'},'axioms')
    for f in root.glob('*.lean'):
        if f.name=='Challenge.lean':continue
        s=re.sub(r'/-.*?-/|--[^\n]*','',f.read_text(),flags=re.S)
        need(not re.search(r'\b(sorry|sorryAx|axiom|admit|unsafe|partial|native_decide|run_tac|run_cmd|implemented_by|Challenge)\b',s),f)
    for n in ('check','comparison'):
        obj=json.loads((root/'replay'/(n+'.json')).read_text())
        r=obj['report']
        ks=r['kernel_reports']
        need(obj['sandboxed'] is True and obj['judgement']=='accepted',n)
        need(set(ks)=={'Lean default','Lean paranoid','con-ron','con-leche','nanoda','lean4lean'},n)
        need(all(v['judgement']=='success' for v in ks.values()),n)
        need(r['check_axioms']['judgement']=='success',n)
        if n=='comparison':
            need(r['config']==cfg and r['compare_statements']['judgement']=='success',n)
        else:
            text=r['check_axioms']['output']['str']['string']
            need(text.startswith('Uses axioms: ') and set(text[13:].split(', '))<=set(cfg['permitted_axioms']),text)
        print(n,'6/6')
if __name__=='__main__':verify()
