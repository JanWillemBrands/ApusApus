#!/usr/bin/env python3
#
# translate.py — turn ApusApus's test grammars into tinyGLL notation (tools/tinygll/check.sh).
#
# Usage: translate.py CoreGrammarTests.swift LL1DetectionTests.swift ... > corpus.json
#
# Each `TestCase(grammar: #"..."#, pass: [...], fail: [...], label: "...")` whose terminals are
# single characters becomes a tinyGLL grammar: terminals become lowercase letters (other
# characters get a free letter), nonterminals uppercase letters with the start symbol as S,
# "" becomes ε; the pass and fail inputs are mapped with the same table. Cases with
# annotations, regexes or multi-character terminals are skipped and counted.
import re, sys, json, string
files = sys.argv[1:]
cases = []; skipped = {}
def skip(r): skipped[r] = skipped.get(r, 0) + 1
tokre = re.compile(r'\s*("(?:[^"\\]|\\.)*"|[A-Za-z_][A-Za-z0-9_]*|[=|.()\[\]{}<>]|\S)')
for f in files:
    src = open(f).read()
    for m in re.finditer(r'TestCase\((.*?)label:\s*"([^"]*)"\s*\)', src, re.S):
        body, label = m.group(1), m.group(2)
        gm = re.search(r'grammar:\s*#"(.*?)"#', body, re.S)
        if not gm: continue
        g = gm.group(1)
        def strs(key):
            km = re.search(key + r':\s*\[(.*?)\]', body, re.S)
            return re.findall(r'"((?:[^"\\]|\\.)*)"', km.group(1)) if km else []
        passes, fails = strs('pass'), strs('fail')
        if '@' in g or '/' in g or '#' in g: skip('annotation/regex'); continue
        toks = []; pos = 0; bad = False
        while pos < len(g):
            mm = tokre.match(g, pos)
            if not mm: break
            t = mm.group(1); pos = mm.end()
            if t.strip() == '': break
            toks.append(t)
        terms = [t[1:-1] for t in toks if t.startswith('"')]
        if any(len(t) > 1 for t in terms): skip('multi-character terminal'); continue
        names = []
        for i, t in enumerate(toks):
            if re.match(r'[A-Za-z_]', t) and t not in names: names.append(t)
        lhs = [toks[i] for i in range(len(toks) - 1) if re.match(r'[A-Za-z_]', toks[i]) and toks[i+1] == '=']
        if not lhs: skip('no production'); continue
        if len(names) > 26: skip('too many nonterminals'); continue
        # nonterminal names: start symbol -> S, others -> other capitals
        caps = [c for c in string.ascii_uppercase if c != 'S']
        ntmap = {lhs[0]: 'S'}
        for n in names:
            if n not in ntmap: ntmap[n] = caps.pop(0)
        # terminals: lowercase letters stay, others get a free lowercase letter
        tset = [t for t in terms if t]
        free = [c for c in string.ascii_lowercase if c not in tset]
        tmap = {}
        for t in tset:
            if t not in tmap: tmap[t] = t if t in string.ascii_lowercase else free.pop(0)
        other = free.pop(0) if free else None   # for input characters the grammar does not know
        out = []
        for t in toks:
            if t.startswith('"'):
                v = t[1:-1]; out.append(tmap[v] if v else 'ε')
            elif re.match(r'[A-Za-z_]', t): out.append(ntmap[t])
            else: out.append(t)
        def msg(s):
            s = s.replace(' ', '')
            if any(ch not in tmap and other is None for ch in s): return None
            return ''.join(tmap.get(ch, other) for ch in s)
        P = [msg(s) for s in passes]; F = [msg(s) for s in fails]
        if None in P or None in F: skip('input not mappable'); continue
        cases.append({'file': f.split('/')[-1], 'label': label, 'grammar': ' '.join(out), 'pass': P, 'fail': F})
print(json.dumps({'cases': cases, 'skipped': skipped}))
