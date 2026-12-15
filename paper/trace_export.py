"""Trace syntactic proof-body references inside JSP621 in a Lean4Export 3.1 file.
Run on the solution export described in verification/COMPARISON.md.
A positive path witnesses an occurrence. No conclusion of logical necessity follows.
"""
import hashlib
import json
import sys
from array import array
from collections import deque

SHA = "c614f3ee697e441bd4f3ea308bc1665c9e978f55dcf582742f55196a3c317fba"
root = "JSP621.erdos_757"
names = [""]
left, right, third = (array("i") for _ in range(3))
bodies = {}
digest = hashlib.sha256()
with open(sys.argv[1],"rb") as src:
    for line in src:
        digest.update(line)
        row = json.loads(line)
        if "in" in row:
            part = row.get("str") or row["num"]
            pre = names[part["pre"]]
            assert row["in"] == len(names)
            names.append((pre + "." if pre else "") + str(part.get("str",part.get("i"))))
        elif "ie" in row:
            assert row["ie"] == len(left)
            a = b = c = 0
            if "const" in row:
                a = -row["const"]["name"]
            elif "app" in row:
                a,b = row["app"]["fn"]+1,row["app"]["arg"]+1
            elif "proj" in row:
                a = row["proj"]["struct"]+1
            elif "letE" in row or "lam" in row or "forallE" in row:
                p = row.get("letE") or row.get("lam") or row["forallE"]
                a,b,c = p["body"]+1,p["type"]+1,p.get("value",-1)+1
            elif not ({"bvar","lit","sort","natVal","strVal"} & row.keys()):
                raise ValueError(row)
            left.append(a)
            right.append(b)
            third.append(c)
        else:
            d = row.get("thm") or row.get("def") or row.get("opaque")
            if d and "value" in d and "JSP621" in names[d["name"]]:
                bodies[names[d["name"]]] = d["value"]
print("Solution SHA-256",digest.hexdigest())
print("Matches archived export:",digest.hexdigest() == SHA)
assert root in bodies
def refs(i):
    todo, seen = [i], set()
    while todo:
        j = todo.pop()
        if j in seen:
            continue
        seen.add(j)
        if left[j] < 0:
            name = names[-left[j]]
            if "JSP621" in name:
                yield name
        else:
            todo.extend(v-1 for v in (left[j],right[j],third[j]) if v)
paths = {root:[root]}
queue = deque([root])
while queue:
    node = queue.popleft()
    if node not in bodies:
        continue
    for name in sorted(set(refs(bodies[node]))):
        if name not in paths:
            paths[name] = paths[node]+[name]
            queue.append(name)
for key in ("TerminalTriple.essential_cases","Terminal.no_low_pair","Terminal.no_essential_pair",
            "Terminal.essential_pair_connected","Terminal.no_spoke","FTable.expand",
            "SpansTwo.connected","Copy.rim_compatible","ColumnBill.tie","ColumnBill.with_arm",
            "ColumnEdit.saving","Crown.column_full","Crown.pivot","SharedRow.hub_cubic"):
    hits = [n for n in paths if n.endswith("."+key)]
    print(key,":", " | ".join(" -> ".join(paths[n]) for n in hits) or "no path found")
