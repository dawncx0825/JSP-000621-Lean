"""Read the edge list produced by Trace.lean on standard input."""
import sys
from collections import defaultdict, deque

graph = defaultdict(list)
for line in sys.stdin:
    fields = line.split()
    if len(fields) == 2:
        caller, ref = fields
        graph[caller].append(ref)

root = "JSP621.erdos_757"
if root not in graph:
    raise SystemExit("Missing root. Check the Lean output.")
queue = deque([root])
paths = {root: [root]}
while queue:
    caller = queue.popleft()
    for ref in sorted(graph[caller]):
        if ref not in paths:
            paths[ref] = paths[caller] + [ref]
            queue.append(ref)

for key in ("TerminalTriple.essential_cases", "Terminal.no_low_pair",
            "Terminal.no_essential_pair", "Terminal.essential_pair_connected",
            "Terminal.no_spoke", "FTable.expand", "SpansTwo.connected",
            "Copy.rim_compatible", "ColumnBill.tie", "ColumnBill.with_arm",
            "ColumnEdit.saving", "Crown.column_full", "Crown.pivot",
            "SharedRow.hub_cubic"):
    hits = [n for n in paths if n.endswith("." + key)]
    print(key, ":", " | ".join(" -> ".join(paths[n]) for n in hits) or "no path found")
