# The sharp Sidon proportion in Erdős problem 757

Xiru An, 15 December 2026 · [PDF](Erdos-757.pdf) · [LaTeX](Erdos-757.tex)

Theorem 1 gives the sharp constant for real sets. Proposition 2 checks a counterexample to the marked-edge test in [Peilin Liu's first manuscript](https://github.com/peilinliu66-dev/number-theory-notes/blob/db012ce289bc6803402d1827601ba7cb976285fb/JSP-000621.tex#L1491-L1519). Lemmas 3–4 and Proposition 5 describe the split, the terminal expansion and the four-vertex estimate. The three-edge replacement itself is adapted from Liu's Lemma 11. Section 5 uses the Lean certificate for the full induction and the upper bound. The paper is a companion to the [complete proof](https://github.com/dawncx0825/JSP-000621-Lean/tree/055473060a851ca4e2678ac83b52ac126492bbfb).

## Reproduce the checks

From this directory run `python3 finite_check.py` with assertions enabled. This checks the cover calculation, 15 vertex deletions, the degree tests and all 30 ordered expansions (12, 12 and 6). Build with `tectonic Erdos-757.tex`. The figure is included, or regenerate it with `python3 diagram.py` using ReportLab.

For the proof dependencies, first follow the [build guide](../README.md#reproduce-the-proof). The scripts in this directory postdate the proof. To inspect the exact original revision, save the absolute path to this directory in PAPER, then run the following commands in a separate, built checkout of commit `055473060a851ca4e2678ac83b52ac126492bbfb`.

```bash
lake env lean "$PAPER/Trace.lean" > trace.txt
head -n 1 trace.txt
python3 "$PAPER/paths.py" < trace.txt > native.paths
tail -n +3 "$PAPER/paths.txt" > expected.paths
diff -u expected.paths native.paths
```

The first line should report only `propext`, `Classical.choice` and `Quot.sound`. The remaining lines list references inside the project. A second implementation reads the solution NDJSON export described in [the comparator instructions](../verification/COMPARISON.md). Run `python3 trace_export.py /path/to/solution.ndjson` from this directory. [Recorded results](paths.txt) include the original export hash. Re-exporting may change the file hash or the order of equally short paths.

Both checks follow syntactic constant references in declaration values, restricted to names containing JSP621. They agree on all 14 queries. A path shows where the fixed proof uses a declaration. Its absence does not rule out a mathematical influence or an equivalent argument elsewhere. Neither script replaces kernel checking.

## Dated evidence

[Selected activity records](public-events.json) transcribe the event IDs, timestamps, refs and resulting commits returned by the GitHub repository activity endpoints for [this project](https://api.github.com/repos/dawncx0825/JSP-000621-Lean/activity?per_page=100) and [Liu's project](https://api.github.com/repos/peilinliu66-dev/number-theory-notes/activity?per_page=100). These feeds are paginated and change over time. A repository event alone does not establish when the repository became public.

[PR 5822](https://github.com/TheJustinSunPrize/awards/pull/5822) originally requested Lean review and credited Liu's mathematical submission [PR 5819](https://github.com/TheJustinSunPrize/awards/pull/5819). This later paper explains the mathematical contribution in that pinned Lean proof. [PR 5830](https://github.com/TheJustinSunPrize/awards/pull/5830) acknowledges PR 5822 and describes a different treatment. The chronology does not determine how either author first noticed the exception.

See [attribution and sources](../ATTRIBUTION.md) for prior work. OpenAI Codex assisted extensively in the mathematics, Lean implementation, testing and exposition.
