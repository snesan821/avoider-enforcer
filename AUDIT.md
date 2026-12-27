# What was checked, and how

27 December 2026 · Sri Nesan

| What | How | Result |
|---|---|---|
| Theorem 1, both parts | Proved in Lean 4.34.1 with Mathlib. `lake build` in the folder `lean` | No errors, no warnings. Axioms `propext`, `Classical.choice`, `Quot.sound` |
| The compiled proof of Theorem 1 | Every module of the present files replayed by `leanchecker`, the checker that comes with Lean | No errors, 20 of 20 modules |
| That the Lean statements say what the paper says | Compared by AI models. Short enough to compare yourself | Agree |
| The written proof | Read line by line by an AI model after it was written | One wrong sentence in Lemma 3 corrected, small gaps in the wording closed. No gap known |
| Single steps of the proof | A separate program, on all boards of pairs and triples with 5 and 7 vertices that satisfy Lemma 3 and on random ones with 9 and 11 | No exception |
| Theorem 1 on small boards | All boards of pairs and triples with 5 to 8 vertices and at least four edges at every vertex, reduced to those where no edge can be left out | Enforcer wins all of them |
| The Fano plane | By hand in Section 6, in Lean as `FigureNine.fanoLoses`, and in `verify.py` | Avoider wins |
| The five-cycle after Lemma 3 | By hand and in `verify.py` | Avoider wins. **Not in Lean** |
| That the answer is new | We know of no earlier one. An AI assistant searched the public web, arXiv and the 2026 proceedings on 27 December 2026 and found no earlier answer. Such a search can miss one. | **Not certain** |
| The paper as a whole | Refereeing by a mathematician | Not done |

**How the build was tested.** The project was copied to an empty folder and built with one thread per process and without fetching anything. The compiled Mathlib was already on the machine at the commit given in `lake-manifest.json`. The download by `lake exe cache get` was therefore not part of the test. The replay was made on the present files, one module at a time. To repeat it after the build, run `lake env leanchecker Statement` in the folder `lean`, and repeat it with the other module names, for example `Enforcer.Middle`. Give one name at a time, since one call with many names can need a great deal of memory.

## Paper and formal statement

| Paper | [Statement.lean](lean/Statement.lean) |
|---|---|
| Edges, a set of subsets of the vertices | `Edges`, with the condition `e ⊆ S` in both claims |
| Any two distinct edges share at most one vertex | `Linear` |
| Number of edges at a vertex | `degree` |
| Enforcer can force a win from a position | `Wins`. Enforcer needs one good move, and must answer every move of Avoider |
| An edge filled by Avoider, also an empty edge | `Wins.complete` |
| Enforcer moves last | `WinsLast`. He starts exactly when the number of vertices is odd |
| Theorem 1, four suffices | `MinimumFour`. The vertices may come from any type. Only the board is finite |
| Theorem 1, three fails | `MinimumThreeFails`. All edges have size three and the least degree is exactly three |

If no vertex is free and no edge is filled, no rule of `Wins` applies. So "not `WinsLast`" means that Avoider wins. The board must have a vertex, because an empty board without edges satisfies every condition on degrees and Enforcer does not win it.

## Where each step is proved

| Paper | Files in [lean/Enforcer](lean/Enforcer) |
|---|---|
| Section 2, reserving a singleton | Game: `Single.reserveLast` |
| Lemma 2 | Strategy: `againstLast`. Equality: `againstEq`, `Bad.tight` |
| Equations (1) to (4) | Weights, Counts, Board, Links, Turns: `Turn.gain`, `Turn.rise` |
| Lemma 3, forced pairs | Replies: `Failure.forced`, `Failure.matched` |
| Lemma 3, parity and the count | Parity, Critical: `Failure.three` |
| Lemma 3, the end | Middle: `Failure.noCheap`, `middle` |
| Lemma 4 | Bridge: `Bridge.wins` |
| The seven-vertex case | Entry: `seven` |
| Section 5, the test for the first move | Entry |
| Section 5, finding the move | Opening, Odd: `Start.wins` |
| Section 5, singletons, even and small boards | [Enforcer.lean](lean/Enforcer.lean) |
| Section 6 | Lower: `Safe.union`, `Safe.spare` |

For boards of five to seven vertices the paper goes through Lemma 3, while Lean uses the sufficient condition `Enough.wins` in Counts. The file Five has a counting inequality that is used, and a result for average degree that is not needed here.
