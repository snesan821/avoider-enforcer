# Four edges at every vertex suffice for Enforcer

Sri Nesan · 27 December 2026

Avoider and Enforcer take turns choosing free vertices of a hypergraph, one at a time. Avoider loses if she ends up with all vertices of some edge. On which boards can Enforcer force this? **If every edge has at most three vertices, two edges never share more than one vertex, and every vertex lies on at least four edges, then Enforcer wins when he has the last move.** Three edges at every vertex are not enough.

[Read the paper](paper.pdf) (8 pages) · [Source](paper.tex) · [Proof guide](AUDIT.md) · [Formal statement](lean/Statement.lean)

## An example

Take nine points in a 3 × 3 grid and the twelve lines of three points in the plane over the integers modulo 3. Every point lies on four lines. Enforcer moves first and last, and wins. Now take the Fano plane, with seven points and seven lines of three points. Every point lies on three lines, and Avoider wins. The script [verify.py](verify.py) solves both boards by trying every move.

## Result

The board is a finite set with at least one vertex. Its edges form a set of subsets, so an edge cannot be repeated. Edges with two, one or no vertices are allowed, and an empty edge counts as a win for Enforcer. The last player moves first if the number of vertices is odd and second if it is even.

* **Four suffices.** With at least four edges at every vertex Enforcer wins as last player, however large the board.
* **Three does not.** There are boards with three edges at every vertex, or at all vertices but one, on which Avoider wins.

## The question

[Galliot, Gledel and Parreau, 22 May 2026, Conjecture 36, p. 25](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i2p33/pdf#page=25) conjectured that some constant minimum degree is enough. They proved that four is enough if the board has a cut vertex, and their Figure 9 shows that three is not. The conjecture is also on [p. 21 of their preprint, 27 March 2025](https://arxiv.org/pdf/2503.21672v1#page=21). We prove it with the constant four for all boards. We know of no earlier proof, but we have compared our result only with this paper.

## The idea

Drop an edge when Enforcer takes one of its vertices. Give the others weight 1, 2 or 4 if three, two or one of their vertices are free. Each move by Avoider doubles the weight of every edge she touches. If the weight is larger than the number of free vertices and Avoider moves last, Enforcer wins.

If Enforcer moves last, he must be able to leave one vertex aside for his last move. The main step is Lemma 3. If every move failed there, the cheaper vertices would fall into pairs, and a parity argument and a count would leave exactly three others. Each of the three would share an edge with exactly one of the other two, which is impossible.

## Check it yourself

**1. Read one file, [lean/Statement.lean](lean/Statement.lean).** It has all definitions and the claims `MinimumFour` and `MinimumThreeFails`. Compare them with Theorem 1 of the paper. This is the part Lean cannot do for you.

**2. Let Lean check the proof.** You need Git, curl, the Lean installer [elan](https://github.com/leanprover/elan), about 12 GB of free disk space and 8 GB of memory. In a terminal, in this folder:

```sh
cd lean
lake exe cache get
lake build
```

The first command inside `lean` fetches the right version of Lean and a compiled copy of the library Mathlib, several gigabytes in all. The second checks our proof. That took about two minutes. If memory runs short, use `LEAN_NUM_THREADS=1 lake build`.

The output should contain these two lines, each after a prefix such as `info: Enforcer.lean:121:0:`, and end with `Build completed successfully`:

```text
'Enforcer.minimumFour' depends on axioms: [propext, Classical.choice, Quot.sound]
'Enforcer.minimumThreeFails' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are the three standard axioms of Lean and Mathlib. An unfinished proof would show the word `sorryAx` here.

**3. Play the small boards.** `python3 verify.py` needs only Python 3.9 or later. It takes about a second and solves small boards by trying every move. These are tests and prove nothing about larger boards.

## Files

| File | What it is |
|---|---|
| [paper.pdf](paper.pdf), [paper.tex](paper.tex) | The paper and its source |
| [lean/Statement.lean](lean/Statement.lean) | The definitions and the claims in Lean |
| [lean/Enforcer.lean](lean/Enforcer.lean), [lean/Enforcer](lean/Enforcer) | The Lean proof |
| [AUDIT.md](AUDIT.md) | What was checked and how, a guide to the proof |
| [verify.py](verify.py) | Small boards, solved by trying every move |

To rebuild the PDF run `pdflatex paper.tex` twice, or use any other LaTeX program.

## Who did what

OpenAI’s GPT-6.3 Astra found the proof and wrote the Lean proof. Anthropic’s Claude Opus 5.6 checked an earlier proof that used a computer count, then read this one line by line, corrected the text and tested the steps on small boards. Sri Nesan ran the project and takes responsibility for the paper. No mathematician has refereed it yet.

Code is under the MIT License. The paper and the explanatory text are under CC BY 4.0. See [LICENSE](LICENSE).
