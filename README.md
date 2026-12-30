# The cost of prescribed deletion deficits in union-closed families

**Cite v0.1.0** · Khmura, Ivan (2026) · Zenodo · [10.5281/zenodo.25798783](https://doi.org/10.5281/zenodo.25798783)

[Five-page note and proofs](paper/LayerCosts.pdf) · [Lean statements](Challenge.lean) · [Proofs](Solution.lean) · [Verification targets](config.json)

How small can a union-closed family be if we prescribe the frequencies of marked points after deletions? We work with integer deficits. For a finite family of distinct finite sets, erase a subset of the marked points from every set and count equal images only once. The deficit of a surviving point is the number of images omitting it minus the number containing it. Extra unmarked points are allowed. Each marked point occurs in the original family.

## Two points, arbitrary layers

Let x and y be distinct. Write dₓ and dᵧ for their original deficits, and d′ₓ and d′ᵧ for the respective deficits after deleting the other point. Put pᵢ = dᵢ − d′ᵢ. If the original deficits have the same parity and both drops are strictly positive, the exact minimum over all finite union-closed realizations is

$$
4+2(p_x+p_y)+\max\{|2d'_x-d_x|,|2d'_y-d_y|\}.
$$

For example, (7, 5) going to (2, 2) requires exactly 23 members. Neither surviving point reaches frequency one half. The example is a deduction from the general result.

## Guide to the formalization

| Result | Lean declarations | Where to start |
| --- | --- | --- |
| Exact cost with one full layer and at most two traces in each other layer | `LayerAudit.restricted_lower`, `restricted_attained` | [Inversion](Inversion.lean), [lower](Lower.lean), [upper](Upper.lean) |
| Exact two-point cost under both strict drops | `LayerAudit.pair_lower`, `pair_attained` | [Counting argument](PairCost.lean) |
| Lower bounds for any number of marks along nested deletions | `LayerAudit.chain_floor`, `chain_last`, `chain_pair` | [Variation](Variation.lean), [terminal pair](ChainPair.lean) |
| Realizability, transfer, deletion patterns and directed graphs | Eight declarations in `ProfileAudit` | [Specifications](Challenge.lean), [proofs](ProfileProof.lean) |

A layer consists of sets with the same unmarked part. For arbitrary profiles the deficits in each deletion row must share parity. This suffices for realization. The formula in Theorem 1 is an upper bound outside the restricted class. Theorem 2 gives conditions for equality. Theorem 3 charges a loss of distinct sets at each step of a deletion chain. The first two chain bounds work even without union closure.

The statements with a counterexample hypothesis are conditional. We do not settle Frankl's conjecture or the general minimum, or claim priority. Only the targets in the configuration are compared to Lean specifications. The illustrations in the note have no separate comparison targets.

## Reproduction

Run in the project root on Linux. For a quick local check of the shipped files, source hashes and archived verifier reports, use Python 3.10+ and its standard library.

```sh
python3 -B audit.py
```

With Lean 4.37.1 (see [toolchain](lean-toolchain)), Git, Bash, GNU coreutils and mathlib at [58f6e1a](https://github.com/leanprover-community/mathlib4/commit/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf), fetch dependencies and build the proofs and separate specification.

```sh
lake exe cache get
lake build Solution Challenge
```

Import `Solution` to use the results. Only the separate specification `Challenge.lean` uses placeholders. Do not import both modules together. To repeat the export, sandboxed kernel checks and statement comparison, use a fresh working copy with dependencies installed and functioning bubblewrap. This rewrites the logs and receipts under `replay/`, so audit the shipped copy first.

```sh
bash verify.sh
```

On 29 December 2026, `lake check --paranoid` and `lake comparator --paranoid` accepted the solution for all 15 targets. Each reported six successful checkers. See [check](replay/check.json) and [comparison](replay/comparison.json). The only permitted axioms were `propext`, `Classical.choice` and `Quot.sound`. The comparison checks the Lean statements. Their correspondence with the note is a human review question. The hashes provide integrity checks within this distribution.

To typeset the note, run `pdflatex LayerCosts.tex` twice in `paper/` with AMS-LaTeX, Latin Modern and the packages listed in [style.tex](paper/style.tex).

## Sources and credit

The note cites [Long on projection collisions](https://github.com/long-mathematics/frankl-union-closed-sets/blob/7ceeb46451867e7c180c6c7b59b35041cdd374cb/research/full-conjecture/projection/simultaneous.md), [Long on trace laws](https://github.com/long-mathematics/frankl-union-closed-sets/blob/7ceeb46451867e7c180c6c7b59b35041cdd374cb/research/full-conjecture/union-products/traces.md), the exterior labels of [Marić, Vučković and Živković, Appendix A.2](https://arxiv.org/abs/1902.08765v1) and [Martin on Möbius inversion](https://jlmartin.ku.edu/CombinatoricsNotes.pdf).

**Khmura Ivan**. AI-assisted research, proofs, implementation and exposition. The project used OpenAI ChatGPT and Codex, with DeepSeek agents also contributing to earlier exploration. [Apache-2.0](LICENSE) for original code and [CC BY 4.0](paper/LICENSE.txt) for original text. See [NOTICE](NOTICE).
