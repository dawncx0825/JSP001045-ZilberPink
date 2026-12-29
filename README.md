# Zilber–Pink over the complex numbers

**Xiru An** · [MathDB 316098](https://mathdb.com/p/jcdc618e50da/zilber-pink-conjecture) · [JSP-001045](https://github.com/TheJustinSunPrize/awards/blob/main/problems/mathdb-pilot.md)

Both papers study the finiteness of inclusion-maximal atypical components in a fixed complex semiabelian variety or mixed Shimura variety. They take different routes through the semiabelian case.

## Papers and proof strategies

| Paper | Argument | Relation to Lean |
| --- | --- | --- |
| **1. [Optimal subvarieties in semiabelian fibres](paper/transfer.pdf)** · 26 December 2026 · [LaTeX](paper/transfer.tex) | An exact identity for differences of defects transfers optimality from a fibre to a universal mixed Shimura variety. [OpenAI’s degree theorem](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026/build/main.tex#L197-L238) then gives finiteness. | The transfer identity is a separate result. The Lean proof of finiteness does not invoke it. |
| **2. [Maximal atypical intersections via marked one-motives and mixed Shimura uniformization](paper/marked.pdf)** · 29 December 2026 · [LaTeX](paper/marked.tex) | A marked logarithm gives a rank comparison inside the original semiabelian variety. Arithmetic descent gives finiteness. The mixed argument uses optimal lifts and degree bounds, and the paper constructs compatible algebraic models. | **Companion to the Lean submission.** The text explains the main steps in mathematical notation. Appendix A and the links in the proofs identify the corresponding declarations. |

## Companion paper and Lean declarations

The links below point to [the version submitted for review](https://github.com/dawncx0825/JSP001045-ZilberPink/tree/dcc83fba67c7c826dbc4f48b7117fd682163087c) at commit `dcc83fba67c7`. Its entry theorem [`JSP1045.mathdb_316098_complete`](https://github.com/dawncx0825/JSP001045-ZilberPink/blob/dcc83fba67c7c826dbc4f48b7117fd682163087c/Submission.lean#L10) combines both finiteness statements with the construction of a compatible system and the comparison of analytic germs at every point.

| Companion paper | Mathematical step | Lean sources at the submitted revision |
| --- | --- | --- |
| §1 | Fixed ambient dimension, maximality and the two classes of special subvarieties | [Statement](https://github.com/dawncx0825/JSP001045-ZilberPink/blob/dcc83fba67c7c826dbc4f48b7117fd682163087c/lean/JSP1045/Statement.lean) |
| §§2–3 | Rigidity modulo a torsion coset, bounded arithmetic cost and finiteness over the complex numbers | [QuotientLeaf](https://github.com/dawncx0825/JSP001045-ZilberPink/blob/dcc83fba67c7c826dbc4f48b7117fd682163087c/lean/JSP1045/QuotientLeaf.lean) · [DirectFinite](https://github.com/dawncx0825/JSP001045-ZilberPink/blob/dcc83fba67c7c826dbc4f48b7117fd682163087c/lean/JSP1045/DirectFinite.lean) · [SemiFinal](https://github.com/dawncx0825/JSP001045-ZilberPink/blob/dcc83fba67c7c826dbc4f48b7117fd682163087c/lean/JSP1045/SemiFinal.lean) |
| §4 | Full Hecke images and the adaptation of OpenAI’s degree argument to prove finiteness in every compatible system | [HeckeUnion](https://github.com/dawncx0825/JSP001045-ZilberPink/blob/dcc83fba67c7c826dbc4f48b7117fd682163087c/lean/JSP1045/HeckeUnion.lean) · [MixedFinal](https://github.com/dawncx0825/JSP001045-ZilberPink/blob/dcc83fba67c7c826dbc4f48b7117fd682163087c/lean/JSP1045/MixedFinal.lean) · [Solution](https://github.com/dawncx0825/JSP001045-ZilberPink/blob/dcc83fba67c7c826dbc4f48b7117fd682163087c/lean/JSP1045/Solution.lean) |
| §5 | Finite adelic decomposition, cusp estimates and coordinates for the pure base | [AdeleProduct](https://github.com/dawncx0825/JSP001045-ZilberPink/blob/dcc83fba67c7c826dbc4f48b7117fd682163087c/lean/JSP1045/AdeleProduct.lean) · [PinkCuspCover](https://github.com/dawncx0825/JSP001045-ZilberPink/blob/dcc83fba67c7c826dbc4f48b7117fd682163087c/lean/JSP1045/PinkCuspCover.lean) · [PinkPolarBranch](https://github.com/dawncx0825/JSP001045-ZilberPink/blob/dcc83fba67c7c826dbc4f48b7117fd682163087c/lean/JSP1045/PinkPolarBranch.lean) |
| §6 | Theta coordinates, algebraicity of maps between levels and analytic descent through ramification | [PinkJacobiPair](https://github.com/dawncx0825/JSP001045-ZilberPink/blob/dcc83fba67c7c826dbc4f48b7117fd682163087c/lean/JSP1045/PinkJacobiPair.lean) · [PinkAllStalks](https://github.com/dawncx0825/JSP001045-ZilberPink/blob/dcc83fba67c7c826dbc4f48b7117fd682163087c/lean/JSP1045/PinkAllStalks.lean) · [PinkCuspFinal](https://github.com/dawncx0825/JSP001045-ZilberPink/blob/dcc83fba67c7c826dbc4f48b7117fd682163087c/lean/JSP1045/PinkCuspFinal.lean) |

Section 4 proves finiteness for **every** compatible system. Sections 5–6 construct **one** such system simultaneously for all data and levels. This supplies the existence assertion in the combined theorem.

## Verification

The [entry on main](Submission.lean) contains the earlier finiteness theorem `JSP1045.mathdb_316098`. To check the complete theorem discussed in Paper 2, use the pinned revision in a separate worktree.

```sh
git fetch origin lean-jsp1045-uniformization
git worktree add --detach ../jsp1045-complete dcc83fba67c7c826dbc4f48b7117fd682163087c
cd ../jsp1045-complete
sh check.sh
```

See the [build guide](https://github.com/dawncx0825/JSP001045-ZilberPink/blob/dcc83fba67c7c826dbc4f48b7117fd682163087c/lean/README.md) for dependencies, attribution and replay scope, and the [axiom audit](https://github.com/dawncx0825/JSP001045-ZilberPink/blob/dcc83fba67c7c826dbc4f48b7117fd682163087c/lean/evidence/uniformization/UniformizationAudit.txt) for the entry checks. Lean checks the formal statements and proofs. The companion paper is a mathematical exposition. MathDB determines scope and priority separately.

To build the papers, run `tectonic transfer.tex` and `tectonic marked.tex` from `paper/`.

## Paper 1 · The transfer identity

For each irreducible closed $Z$ in a fibre, let $C_Z$ be the connected subgroup underlying its smallest torsion coset. A point $x$ gives a one-motive mapping $1$ to $x$. The kernel of the resulting Mumford–Tate group over the group of the fibre homology defines a second connected subgroup $D_x$. Proposition 5 gives a unique largest such subgroup $D_Z$ attained on $Z$.

For any $W\subseteq U$ in the same fibre, Theorem 2 proves

$$
(\delta_P(U)-\delta_P(W))-(\delta_G(U)-\delta_G(W))
=\dim(D_U\cap C_W)-\dim D_W\ge 0.
$$

Thus every optimum in the fibre remains optimal in the total space. Corollary 6 transfers the same degree bound to every fibre of a fixed family. Theorem 1 covers arbitrary complex semiabelian varieties, including non-split extensions, and mixed Shimura varieties in Pink's sense. The last step tests atypicality in the original ambient dimension, allowing the whole input variety as a component.

### Sources and contribution for Paper 1

- [Gu and Huang, §5.1](https://arxiv.org/pdf/2410.17755v3#page=31) supply the universal one-motive model. The paper does not use their classification of special fibres or Lemma 7.11. Its final example explains why a finite isogeny kernel matters.
- [Dill and Ottolini, §4](https://arxiv.org/pdf/2612.22379v1#page=6) already compare defects via Ribet optimality. [Eskandari and Murty, Theorem 3.3.1](https://peskandari.faculty.uwinnipeg.ca/On_the_fundamental_group_of_an_extension.pdf#page=10) give the general tensor-category criterion used in Lemma 4. Earlier expositions on MathDB discuss the implication from mixed Shimura to semiabelian finiteness.
- The argument here uses countability of marked quotient extensions to obtain a subgroup for an entire subvariety. This yields the exact dimension identity above without spreading torsion translates or assuming that all special fibre components are torsion cosets. The mixed degree theorem is due to OpenAI. OpenAI Codex assisted in developing, checking and writing the argument.
