# Zilber–Pink over the complex numbers

**Xiru An** · [MathDB 316098](https://mathdb.com/p/jcdc618e50da/zilber-pink-conjecture) · [JSP-001045](https://github.com/TheJustinSunPrize/awards/blob/main/problems/mathdb-pilot.md)

## Lean formalization

[Submission.lean](Submission.lean) is the MathDB entry. Run `sh check.sh` from the repository root with elan, Python 3.10+ and curl available. The script downloads the pinned OpenAI source archive. Set `OPENAI_MATH_LEAN` to an absolute path to a local archive or its extracted `lean` directory to use an existing copy. See the [proof guide](lean/README.md) for the build, verification scope and exact definitions.

[Main theorem](lean/JSP1045/PinkCuspFinal.lean) · [Expanded statement](lean/JSP1045/Statement.lean) · [Proof guide and build instructions](lean/README.md) · [Axiom audit](lean/evidence/uniformization/UniformizationAudit.txt)

The theorem `JSP1045.mathdb_316098_complete` proves the two finiteness clauses and constructs compatible algebraic models of the mixed Shimura double quotients at every compact open level. It includes full analytic structure sheaf comparison. The theorem `JSP1045.system_exists` has no input hypotheses. The conclusion concerns inclusion-maximal atypical components in the fixed ambient variety. The proof uses a direct marked one-motive argument for the semiabelian case and adapts the OpenAI degree argument for the mixed case. The [proof guide](lean/README.md) describes the definition of the algebraic system, upstream contributions and the scope of local verification. MathDB's scope and priority decisions are separate.

## Mathematical paper · Optimal subvarieties in semiabelian fibres

**Xiru An** · 26 December 2026 · [JSP-001045](https://github.com/TheJustinSunPrize/awards/blob/f6ef7124a8569d2549c2614c6cf64e8da9b32d5e/problems/catalog-1001-1022.md#JSP-001045) · [MathDB 316098](https://mathdb.com/p/316098/zilber-pink-conjecture)

[Paper (PDF)](paper/transfer.pdf) · [LaTeX](paper/transfer.tex) · [Lean project](lean/README.md)

The paper gives a direct proof of optimality transfer from a complex semiabelian fibre $G$ to the universal mixed Shimura variety $P$. It then applies [OpenAI's preprint, Theorem 1.1](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Effective-Zilber-Pink-for-mixed-Shimura-varieties-December-11-2026/build/main.tex#L197-L238) to deduce the requested finiteness in both ambient settings. The deduction relies on that theorem. The Lean project proves the finiteness statement by a different route. The paper’s transfer identity is a separate mathematical result.

## The comparison

For each irreducible closed $Z$ in a fibre, let $C_Z$ be the connected subgroup underlying its smallest torsion coset. A point $x$ gives a one-motive mapping $1$ to $x$. The kernel of the resulting Mumford–Tate group over the group of the fibre homology defines a second connected subgroup $D_x$. Proposition 5 gives a unique largest such subgroup $D_Z$ attained on $Z$.

For any $W\subseteq U$ in the same fibre, Theorem 2 proves

$$
(\delta_P(U)-\delta_P(W))-(\delta_G(U)-\delta_G(W))
=\dim(D_U\cap C_W)-\dim D_W\ge 0.
$$

Thus every optimum in the fibre remains optimal in the total space. Corollary 6 transfers the same degree bound to every fibre of a fixed family. Theorem 1 covers arbitrary complex semiabelian varieties, including non-split extensions, and mixed Shimura varieties in Pink's sense. The last step tests atypicality in the original ambient dimension, allowing the whole input variety as a component.

## Sources and contribution

- [Gu and Huang, §5.1](https://arxiv.org/pdf/2410.17755v3#page=31) supply the universal one-motive model. The paper does not use their classification of special fibres or Lemma 7.11. Its final example explains why a finite isogeny kernel matters.
- [Dill and Ottolini, §4](https://arxiv.org/pdf/2612.22379v1#page=6) already compare defects via Ribet optimality. [Eskandari and Murty, Theorem 3.3.1](https://peskandari.faculty.uwinnipeg.ca/On_the_fundamental_group_of_an_extension.pdf#page=10) give the general tensor-category criterion used in Lemma 4. Earlier expositions on MathDB discuss the implication from mixed Shimura to semiabelian finiteness.
- The argument here uses countability of marked quotient extensions to obtain a subgroup for an entire subvariety. This yields the exact dimension identity above without spreading torsion translates or assuming that all special fibre components are torsion cosets. The mixed degree theorem is due to OpenAI. OpenAI Codex assisted in developing, checking and writing the argument.

Build the paper with `cd paper && tectonic transfer.tex` using Tectonic 0.17.0.
