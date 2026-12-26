# Lean status and target

Reserved for the formalization. This revision contains a mathematical paper. It supplies no Lean theorem, build, axiom report or replay for the combined target.

## Scope of the intended statement

The reference is [MathDB 316098](https://mathdb.com/p/316098/zilber-pink-conjecture) as read on 26 December 2026 UTC and [JSP-001045](https://github.com/TheJustinSunPrize/awards/blob/f6ef7124a8569d2549c2614c6cf64e8da9b32d5e/problems/catalog-1001-1022.md#JSP-001045). No fixed target was located in the inspected [mathdb-lean/problems tree](https://github.com/mathdb-lean/problems/tree/a112aa3920fb2ca51721c59b0fb85732c340fe72). The following specification needs platform review.

Take the conjunction of the following two universal statements with the same conclusion.

1. For every complex semiabelian variety X, take the special sets to be precisely translates of connected algebraic subgroups by torsion points. Allow every toric rank, abelian dimension and extension class.
2. For every complex mixed Shimura variety X in Pink's sense, take the irreducible components of subdatum images under Hecke correspondences. Include pure data and all admissible levels.

For each irreducible Zariski closed V in X, form the set of irreducible closed W contained in V for which there exists a special T with W an irreducible component of the intersection of V and T and
`dim W + dim X > dim V + dim T`.
The subset of W having no strictly larger member of this set must be finite. The ordering is inclusion, the witness T can change on enlargement, and W can equal V. The dimension of X is fixed throughout.

## Dependency audit

| Step | Evidence | Outstanding work |
| --- | --- | --- |
| Mixed optimum finiteness | [OpenAI, Effective.computable_degree_bound](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/AlgebraicGeometry/ZilberPink/EffectiveTheorems.lean#L939-L959) supplies a finite set with an exact membership equivalence. Take the degree of the image as the bound. | Supply the geometric objects and prove the hypotheses for the chosen standard target. |
| Models and levels | [Space and System](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/AlgebraicGeometry/ZilberPink/EffectiveTheorems.lean#L319-L362) describe quotient maps, local charts, algebraic models and functoriality. | Construct or justify the global compatible system. [Mixed and ProjectiveImmersion](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/AlgebraicGeometry/ZilberPink/EffectiveTheorems.lean#L399-L421) require an open-and-closed immersion, both directions for specials, and the projective map with a finite ordinal index. Reindex the embedding and restrict it to the component. |
| Semiabelian comparison | [Paper, Theorem 2, Lemmas 3–4 and Proposition 5](../paper/transfer.pdf) | Construct the universal one-motive family and its algebraic fibre identification. Relate its Hodge realization, translation kernel and special dimension. Formalize the quotient-extension criterion, countability and subgroup calculation. No complete Lean implementation of this bridge was identified. |
| Fixed-ambient conclusion | [Paper, proof of Theorem 1](../paper/transfer.pdf#page=5) | Transport dimensions and component maximality. [Optimal.lt](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/AlgebraicGeometry/ZilberPink/EffectiveTheorems.lean#L115-L126) compares integer differences, even though the separate defect function uses natural subtraction. |

[Andrew Sutherland's check](https://math.mit.edu/~drew/zilber-pink/) covers OpenAI's challenge at `d8a83e95f2784780115951f4e26343f0de305676`, Lean 4.34.1. The reported target axiom set is `propext`, `Classical.choice`, `Quot.sound`. The supplementary single-process Lean replay of the whole closure was interrupted. The paper cites [revision 25d68c07](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2). The statement file is unchanged between these revisions, but the full dependency trees differ.

The [Alpöge–anonymous collaborator–Claude proof entry](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/15-zilber-pink/src/Statements/ZilberPinkConjectureProvedC.lean#L5-L6) is an alternative at Lean 4.34.1. A finite cofinal collection of atypical subvarieties contains all maximal ones. The Lie-subalgebra special sets, closed sets and topology in the [source statement](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/15-zilber-pink/src/Statements/ZilberPinkConjecture.lean) still require comparison with standard geometry. Neither a height theorem nor the abstract cofinality argument supplies the semiabelian bridge.

Both upstream repositories carry Apache-2.0 licenses. No upstream Lean sources are included here. A verification claim would require pinned dependencies, actual builds, separate imports of both branches and their conjunction, axiom inspection and kernel replay.
