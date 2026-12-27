/-
SPDX-License-Identifier: Apache-2.0
The final choice of open and pullback of the unit adapt OpenAI/math
(OpenAI and contributors), Jacobi/PeriodGeneration/Conclusion.lean.
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Jacobi/PeriodGeneration/Conclusion.lean
Changes for JSP1045. Use an arbitrary anchored panel with fixed coordinates,
retaining the morphism back to the original base.
-/
module
public import JSP1045.PrymAnchor
public import JSP1045.BoxAt
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.HorizontalFlags

@[expose] public section
noncomputable section
namespace JSP1045.Prym
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FlagInterpolation
open OAI.AlgebraicGeometry.ZilberPink FlagGeneration.CurveDetection
open Period Jacobi PeriodGeneration Coefficients Transport

variable {S : Hall} {k : FI}

/-- A framed variation before shrinking the base for the detectors. -/
structure Framed (V : Panel 2 S k) : Prop where
  sound : V.Sound
  moderate : Moderate V.P
  four : LevelFour V.toArithmeticSystem
  weight : ∃ w : k → ℤ, ∀ s p, (V.fiber s).W p = std (-w) (-p)
  grade : ∃ d : k → ℤ, ∀ s, (V.fiber s).F = push (V.P s).val (std d)
  unit : ∃ u : (Panel.tate _ _ 0).Map V, u.Mono

variable {V : Panel 2 S k}

theorem floor (h : V.Sound) : ∃ p, ∀ s, (V.fiber s).F p = ⊤ := by
  obtain ⟨p,hp⟩ := (V.fiber S.zero).opposed.topF
  refine ⟨p,fun s => Submodule.eq_top_of_finrank_eq ?_⟩
  rw [h.rank_F p s S.zero,hp,finrank_top]

variable [Tangent.Current]

def Boxed (V : Panel 2 S k) (Q : {i : FI} → AffineSystem i → Prop) : Prop :=
  ∃ d : S.A, d ≠ 0 ∧ ∃ (H : Hall) (g : Pass H S), g.toHom.Inlet d ∧ AG.OpenImm g.pt ∧
    ∀ (i : FI) (r : i → H.A), Algebra.adjoin H.E (Set.range r) = ⊤ →
      ∃ b : Box i (V.pull g), b.coord = r ∧ b.X.Good ∧ Q b.X ∧
        (∀ t : (Panel.tate _ _ 1).Map (V.tensor V.dual), t.Mono → Q b.X.plusTate)

/-- Keep the coordinate choice free, so extra parameters of the
original semiabelian system can be included alongside generators. -/
theorem Framed.boxed (fr : Framed V) {Q : {i : FI} → AffineSystem i → Prop}
    (gen : GenerationCriterion Q) (a : Anchor V) : Boxed V Q := by
  obtain ⟨d,nz,start⟩ := qualify gen a
  let Y : AffineChart S.E := { A := S.A, geometric := S.geometric, a := S.a }
  obtain ⟨w⟩ := AffineChart.away (X := Y) (t := d) nz
  obtain ⟨g,hg⟩ := w.loc.exists_pass
  have inlet : g.toHom.Inlet d := hg.symm ▸ w.inlet
  have op : AG.OpenImm g.pt := hg.symm ▸ w.openImm
  refine ⟨d,nz,_,g,inlet,op,?_⟩
  intro i r hr
  obtain ⟨wt,W⟩ := fr.weight
  obtain ⟨gr,F⟩ := fr.grade
  obtain ⟨b,eq,good⟩ := wrapAt (V.pull g) (fr.sound.pull g) (Coefficients.Moderate.pull fr.moderate g)
    (fun _ _ _ => fr.four _ _ _) wt gr (fun _ => W _) (fun _ => F _) r hr
  obtain ⟨u,mono⟩ : ∃ u : (Panel.tate _ _ 0).Map (V.pull g), u.Mono := by
    rw [Panel.tate,← Panel.pull_powers g]
    obtain ⟨u,m⟩ := fr.unit
    exact ⟨u.pull g,m⟩
  obtain ⟨q,qt⟩ := start i b.X g inlet.unit rfl HEq.rfl good u mono
  refine ⟨b,eq,good,q,?_⟩
  intro t ht
  obtain ⟨τ,mono⟩ : ∃ τ : (Panel.tate _ _ 1).Map ((V.pull g).tensor (V.pull g).dual), τ.Mono := by
    rw [Panel.tate,← Panel.pull_powers g,← Panel.pull_dual,← Panel.pull_tensor]
    exact ⟨t.pull g,ht⟩
  exact qt τ mono

end JSP1045.Prym
#print axioms JSP1045.Prym.Framed.boxed
