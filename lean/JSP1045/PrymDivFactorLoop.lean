/-
SPDX-License-Identifier: Apache-2.0
The closing-path construction is adapted from OpenAI/math, OpenAI and contributors.
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/MarkedSystems/FiberRepresentation.lean
Changes for JSP1045. Extend a scalar Galois representation at an arbitrary
point to a transport independent of markings. Compactness gives integrality.
-/
import JSP1045.PrymDivFactor
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ClosingPaths

noncomputable section
namespace JSP1045.Prym.Factor
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems Site.FPath
local notation "Loops" => Path.Homotopic.Quotient
local notation "K" => ℚ_[2]
local notation "R" => ℤ_[2]

private lemma norm_le {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    (ρ : G →* K) (hc : Continuous ρ) (r : G) : ‖ρ r‖ ≤ 1 := by
  obtain ⟨g,_,hg⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.norm.continuousOn
  have pos : 0 < ‖ρ g‖ := lt_of_lt_of_le (by simp : 0 < ‖ρ 1‖) (hg (Set.mem_univ 1))
  have h : ‖ρ (r*g)‖ ≤ ‖ρ g‖ := hg (Set.mem_univ _)
  rw [map_mul,norm_mul] at h
  exact le_of_mul_le_mul_right (h.trans_eq (one_mul _).symm) pos

private def unitLift {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    (ρ : G →* K) (hc : Continuous ρ) : G →* Rˣ where
  toFun r := ⟨⟨ρ r,norm_le ρ hc r⟩,⟨ρ r⁻¹,norm_le ρ hc _⟩,
    Subtype.ext (show ρ r * ρ r⁻¹ = 1 by rw [← map_mul,mul_inv_cancel,map_one]),
    Subtype.ext (show ρ r⁻¹ * ρ r = 1 by rw [← map_mul,inv_mul_cancel,map_one])⟩
  map_one' := Units.ext (Subtype.ext (map_one ρ))
  map_mul' a b := Units.ext (Subtype.ext (map_mul ρ a b))

private lemma close_trans {S : Site} {w x y z : S.pt}
    (r : S.FPath w x) (s : S.FPath w y) (t : S.FPath w z)
    (a : S.FPath x y) (b : S.FPath y z) :
    (r.trans (a.trans b)).trans t.symm =
      (s.trans b).trans t.symm * (r.trans a).trans s.symm := by
  simp only [mul_def,trans_assoc]
  rw [← trans_assoc s.symm,symm_trans,refl_trans]

attribute [local instance] etaleAnFacts

theorem of_loop {H : Hall} (x : H.Pt) (ρ : H.Route x x →* K) (hc : Continuous ρ)
    (hs : ∀ q : Loops x x, ρ (H.sail q) = 1) :
    ∃ D : Factor H, ∀ r : H.Route x x, algebraMap R K (D.tr r).val = ρ r := by
  let p (y : H.Pt) : Loops x y := .mk (PathConnectedSpace.somePath _ _)
  let u := unitLift ρ hc
  have hu : Continuous u :=
    Units.continuous_iff.mpr ⟨continuous_induced_rng.mpr hc,
      continuous_induced_rng.mpr (hc.comp continuous_inv)⟩
  have us (q : Loops x x) : u (H.sail q) = 1 := Units.ext (Subtype.ext (hs q))
  have inv {y z : H.Pt} (q : Loops y z) : (H.sail q).symm = H.sail q.symm :=
    (Arch.path_symm H.seat q).symm
  let D : Factor H := {
    tr := fun {y z} r => u (((H.sail (p y)).trans r).trans (H.sail (p z)).symm)
    cont := fun _ _ => hu.comp (continuous_trans.comp
      ((continuous_trans.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const))
    trans := fun {a b c} r q => by rw [close_trans _ (H.sail (p b)),map_mul]
    sail := fun {a b} q => by rw [inv,← H.sail_trans,← H.sail_trans,us]
  }
  refine ⟨D,fun r => ?_⟩
  change ρ (((H.sail (p x)).trans r).trans (H.sail (p x)).symm) = ρ r
  change ρ ((H.sail (p x))⁻¹ * (r * H.sail (p x))) = ρ r
  have e : ρ ((H.sail (p x))⁻¹) = 1 := by
    have h := congrArg ρ (inv_mul_cancel (H.sail (p x)))
    rw [map_mul,hs,mul_one,map_one] at h
    exact h
  rw [map_mul,map_mul,e,hs,mul_one,one_mul]

end JSP1045.Prym.Factor
#print axioms JSP1045.Prym.Factor.of_loop
