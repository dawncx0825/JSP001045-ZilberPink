/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/
OAI/NumberTheory/Transcendence/PeriodSystems/FilteredComparison/BaseChange.lean
Changes for JSP1045. Specialize to cells on smooth affine parameter spaces.
-/
import JSP1045.MarkLogLocal
import JSP1045.MarkLogCut
import JSP1045.RelativeGrowth

/-! Every two points of the marking are joined by a path. The
constancy of log cohomology ranks on the marking and the existence of
an injective complex point suffice to test local flatness. -/
noncomputable section
namespace JSP1045.BettiFrame.LogModel
open OAI.NumberTheory.Transcendence
open AlgebraicGeometry CategoryTheory Geo PeriodBounds.MarkedSystems

section
variable {A : Type} [CommRing A] (X : Cell (SNC A))
variable [Mixed]

attribute [local irreducible] Cell.coh Cell.cohNat Cx.Hom.H
  DiffSpace.derived DiffSpace.derivedF DiffSpace.incF

lemma via_log {K : Type} [Field K] (s : K →+* ℂ) (Y : Cell (SNC K)) (i : ℤ) :
    Module.finrank K (LH Y i) = Module.finrank K (Y.snCell.HD i) :=
  (LinearEquiv.ofBijective (Y.fromLog i) (Y.bijective_fromLog s i)).finrank_eq

lemma via_period (Z : Cell (SchFT ℂ)) (i : ℤ) :
    Module.finrank ℂ (Z.HD i) = Module.finrank ℂ (Z.HB (Sp.pt (RingHom.id ℂ)) ℂ i) :=
  (LinearEquiv.ofBijective (Z.period (.id ℂ) i)
       ((IsBC.iff_bijective_id _).mp (Z.isBC_period (.id ℂ) i))).finrank_eq

lemma betti_dim (x : A →+* ℂ) (i : ℤ) :
    Module.finrank ℂ (LH (outer X x) i) =
      Module.finrank ℂ ((inside X).HB (Sp.pt x) ℂ i) := by
  let e := hol_pt_comp (RingHom.id_comp x)
  have eq : (outer X x).snCell = inside (outer X x) := rfl
  rw [via_log (RingHom.id ℂ),eq,via_period]
  exact
    ((cart X x).pullBEquiv ℂ i e).symm.finrank_eq
end

variable [Mixed] [LogFam.EvalFacts] {H : Hall} (X : Cell (SNC H.A))

attribute [local instance] Cx.ScalarF.comp'
attribute [local irreducible] Cell.coh Cell.cohNat Cx.Hom.H
  DiffSpace.derived DiffSpace.derivedF DiffSpace.incF


lemma log_flat (i : ℤ) : Module.Flat H.A (LH X i) := by
  have := IsRegularRing.of_smooth H.E H.A
  obtain ⟨m, hm⟩ := (finite X).above
  induction i using (measure fun i => (m+1-i).toNat).wf.induction with
  | h i ih =>
    by_cases hi : m < i
    · have : Subsingleton (LH X i) := hm i hi
      infer_instance
    have : Module.Finite H.A (LH X i) := (finite X).finite i
    have bc (t : H.A →+* ℂ) : IsBC t ((base X t).H i) :=
      (rbc X t).isBC i (.inr (fun j hj =>
        ih j (show (m+1-j).toNat < (m+1-i).toNat by omega)))

    refine hall_flat (H := H) (V := fun s => LH (outer X (H.eval s)) i)
      (f := fun s => (base X (H.eval s)).H i) (fun s => bc _) ?_
    intro s t
    rw [betti_dim, betti_dim]
    have h := PanelGrowth.stiff (A := inside X) (H := H) ⟨X,⟨Iso.refl _⟩⟩
    let q := PathConnectedSpace.somePath s t
    exact (h.tr ℂ i ((Path.Homotopic.Quotient.mk q).map (H.seat.comp H.loc))).finrank_eq


end JSP1045.BettiFrame.LogModel
#print axioms JSP1045.BettiFrame.LogModel.log_flat
