/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math (OpenAI and contributors).
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/
OAI/NumberTheory/Transcendence/PeriodRelations/Marked/Calibration.lean
Changes for JSP1045. Specialize to cells on smooth affine parameter spaces.
-/
import JSP1045.MarkPanel
import OAI.NumberTheory.Transcendence.Geo.Deligne.AlgHodge

noncomputable section
namespace JSP1045.BettiFrame.LogModel
open OAI.NumberTheory.Transcendence
open AlgebraicGeometry CategoryTheory Module Cell
variable {A B : Type} [CommRing A] [CommRing B] {K : Type} [Field K] {i : ℤ}

open Geo Opposite

attribute [local irreducible] DiffSpace.derived

attribute [local implicit_reducible] SnPair.openF SnPair.baseChangeFunctor SFT.baseChangeFunctor

local notation "opn" R:max => SnPair.openF (Sp R)
local notation "bch" σ:max => SnPair.baseChangeFunctor (Sp.map σ)

variable (W : Cell (SNC A))

abbrev inside : Cell (SchFT A) := W.map (opn A)
abbrev restrict : W.coh (Log A) ⟶ₖ (inside W).coh (N A) :=
  W.cohAlong (opn A) (LogOpen A)

variable (t : A →+* B)

abbrev outer : Cell (SNC B) := W.map (bch t)

abbrev base : W.coh (Log A) ⟶ₖ (outer W t).coh (Log B) :=
  W.cohAlong (bch t) (LogBase t)

def insideIso : inside (outer W t) ≅ (inside W).bch (Sp.map t) :=
  (W.mapCompIso (bch t) (opn B)).symm ≪≫
  W.mapCompIso (opn A) (SFT.baseChangeFunctor (Sp.map t))

abbrev fiber : Along (inside (outer W t)) (inside W) (Sp.map t) :=
  ⟨(insideIso W t).hom⟩

theorem cart : (fiber W t).IsCart :=
  inferInstanceAs (IsIso (insideIso W t).hom)

open ZArrow FreeAbelianGroup in
lemma spot (i) :
    (fiber W t).hom.Spot i i (of (𝟙 _)) :=
  ((W.mapCompIso_inv_spot (bch t) (opn B) i).comp
    (W.mapCompIso_hom_spot (opn A) (SFT.baseChangeFunctor (Sp.map t)) i)).congr
      (comp_id _)

lemma square :
    ((fiber W t).pull (Nbase t)).comp (restrict W) =
      (restrict (outer W t)).comp (base W t) := by
  ext n a i q
  simp only [Cx.Hom.comp_f, AddMonoidHom.comp_apply, base, restrict]
  rw [Along.val_pull_row_of _ (spot W t i).toRow, val_cohAlong, val_cohAlong, val_cohAlong,
      op_id]
  erw [CategoryTheory.Functor.map_id]
  exact congrArg (fun f => f.f q (a.val i q))
    (logsOpen_base DiffSpace.derived t (W.X i))

def restrictClass (z : (W.coh (Log A)).H i) : (inside W).HN i :=
  (restrict W).H i z

lemma eval_log (t : A →+* K) (z : (W.coh (Log A)).H i) :
    (inside (outer W t)).fromN i ((fiber W t).pullN i (restrictClass W z)) =
      (outer W t).fromLog i ((base W t).H i z) := by
  rw [fromLog_eq]
  exact congrArg _ (Cx.square_H_apply (square W t) z)


abbrev LH (X : Cell (SNC A)) (i : ℤ) : Type := (X.coh (Log A)).H i

end JSP1045.BettiFrame.LogModel
#print axioms JSP1045.BettiFrame.LogModel.eval_log
