/-
SPDX-License-Identifier: Apache-2.0
The jet construction below adapts the argument of SNC.bertini_pointed
in OpenAI/math, OpenAI and contributors, commit
25d68c071b4859f800ddbe07a3d51f37830104d2,
lean/OAI/NumberTheory/Transcendence/Geo/Proj/Pointed.lean.
We retain both the prescribed line bundle and the defining section,
and impose a simultaneous nonvanishing condition.
-/
import JSP1045.PrymDivCurve
import OAI.NumberTheory.Transcendence.Geo.Proj.Pointed
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers
import OAI.NumberTheory.Transcendence.Geo.Proj.VeryAmple

/-! A transverse section of a chosen power of a very ample line
bundle, through prescribed rational points and avoiding a finite set. -/
noncomputable section
set_option maxHeartbeats 36000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Set IsLocalRing
open OAI.NumberTheory.Transcendence Scheme.Hom Scheme.IdealSheafData

variable {k : Type} [Field k] {X : SchFT k} {L : X.X.Line}
    {s : X.X.Raw} {I : X.X.IdealSheafData}

structure SimpleSection (X : SchFT k) (L : X.X.Line) (s : X.X.Raw)
    (I : X.X.IdealSheafData) : Prop where
  reg : L.Reg s
  stalk (x : X.X) : I.stalk x = Ideal.span {s x}
  transv : X.π.SNC (fun _ : Unit => I)

lemma SimpleSection.unit (g : SimpleSection X L s I) (x : X.X) :
    IsUnit (s x) ↔ x ∉ I.support := by
  rw [mem_support_iff_stalk_ne_top,not_ne_iff,g.stalk,Ideal.span_singleton_eq_top]

lemma SimpleSection.etale (g : SimpleSection X L s I) (h : ∀ x, X.π.rdim x = 1) :
    Etale (I.subschemeι ≫ X.π) :=
  label_etale (X := X) g.transv h ()

lemma SimpleSection.finite [IsProper X.π] (g : SimpleSection X L s I)
    (h : ∀ x, X.π.rdim x = 1) : IsFinite (I.subschemeι ≫ X.π) :=
  label_finite (X := X) g.transv h ()

lemma SimpleSection.affine [IsProper X.π] (g : SimpleSection X L s I)
    (a : L.IsVeryAmple X.π) : IsAffineOpen I.support.compl := by
  have eq : I.support.compl = X.X.unitOpen s :=
    SetLike.ext fun x => (g.unit x).symm.trans g.reg.mem_unitOpen.symm
  rw [eq]
  have := QuasiCompact.compactSpace_of_compactSpace X.π
  exact a.isAmple.isAffineOpen X.π g.reg

theorem simple_through [Infinite k] [Smooth X.π]
    (hd : ∀ x, X.π.rdim x = 1) (amp : L.IsVeryAmple X.π)
    {B : Set X.ratPt} (hb : B.Finite) {A : Set X.X} (ha : A.Finite)
    (dis : ∀ p ∈ B, p.val.support ∉ A) {n : ℕ} (hn : 2 * B.ncard < n) :
    ∃ (s : X.X.Raw) (I : X.X.IdealSheafData), SimpleSection X (L^n) s I ∧
      (∀ p ∈ B, p.val.support ∈ I.support) ∧ ∀ x ∈ A, IsUnit (s x) := by
  let := hb.fintype
  let D := fun i : Fin 0 => i.elim0 (α := X.X.IdealSheafData)
  have base : X.π.SNC D := snc_empty.mpr inferInstance
  have thin (x : X.X) : Nat.card (active x D) < X.π.rdim x := by
    rw [hd,Nat.card_of_isEmpty]; exact zero_lt_one
  let p : B → X.X.pt k := fun i => i.val.val
  have hp (i : B) : X.π.pt (p i) = Sp.pt (.id k) := i.val.property
  have hi : Function.Injective p := Subtype.val_injective.comp Subtype.val_injective
  choose u hu su using fun i => (base.sncAt _).exists_sliceAt (p i)
    (by rw [hp i,Sp.toRingHom_pt]) (thin _)
  have hsum : (∑ _ : B, 2 : ℕ) < n := by
    simpa [Set.ncard_def,Nat.card_eq_fintype_card,mul_comm] using hn
  obtain ⟨I,s,hI,hs,st,hj,avoid⟩ := base.bertini_jets amp hp hi su
    (fun _ => le_refl 2) hsum ha (fun i => dis _ i.property)
  have g : SimpleSection X (L^n) s I :=
    ⟨hs,st,hI.restrict (e := fun _ : Unit => none) (Function.injective_of_subsingleton _)⟩
  refine ⟨s,I,g,?_,fun x hx => (g.unit x).mpr (avoid x hx)⟩
  intro x hx
  let i : B := ⟨x,hx⟩
  have a : u i ∈ maximalIdeal _ := fun h => (h.map (p i).evalOs).ne_zero (hu i)
  have b := sub_mem a (Ideal.pow_le_self (by decide : 2 ≠ 0) (hj i))
  rw [sub_sub_cancel] at b
  exact by_contra fun h => b ((g.unit _).mpr h)

end JSP1045.Prym
#print axioms JSP1045.Prym.simple_through
