/-
SPDX-License-Identifier: Apache-2.0
The jet construction below adapts the argument of SNC.bertini_pointed
in OpenAI/math, OpenAI and contributors, commit
25d68c071b4859f800ddbe07a3d51f37830104d2,
lean/OAI/NumberTheory/Transcendence/Geo/Proj/Pointed.lean.
We retain both the prescribed line bundle and the defining section,
and impose a simultaneous nonvanishing condition.
-/
import JSP1045.PrymDivMarks
import JSP1045.PrymLinear

/-! Construct both sections as homogeneous polynomials in *one fixed*
system of generators. This permits simultaneous descent of the finitely
many scalar coefficients. -/
noncomputable section
set_option maxHeartbeats 58000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Set IsLocalRing
open OAI.NumberTheory.Transcendence Scheme.Hom Scheme.IdealSheafData
open CategoryTheory.Limits PSpace

variable {k ι : Type} [Field k] [Infinite k] {X : SchFT k} [Smooth X.π]
    {L : X.X.Line} {a : ι → X.X.Raw} [Finite ι]
    (ha : L.Generates a) [Mono (prod.lift X.π ha.hom)]

include ha in
theorem simple_poly (hd : ∀ x, X.π.rdim x = 1)
    {B : Set X.ratPt} (hb : B.Finite) {A : Set X.X} (avoidF : A.Finite)
    (dis : ∀ p ∈ B, p.val.support ∉ A) {n : ℕ} (hn : 2 * B.ncard < n) :
    ∃ (P : MvPolynomial ι k) (I : X.X.IdealSheafData), P.IsHomogeneous n ∧
      SimpleSection X (L^n) (X.π.polyRaw a P) I ∧ (∀ p ∈ B, p.val.support ∈ I.support) ∧
      ∀ x ∈ A, IsUnit (X.π.polyRaw a P x) := by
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
  obtain ⟨I,P,hI,hP,st,hj,avoid⟩ := base.bertini_poly ha.hasCoords hp hi su
    (fun _ => le_refl 2) hsum avoidF (fun i => dis _ i.property)
  have g : SimpleSection X (L^n) (X.π.polyRaw a P) I :=
    ⟨X.π.reg_polyRaw hP ha.reg,st,hI.restrict (e := fun _ : Unit => none) (Function.injective_of_subsingleton _)⟩
  refine ⟨P,I,hP,g,?_,fun x hx => (g.unit x).mpr (avoid x hx)⟩
  intro x hx
  let i : B := ⟨x,hx⟩
  have a : u i ∈ maximalIdeal _ := fun h => (h.map (p i).evalOs).ne_zero (hu i)
  have b := sub_mem a (Ideal.pow_le_self (by decide : 2 ≠ 0) (hj i))
  rw [sub_sub_cancel] at b
  exact by_contra fun h => b ((g.unit _).mpr h)

include ha in
theorem two_poly [IsProper X.π] (hd : ∀ x, X.π.rdim x = 1) (amp : L.IsVeryAmple X.π)
    {B : Set X.ratPt} (hb : B.Finite) {n : ℕ} (hn : 2 * B.ncard < n) :
    ∃ (P Q : MvPolynomial ι k), P.IsHomogeneous n ∧ Q.IsHomogeneous (n*2) ∧
      Transverse X.π (L^n) (X.π.polyRaw a P) (X.π.polyRaw a Q) ∧
      ∀ p ∈ B, ¬ IsUnit (X.π.polyRaw a P p.val.support) := by
  obtain ⟨P,I,hP,g,h,_⟩ := simple_poly (X := X) ha hd hb Set.finite_empty
    (fun _ _ => Set.notMem_empty _) hn
  have hI := support_finite (X := X) g.transv hd ()
  obtain ⟨Q,J,hQ,u,_,ht⟩ := simple_poly (X := X) ha hd Set.finite_empty hI
    (fun _ hp => hp.elim) (n := n*2) (by simp;omega)
  have hL := amp.pow (n := n) (by omega)
  rw [pow_mul] at u
  let b : BranchData X := ⟨L^n,hL,_,_,I,J,g,u,ht⟩
  exact ⟨P,Q,hP,hQ,b.transverse hd,fun p hp hu => (g.unit _).mp hu (h p hp)⟩

end JSP1045.Prym
#print axioms JSP1045.Prym.two_poly
