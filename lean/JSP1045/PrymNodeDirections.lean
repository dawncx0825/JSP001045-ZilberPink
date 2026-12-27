import JSP1045.PrymDivHall
import OAI.NumberTheory.Transcendence.Geo.Proj.General

/-! In the linear system with fixed boundary, choose two directions
whose projective ratios separate a prescribed finite set. -/
noncomputable section
namespace JSP1045.Prym.NodeOrbit
open AlgebraicGeometry CategoryTheory Set Filter Scheme SFT
open OAI.NumberTheory.Transcendence

variable {k ι : Type} [Field k] {X : SchFT k} (D : Embedding X ι)
    {B T : Set X.ratPt} {n : ℕ}

structure Directions (D : Embedding X ι) (n : ℕ) (B T : Set X.ratPt) where
  c : MvPolynomial ι k
  d : MvPolynomial ι k
  hc : c.IsHomogeneous n
  hd : d.IsHomogeneous n
  van_c (p) : p ∈ B → p.val.eval (D.eval c) = 0
  van_d (p) : p ∈ B → p.val.eval (D.eval d) = 0
  den (p) : p ∈ T → p.val.eval (D.eval d) ≠ 0
  sep (p) : p ∈ T → ∀ q ∈ T, p ≠ q →
    p.val.eval (D.eval c) * q.val.eval (D.eval d) -
      p.val.eval (D.eval d) * q.val.eval (D.eval c) ≠ 0

lemma unit_eval (p : X.ratPt) (s : X.X.Raw) :
    IsUnit (s p.val.support) ↔ p.val.eval s ≠ 0 :=
  (isUnit_map_iff p.val.evalOs _).symm.trans isUnit_iff_ne_zero

variable [Infinite k] [Finite ι] [Smooth X.π]

private lemma through (dim : ∀ x, X.π.rdim x = 1)
    (hb : B.Finite) (ht : T.Finite) (dis : ∀ p ∈ B, p ∉ T)
    (hn : 2 * B.ncard < n) :
    ∃ P : MvPolynomial ι k, P.IsHomogeneous n ∧
      (∀ p ∈ B, p.val.eval (D.eval P) = 0) ∧
      ∀ p ∈ T, p.val.eval (D.eval P) ≠ 0 := by
  have := D.closed
  obtain ⟨P,I,hP,g,s,u⟩ := simple_poly (X := X) D.gen dim hb
    (ht.image (fun p => p.val.support)) (by
      rintro p hp ⟨q,hq,e⟩
      exact dis p hp ((X.support_injective e) ▸ hq)) hn
  refine ⟨P,hP,fun p hp => ?_,fun p hp => (unit_eval p _).mp (u _ ⟨p,hp,rfl⟩)⟩
  exact by_contra fun a => (g.unit _).mp ((unit_eval p _).mpr a) (s p hp)

set_option maxHeartbeats 260000 in
theorem directions (dim : ∀ x, X.π.rdim x = 1)
    (hb : B.Finite) (ht : T.Finite) (dis : ∀ p ∈ B, p ∉ T)
    (hn : 2 * (B.ncard + 1) < n) : Nonempty (Directions D n B T) := by
  let := ht.fintype
  obtain ⟨d,hd,vd,den⟩ := through D dim hb ht dis (n := n) (by omega)
  choose R hR vR eR using fun i : T => through D dim (hb.insert i.val) (ht.sdiff (t := {i.val}))
    (by
      rintro p (rfl|hp) ⟨h,e⟩
      · exact e rfl
      · exact dis p hp h)
    (n := n) (by have := Set.ncard_insert_le i.val B; omega)
  let c (a : T → k) := ∑ i, R i * MvPolynomial.C (a i)
  have ec (p : X.ratPt) (a : T → k) : p.val.eval (D.eval (c a)) =
      ∑ i, p.val.eval (D.eval (R i)) * a i := by
    simp only [c,Embedding.eval,map_sum,map_mul,Hom.polyRaw_C,Hom.eval_spCoord,
      p.property,Sp.toRingHom_pt,RingHom.id_apply]
  have generic : ∀ᶠ a in generalCoefficients T k, ∀ p q : T, p.val ≠ q.val →
      p.val.val.eval (D.eval (c a)) * q.val.val.eval (D.eval d) -
      p.val.val.eval (D.eval d) * q.val.val.eval (D.eval (c a)) ≠ 0 := by
    apply eventually_all.mpr
    intro p
    apply eventually_all.mpr
    intro q
    by_cases eq : p.val = q.val
    · exact Eventually.of_forall fun _ h => (h eq).elim
    let s (i : T) := p.val.val.eval (D.eval (R i)) * q.val.val.eval (D.eval d) -
      p.val.val.eval (D.eval d) * q.val.val.eval (D.eval (R i))
    have nz : s p ≠ 0 := by
      unfold s
      rw [vR p _ (mem_insert _ _),zero_mul,zero_sub]
      exact neg_ne_zero.mpr (mul_ne_zero (den p.val p.property)
        (eR p q.val ⟨q.property,Ne.symm eq⟩))
    filter_upwards [eventually_sum_ne_zero k (0 : k) (s := s) ⟨p,nz⟩] with a ha _
    simp only [zero_add,smul_eq_mul] at ha
    rw [ec,ec,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply ne_of_eq_of_ne _ ha
    exact Finset.sum_congr rfl fun i _ => by dsimp [s]; ring
  obtain ⟨a,h⟩ := generic.exists
  refine ⟨⟨c a,d,MvPolynomial.IsHomogeneous.sum _ _ _
    (fun i _ => (hR i).mul (MvPolynomial.isHomogeneous_C ..)),hd,?_,vd,den,
      fun p hp q hq => h ⟨p,hp⟩ ⟨q,hq⟩⟩⟩
  intro p hp
  rw [ec]
  exact Finset.sum_eq_zero fun i _ => by rw [vR i p (mem_insert_of_mem _ hp),zero_mul]

end JSP1045.Prym.NodeOrbit
#print axioms JSP1045.Prym.NodeOrbit.directions
