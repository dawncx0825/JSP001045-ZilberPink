module
public import JSP1045.RelativeGlue
import all OAI.NumberTheory.Transcendence.Geo.SA.Triangulate

/-
SPDX-License-Identifier: Apache-2.0
Parameter version of the polynomial shear in OpenAI/math (OpenAI
and contributors), Geo/SA/Sweep.lean and Geo/SA/Triangulate.lean, at
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence
-/

@[expose] public noncomputable section
namespace JSP1045.PanelGrowth.RelativeTri

open Set Topology
open scoped unitInterval
open OAI.NumberTheory.Transcendence.Geo Cut

variable {T X : Type} [SACoord T] [SACoord X] [TopologicalSpace X]
    [SAObject univ X] [CompactSpace X] {B : Type}

theorem positive [TopologicalSpace T] (t : RelativeTri T X)
    (s : Finset B) (f : B → T × X × I → ℝ)
    (cf : ∀ b, Continuous (f b)) (hf : ∀ b, SA univ (f b))
    (h : Swept univ (fun z : (T × X) × I => ∏ b ∈ s, f b (z.1.1,z.1.2,z.2))) :
    ∃ (ι : Type) (_ : Finite ι) (e : T × X × I → ι → I), SA univ e ∧
      ∀ t, Model univ (fun x => e (t,x)) ∧ ∀ b ∈ s,
        Detect (fun x => e (t,x)) (fun x => 0 < f b (t,x)) := by
  obtain ⟨J,_,_,g,hg,h⟩ := h
  have mono (b : s) (u x j) (y z : I)
      (hy : y ∈ Ioo ((g (u,x)).lo j) ((g (u,x)).hi j))
      (hz : z ∈ Ioo ((g (u,x)).lo j) ((g (u,x)).hi j)) (h₁ : 0 < f b (u,x,y)) :
      0 < f b (u,x,z) := by
    by_contra! h₂
    obtain ⟨w,hw,he⟩ := isPreconnected_Ioo.intermediate_value (f := fun v => f b (u,x,v))
      hz hy ((cf _).comp (by fun_prop)).continuousOn (show 0 ∈ Icc _ _ from ⟨h₂,h₁.le⟩)
    exact Finset.prod_ne_zero_iff.mp (h (u,x) j w hw) b b.property he
  obtain ⟨ι,_,e,se,m⟩ := t.layer (g := g) hg.sa_lo hg.sa_hi
    (fun u j => (hg.c_lo j).comp (by fun_prop)) (fun u j => (hg.c_hi j).comp (by fun_prop))
    (fun (b : s) z => 0 < f b z) (by sadef)
    (fun b u x j y hy z hz => ⟨mono b u x j y z hy hz, mono b u x j z y hz hy⟩)
  exact ⟨ι,inferInstance,e,se,fun u => ⟨(m u).1,fun b hb => (m u).2 ⟨b,hb⟩⟩⟩

section
open Polynomial Shear
variable {n : ℕ} {R : Type} [CommRing R]

local notation "D" => Fin (n + 1)
local notation "Cyl" => (Fin n → I) × I

private lemma weighted (p : MvPolynomial D ℝ) {b} (hb : p.totalDegree < b)
    (z : D → ℝ[X]) (hz : ∀ i, (z i).degree = ↑(b ^ i.val)) :
    (p.eval₂ C z).degree = p.support.sup (fun v => (weight b v : WithBot ℕ)) := by
  have bound (v) (hv : v ∈ p.support) (i) : v i < b :=
    (MvPolynomial.monomial_le_degreeOf i hv).trans_lt
      ((MvPolynomial.degreeOf_le_totalDegree p i).trans_lt hb)
  let t := fun v : D →₀ ℕ => C (p.coeff v) * v.prod fun i j => z i ^ j
  have deg v (hv : v ∈ p.support) : (t v).degree = ↑(weight b v) := by
    unfold t weight
    have hc := MvPolynomial.mem_support_iff.mp hv
    rw [degree_mul, degree_C hc, zero_add, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      degree_prod, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [degree_pow, hz]
    exact (WithBot.coe_nsmul _ _).symm
  rw [MvPolynomial.eval₂_eq]
  change (p.support.sum t).degree = _
  rw [degree_sum_eq_of_disjoint]
  · exact Finset.sup_congr rfl deg
  · intro v hv w hw h e
    change (t v).degree = (t w).degree at e
    rw [deg v hv.1, deg w hw.1] at e
    exact h (DFunLike.coe_injective (digit (bound v hv.1) (bound w hw.1) (WithBot.coe_eq_coe.mp e)))

private lemma sweep [TopologicalSpace T] [DiscreteTopology T] (e : T → R →+* ℝ)
    (se : ∀ r, SA univ (fun u => e u r)) (p : MvPolynomial D R)
    (hp : ∀ u, p.map (e u) ≠ 0)
    (hs : ∀ u v, (p.map (e u)).support = (p.map (e v)).support) :
    ∃ b : ℕ, Swept univ (fun z : (T × (Fin n → I)) × I =>
      p.eval₂ (e z.1.1) (scan b (z.1.2,z.2))) := by
  let b := p.totalDegree + 1
  let P : Polynomial (MvPolynomial D R) := p.eval₂ (C.comp MvPolynomial.C)
    (fun i => Polynomial.X ^ (b ^ i.val) + C (MvPolynomial.X i))
  let E := fun x : T × (Fin n → I) => MvPolynomial.eval₂Hom (e x.1) (offset x.2)
  let z := fun x (i : D) => Polynomial.X ^ (b ^ i.val) + C (offset x i)
  have eqn (x) : P.map (E x) = p.eval₂ (C.comp (e x.1)) (z x.2) := by
    change mapRingHom (E x) (p.eval₂ _ _) = _
    rw [MvPolynomial.eval₂_comp_left]
    congr 1
    · ext; simp [E]
    · funext; simp [E,z]
  have wd (x) : (P.map (E x)).degree =
      (p.map (e x.1)).support.sup (fun v => (weight b v : WithBot ℕ)) := by
    rw [eqn,← MvPolynomial.eval₂_map]
    apply weighted _ ((show (p.map (e x.1)).totalDegree ≤ p.totalDegree from Finset.sup_mono (MvPolynomial.support_map_subset ..)).trans_lt (Nat.lt_succ_self _))
    intro i
    exact degree_X_pow_add_C (by unfold b; positivity) _
  obtain ⟨d,hd⟩ : ∃ d : ℕ, ∀ x, (P.map (E x)).degree = ↑d := by
    cases isEmpty_or_nonempty T with
    | inl h => exact ⟨0,fun x => isEmptyElim x.1⟩
    | inr h =>
      obtain ⟨u⟩ := h
      obtain ⟨v,_,hv⟩ := Finset.exists_mem_eq_sup _ (MvPolynomial.support_nonempty.mpr (hp u))
        (fun v => (weight b v : WithBot ℕ))
      exact ⟨weight b v,fun x => by rw [wd,hs x.1 u,hv]⟩
  have eq : (fun v : (T × (Fin n → I)) × I => (P.map (E v.1)).eval v.2.val) =
      fun v => p.eval₂ (e v.1.1) (scan b (v.1.2,v.2)) := by
    funext v
    rw [eqn]
    change evalRingHom _ (p.eval₂ _ _) = _
    rw [MvPolynomial.eval₂_comp_left]
    congr 1
    · ext; simp
    · funext; simp [z,scan]
  refine ⟨b,?_⟩
  rw [← eq]
  refine Swept.of_polynomial E ?_ ?_ P d hd
  · intro r
    have ce (r) : Continuous (fun u => e u r) := continuous_of_discreteTopology
    have co := continuous_offset (n := n)
    change Continuous (fun x : T × _ => r.eval₂ (e x.1) (offset x.2))
    simp only [MvPolynomial.eval₂_eq]; fun_prop
  · intro r
    have so := sa_offset (k := univ) (n := n)
    exact SA.mv_eval₂ r (so.comp SA.self.snd) (fun _ => (se _).comp SA.self.fst)

def Every (X : Type) [TopologicalSpace X] [SACoord X] :=
  ∀ (A : Type) [SACoord A], RelativeTri A X

local notation "M" => MvPolynomial D R

set_option maxHeartbeats 750000 in
private lemma model_active (ih : Every (Fin n → I))
    (e : T → R →+* ℝ) (se : ∀ r, SA univ (fun u => e u r))
    (p : B → T × (D → ℝ) → Prop)
    (s : Finset M)
    (hp : ∀ u, (∏ q ∈ s, q).map (e u) ≠ 0)
    (hs : ∀ u v, ((∏ q ∈ s, q).map (e u)).support = ((∏ q ∈ s, q).map (e v)).support)
    (det : ∀ i u x y, (∀ q ∈ s, 0 < q.eval₂ (e u) x ↔ 0 < q.eval₂ (e u) y) →
      (p i (u,x) ↔ p i (u,y))) :
    ∃ b : ℕ, Models (fun i (z : T × Cyl) => p i (z.1,scan b z.2)) := by
  let : TopologicalSpace T := ⊥
  have : DiscreteTopology T := ⟨rfl⟩
  obtain ⟨b,hb⟩ := sweep e se _ hp hs
  change Swept univ (fun z : (T × (Fin n → I)) × I => MvPolynomial.eval₂Hom (e z.1.1) (scan b (z.1.2,z.2)) _) at hb
  simp only [map_prod] at hb
  have ce (r) : Continuous (fun u => e u r) := continuous_of_discreteTopology
  have co := continuous_scan (n := n) b
  have so := sa_scan (n := n) (k := univ) b
  obtain ⟨ι,_,f,sf,m⟩ := positive (ih T) s (fun q z => q.eval₂ (e z.1) (scan b z.2))
    (by intro q; simp only [MvPolynomial.eval₂_eq]; fun_prop)
    (fun q => SA.mv_eval₂ q (so.comp SA.self.snd) (fun _ => (se _).comp SA.self.fst)) hb
  exact ⟨b,ι,inferInstance,f,sf,fun u => ⟨(m u).1,fun i x y h =>
    det i u _ _ fun q hq => (m u).2 q hq h⟩⟩

set_option maxHeartbeats 650000 in
private lemma boxes (ih : Every (Fin n → I))
    (e : T → R →+* ℝ) (se : ∀ r, SA univ (fun u => e u r))
    (p : B → T × (D → I) → Prop) (s : Finset M)
    (hp : ∀ u, (∏ q ∈ s, q).map (e u) ≠ 0)
    (hs : ∀ u v, ((∏ q ∈ s, q).map (e u)).support = ((∏ q ∈ s, q).map (e v)).support)
    (det : ∀ i : Option B, ∀ u x y,
      (∀ q ∈ s, 0 < q.eval₂ (e u) x ↔ 0 < q.eval₂ (e u) y) →
      ((∃ z, i.elim True (fun b => p b (u,z)) ∧ box z = x) ↔
       (∃ z, i.elim True (fun b => p b (u,z)) ∧ box z = y))) :
    Models p := by
  let q (i : Option B) (z : T × (D → ℝ)) :=
    ∃ x, i.elim True (fun b => p b (z.1,x)) ∧ box x = z.2
  obtain ⟨b,ι,_,f,sf,m⟩ := model_active ih e se q s hp hs det
  obtain ⟨j,sj,hj,eq⟩ := embed (n := n) univ b
  refine ⟨ι,inferInstance,fun z => f (z.1,j z.2),sf.comp (by sadef),fun u => ?_⟩
  have de : Detect (fun x => f (u,x)) (· ∈ range j) := by
    have eqv (z) : z ∈ range j ↔ q none (u,scan b z) :=
      ⟨by rintro ⟨x,rfl⟩; exact ⟨x,trivial,(eq x).symm⟩,
        fun ⟨x,_,hx⟩ => ⟨x, injective b ((eq x).trans hx)⟩⟩
    exact fun x y a => (eqv x).trans (((m u).2 none a).trans (eqv y).symm)
  refine ⟨(m u).1.comp hj sj de,fun i x y h => ?_⟩
  have eqv (x) : q (some i) (u,scan b (j x)) ↔ p i (u,x) := by
    rw [eq]
    exact ⟨fun ⟨_,h,h'⟩ => (injective_box h') ▸ h, fun h => ⟨_,h,rfl⟩⟩
  exact (eqv x).symm.trans (((m u).2 (some i) h).trans (eqv y))

private lemma sa_nonzero (e : T → R →+* ℝ) (se : ∀ r, SA univ (fun u => e u r)) (p : M) :
    SA univ (fun u => p.map (e u) ≠ 0) := by
  have h : SA univ (fun u => ∃ i ∈ p.support, e u (p.coeff i) ≠ 0) := by sadef
  refine h.congr' fun u => ?_
  rw [← MvPolynomial.support_nonempty]
  constructor
  · rintro ⟨i,_,hi⟩
    exact ⟨i,MvPolynomial.mem_support_iff.mpr (by rw [MvPolynomial.coeff_map]; exact hi)⟩
  · rintro ⟨i,hi⟩
    exact ⟨i,MvPolynomial.support_map_subset _ _ hi,by
      rw [← MvPolynomial.coeff_map]; exact MvPolynomial.mem_support_iff.mp hi⟩

set_option maxHeartbeats 700000 in
theorem by_tests (ih : Every (Fin n → I))
    (e : T → R →+* ℝ) (se : ∀ r, SA univ (fun u => e u r))
    (p : B → T × (D → I) → Prop) (s : Finset M)
    (det : ∀ i : Option B, ∀ u x y,
      (∀ q ∈ s, 0 < q.eval₂ (e u) x ↔ 0 < q.eval₂ (e u) y) →
      ((∃ z, i.elim True (fun b => p b (u,z)) ∧ (fun j => (z j : ℝ)) = x) ↔
       (∃ z, i.elim True (fun b => p b (u,z)) ∧ (fun j => (z j : ℝ)) = y))) :
    Models p := by
  classical
  let c : T → Set s := fun u => {q | q.val.map (e u) ≠ 0}
  have sc (a) : SA univ (fun u => c u = a) := by
    refine (SA.forall_finite (p := fun u i => i ∈ c u ↔ i ∈ a) ?_).congr'
      fun _ => Set.ext_iff.symm
    exact fun i => (sa_nonzero e se _).iff SA.prop_const
  apply glue c sc
  intro a
  let U := {u // c u = a}
  let S := s.filter (fun q => ∃ h : q ∈ s, (⟨q,h⟩ : s) ∈ a)
  have aspec (u : U) (q : M) : q ∈ S ↔ q ∈ s ∧ q.map (e u.val) ≠ 0 := by
    simp only [S,Finset.mem_filter,← u.prop,c,mem_setOf_eq]
    exact ⟨fun h => ⟨h.1,h.2.choose_spec⟩,fun h => ⟨h.1,h.1,h.2⟩⟩
  let P := ∏ q ∈ S, q
  let d : U → Set P.support := fun u => {i | i.val ∈ (P.map (e u.val)).support}
  have sd (b) : SA univ (fun u => d u = b) := by
    refine (SA.forall_finite (p := fun u i => i ∈ d u ↔ i ∈ b) ?_).congr'
      fun _ => Set.ext_iff.symm
    intro i
    apply SA.iff _ SA.prop_const
    change SA univ (fun u : U => i.val ∈ (P.map (e u.val)).support)
    simp only [MvPolynomial.mem_support_iff,MvPolynomial.coeff_map]
    sadef
  apply glue d sd
  intro b
  let V := {u : U // d u = b}
  let E (v : V) := e v.1.1
  refine boxes ih E (fun r => (se r).comp SA.self.val.val) _ S ?_ ?_ ?_
  · intro v
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun q hq => ((aspec v.val q).mp hq).2
  · intro v w
    change (P.map (E v)).support = (P.map (E w)).support
    ext i
    by_cases h : i ∈ P.support
    · exact Set.ext_iff.mp (v.prop.trans w.prop.symm) ⟨i,h⟩
    · exact iff_of_false (fun e => h (MvPolynomial.support_map_subset _ _ e))
        (fun e => h (MvPolynomial.support_map_subset _ _ e))
  · intro i v x y h
    refine det i v.1.1 x y (fun q hq => ?_)
    by_cases hz : q.map (E v) = 0
    · have he (x) : q.eval₂ (e v.1.1) x = 0 := by
        change q.eval₂ (E v) x = 0
        rw [← MvPolynomial.eval_map,hz,map_zero]
      rw [he,he]
    exact h q ((aspec v.1 q).mpr ⟨hq,hz⟩)

end
end JSP1045.PanelGrowth.RelativeTri
#print axioms JSP1045.PanelGrowth.RelativeTri.by_tests
