import JSP1045.PinkPolarModular

/-! One small neat level simultaneously meets the translation,
central and linear congruences of all the Darboux charts. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink Pink.PointedDomain
open OAI.NumberTheory.Transcendence Groups Matrix QGrp Hodge
open Exponential.Siegel Filter Set Topology
attribute [local instance 100] LieRing.ofAssociativeRing

private lemma shrink_at {G : QGrp} {f : G → ℂ} (reg : Regular f)
    (gal : ∀ σ g, f (G.gal σ g) = σ (f g)) {d : ℕ} (hd : d ≠ 0) :
    ∀ᶠ u in 𝓝 (1 : G.af), ∀ g : G.pts ℚ, G.diag g = u → DivisibleBy d (f g.val - f 1) := by
  obtain ⟨K,_,_,e⟩ := regular_shrink (G := G) (fun _ : Unit => f)
    (fun _ => reg) (fun _ => gal) d hd univ_mem
  filter_upwards [K.nhds] with u hu g h
  exact e g (h.symm ▸ hu) ()

namespace PolarOrigin
variable {m : PointedDomain} (O : PolarOrigin m) {p : Middle m}
    {A : PolarFamily p} (b : ∀ i, DarbouxChart (A.form i))

include p in
private lemma center_small {d : ℕ} (hd : d ≠ 0) :
    ∀ᶠ u in 𝓝 (1 : m.P.af), ∀ i j, ∀ g : m.P.pts ℚ, m.P.diag g = u →
      DivisibleBy d (O.centralShift g.val i j) := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  let w := (O.atPoint m.pt).ping p i j
  have l := shrink_at (G := m.P) w.d_reg w.d_gal hd
  rw [w.d_one] at l
  simp only [sub_zero] at l
  exact l

private lemma shift_small {d : ℕ} (hd : d ≠ 0) :
    ∀ᶠ u in 𝓝 (1 : m.P.af), ∀ i j, ∀ g : m.P.pts ℚ, m.P.diag g = u →
      DivisibleBy d (((b i).right *ᵥ O.translation p g.val) j) := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  have r : Regular (O.translation p) :=
    regular_pi_iff.mpr fun k => (O.atPoint m.pt).Δ_reg ((LinearMap.proj k).comp p.π)
  have l : Regular (fun g => (b i).right *ᵥ O.translation p g) := regular_const.matrix_mulVec r
  have h := shrink_at (G := m.P) (l.apply j) (by
    intro σ g
    have q : O.translation p (m.P.gal σ g) = twist σ (O.translation p g) := by
      unfold translation
      change p.π ((O.atPoint m.pt).Δ (m.P.gal σ g)) = _
      rw [EulerSplitting.Δ_gal,p.π_gal]; rfl
    change _ = (twist σ ((b i).right *ᵥ O.translation p g)) j
    rw [q,twist_matrix_mulVec,DarbouxChart.gal_right]) hd
  rw [show O.translation p 1 = 0 by simp [translation,Δ],mulVec_zero] at h
  simpa only [Pi.zero_apply,sub_zero] using h

private lemma linear_small {d : ℕ} (hd : d ≠ 0) :
    ∀ᶠ u in 𝓝 (1 : m.P.af), ∀ i j k, ∀ g : m.P.pts ℚ, m.P.diag g = u →
      DivisibleBy d ((b i).linear (p.rep.rep g.val).val j k - (1 : Matrix _ _ ℂ) j k) := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
  have r : Regular (fun g => (b i).linear (p.rep.rep g).val) :=
    (regular_const.matrix_mul p.rep.regular_rep.units_val).matrix_mul regular_const
  have h := shrink_at (G := m.P) (r.matrix_apply j k) (by
    intro σ g
    have eq : (p.rep.rep (m.P.gal σ g)).val = twist σ (p.rep.rep g).val :=
      congrArg (gl p.n).mat (p.rep.gal σ g)
    change _ = (twist σ ((b i).linear (p.rep.rep g).val)) j k
    simp only [DarbouxChart.linear,eq,twist_matrix_mul,
      DarbouxChart.gal_right,DarbouxChart.gal_left]) hd
  rw [map_one,Units.val_one,DarbouxChart.linear_one] at h
  exact h


/-- Congruence modulus can be any strictly positive integer, and the
level can be required to lie in any prescribed identity neighbourhood. -/
theorem shrink_polar (d : ℕ) (hd : d ≠ 0) {U : Set m.P.af} (hu : U ∈ 𝓝 1) :
    ∃ K : m.Level, DefinedOver.LevelNeat K.val ∧ (K.val : Set m.P.af) ⊆ U ∧
      ∀ g ∈ m.Gamma K, (∀ i j, DivisibleBy d (O.centralShift g i j)) ∧
      ∀ i, (∀ j, DivisibleBy d (((b i).right *ᵥ O.translation p g) j)) ∧
        ∀ j k, DivisibleBy d ((b i).linear (p.rep.rep g).val j k - (1 : Matrix _ _ ℂ) j k) := by
  have u := O.center_small (p := p) hd
  have v := O.shift_small b hd
  have w := linear_small b hd
  obtain ⟨K,nk,h⟩ := QGrp.exists_small_neat (inter_mem hu (u.and (v.and w)))
  refine ⟨K,nk,fun _ hh => (h hh).1,?_⟩
  intro g hg
  obtain ⟨-,r,t⟩ := (mem_Gamma g).mp hg
  obtain ⟨e,f,l⟩ := (h t).2
  exact ⟨fun i j => e i j ⟨g,r⟩ rfl,fun i =>
    ⟨fun j => f i j ⟨g,r⟩ rfl,fun j k => l i j k ⟨g,r⟩ rfl⟩⟩

theorem theta_level (N : ℕ) (hN : N ≠ 0) {U : Set m.P.af} (hu : U ∈ 𝓝 1) :
    ∃ K : m.Level, DefinedOver.LevelNeat K.val ∧ (K.val : Set m.P.af) ⊆ U ∧
      ∀ g ∈ m.Gamma K,
        (∀ i j, ∃ k : ℤ, O.centralShift g i j = 2 * (k : ℂ)) ∧
        ∀ i, ∃ (v : Idx (b i).g → ℤ) (P : Exponential.Siegel.Gamma (b i).g),
          (b i).right *ᵥ O.translation p g = (2 * N : ℂ) • iv ℂ v ∧
          P.mx ℂ = (b i).linear (p.rep.rep g).val ∧
          (∃ L : Matrix (Idx (b i).g) (Idx (b i).g) ℤ,
            P.val = 1 + (2 * (N : ℤ)^2) • L) ∧
          ∀ x : m.dom, (b i).period ((m.h (m.act g x)).map p.rep) =
            P⁻¹.act ((b i).period ((m.h x).map p.rep)) := by
  obtain ⟨K,nk,h,e⟩ := O.shrink_polar b (2*N^2) (by positivity) hu
  refine ⟨K,nk,h,?_⟩
  intro g hg
  obtain ⟨c,w⟩ := e g hg
  have gm := neat_polar m K nk hg
  constructor
  · intro i j
    obtain ⟨k,ek⟩ := c i j
    refine ⟨(N:ℤ)^2 * k,?_⟩
    rw [ek]; push_cast; ring
  intro i
  obtain ⟨s,t⟩ := w i
  unfold DivisibleBy at s
  choose v hv using s
  obtain ⟨P,eq,L,eL⟩ := (b i).integral_linear (A.preserves i gm) t
  refine ⟨fun j => (N:ℤ) * v j,P,?_,eq,⟨L,?_⟩,?_⟩
  · funext j
    rw [hv,Pi.smul_apply,smul_eq_mul,iv_apply]; push_cast; ring
  · simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using eL
  · intro x
    apply (b i).period_act (A.pos i x) (A.pos i _) _ eq
    change (p.rep.rep (m.h (m.act g x) iDel)).val * _ = _ * (p.rep.rep (m.h x iDel)).val
    rw [h_act gm.1,← Units.val_mul,← map_mul,inv_mul_cancel_right,map_mul,Units.val_mul]

#print axioms theta_level

end PolarOrigin
end JSP1045.PinkBridge
