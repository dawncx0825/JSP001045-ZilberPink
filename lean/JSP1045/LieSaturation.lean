import Mathlib.Analysis.Real.Cardinality
import JSP1045.LieImage

/-! Period lifting using only finiteness of the number of components.
No quotient semiabelian variety needs to be constructed. -/
noncomputable section
namespace JSP1045
open AlgebraicGeometry Set Module OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
attribute [local instance] expTheory
variable {G : AGp (Sp ℂ)} (d : G.SemiData)

theorem lattice_countable (T : AGp (Sp ℂ)) : Countable (T.lattice (Sp.pt (.id ℂ))) :=
  TopologicalSpace.separableSpace_iff_countable.mp inferInstance

private theorem line_zero {V : Type} [AddCommGroup V] [Module ℂ V] {v : V}
    (h : (range fun a : ℂ => a • v).Countable) : v = 0 := by
  have : Uncountable ℂ := Complex.ofReal_injective.uncountable
  by_contra hn
  exact Set.not_countable_univ (α := ℂ) (by
    have inj : Function.Injective (fun a : ℂ => a • v) := smul_left_injective ℂ hn
    refine (h.preimage inj).mono ?_
    exact fun a _ => mem_range_self a)

theorem exp_space_le_multiple {D L : Submodule ℂ (LieG G)}
    (h : ∀ v ∈ D, ∃ m : ℕ, 0 < m ∧ ∃ w ∈ L, expG d w = m • expG d v) : D ≤ L := by
  intro v hv
  apply (Submodule.Quotient.mk_eq_zero L).mp
  apply line_zero (v := L.mkQ v)
  let l := G.lattice (Sp.pt (.id ℂ))
  have : Countable ↥l := lattice_countable G
  let f (p : ℕ × ↥l) := (p.1 : ℂ)⁻¹ • L.mkQ p.2.val
  apply (countable_range f).mono
  rintro _ ⟨a,rfl⟩
  obtain ⟨m,hm,w,hw,he⟩ := h _ (D.smul_mem a hv)
  rw [← map_nsmul] at he
  have hlat : m • (a • v) - w ∈ l := AGp.exp_eq_exp.mp he.symm
  refine ⟨(m,⟨_,hlat⟩),?_⟩
  change (m : ℂ)⁻¹ • L.mkQ (m • (a • v) - w) = a • L.mkQ v
  rw [map_sub,map_nsmul,map_smul,show L.mkQ w = 0 from (Submodule.Quotient.mk_eq_zero L).mpr hw,
    sub_zero, ← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀ (show (m : ℂ) ≠ 0 by exact_mod_cast hm.ne')]

theorem exp_space_le {D L : Submodule ℂ (LieG G)}
    (h : ∀ v ∈ D, ∃ w ∈ L, expG d w = expG d v) : D ≤ L := by
  intro v hv
  by_contra hn
  have nz : L.mkQ v ≠ 0 := mt (Submodule.Quotient.mk_eq_zero L).mp hn
  let l := G.lattice (Sp.pt (.id ℂ))
  have cl : (l : Set (LieG G)).Countable := by
    change Countable ↥l
    exact lattice_countable G
  have bound : (range fun a : ℂ => a • L.mkQ v).Countable := by
    apply (cl.image L.mkQ).mono
    rintro _ ⟨a,rfl⟩
    obtain ⟨w,hw,he⟩ := h _ (D.smul_mem a hv)
    refine ⟨a • v - w, AGp.exp_eq_exp.mp he.symm,?_⟩
    rw [map_sub,map_smul,show L.mkQ w = 0 from (Submodule.Quotient.mk_eq_zero L).mpr hw,sub_zero]
  exact nz (line_zero bound)

/-- A closed subgroup admits an exponential parametrization up to positive
multiples, with no connectivity assumption. -/
theorem exp_multiple (H : AddSubgroup (Points d)) (hc : ZC (H : Set (Points d))) :
    ∃ D : Submodule ℂ (LieG G), (∀ v ∈ D, expG d v ∈ H) ∧
      ∀ x ∈ H, ∃ m : ℕ, 0 < m ∧ ∃ v ∈ D, expG d v = m • x := by
  obtain ⟨K,le,hi,hk,hm⟩ := subgroup_component d H hc
  obtain ⟨D,cover,sub,_⟩ := lie_image d K hk hi
  refine ⟨D,fun v hv => le (sub _ hv),?_⟩
  intro x hx
  obtain ⟨m,hm,h⟩ := hm x hx
  exact ⟨m,hm,cover _ h⟩

/-- Any period of a homomorphic image lifts after multiplication, provided
the kernel on the original subgroup is algebraic. -/
theorem lift_multiple {A : Type} [AddCommGroup A] {V : Type} [AddCommGroup V] [Module ℂ V]
    (f : Points d →+ A) (p : LieG G →ₗ[ℂ] V) (e : V →+ A) (ker : Countable e.ker)
    (he : ∀ v, f (expG d v) = e (p v))
    (H : AddSubgroup (Points d)) (hc : ZC (↑(H ⊓ f.ker) : Set (Points d)))
    (L : Submodule ℂ (LieG G))
    (cover : ∀ x ∈ H, ∃ v ∈ L, expG d v = x) (sub : ∀ v ∈ L, expG d v ∈ H)
    {v : LieG G} (hv : v ∈ L) (h : e (p v) = 0) :
    ∃ m : ℕ, 0 < m ∧ ∃ z ∈ L, expG d z = 0 ∧ p z = m • p v := by
  obtain ⟨D,hd,hx⟩ := exp_multiple d (H ⊓ f.ker) hc
  have le : D ≤ L := exp_space_le d (fun w hw => cover _ (hd w hw).1)
  have hz (w) (hw : w ∈ D) : p w = 0 := by
    apply line_zero
    ·
      apply (show (e.ker : Set V).Countable from ker).mono
      rintro _ ⟨a,rfl⟩
      change a • p w ∈ e.ker
      rw [← map_smul, AddMonoidHom.mem_ker, ← he]
      exact (hd _ (D.smul_mem a hw)).2
  obtain ⟨m,hm,w,hw,eq⟩ := hx (expG d v) ⟨sub _ hv,(he v).trans h⟩
  exact ⟨m,hm,m • v - w,L.sub_mem (L.nsmul_mem hv m) (le hw),
    by rw [map_sub,map_nsmul,eq,sub_self],by rw [map_sub,map_nsmul,hz w hw,sub_zero]⟩

end JSP1045
