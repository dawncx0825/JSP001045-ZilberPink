import JSP1045.TorusProject
import OAI.NumberTheory.Transcendence.MixedTate.AV.Construct
import JSP1045.LieSaturation

/-! Spanning the Lie space of a closed subtorus by periods, via coordinate
projections and finite component groups. No classification of subtori. -/
noncomputable section
namespace JSP1045
open CategoryTheory AlgebraicGeometry Set Module OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
attribute [local instance] expTheory

namespace Torus
variable {G : AGp (Sp ℂ)} (d : G.SemiData) (H : AddSubgroup (Points d))
variable (hc : ZC (H : Set (Points d))) (L : Submodule ℂ (LieG G))
    (hh : ∀ x ∈ H, ∃ v ∈ L, expG d v = x) (he : ∀ v ∈ L, expG d v ∈ H)
variable {ι : Type} [Fintype ι] (c : G.TorusCoords ι)
local notation "q₀" => Sp.pt (RingHom.id ℂ)

omit [Fintype ι] in
include hc hh he in
theorem coord_period (r : ι → ι) {v : LieG G} (hv : v ∈ L)
    (hp : ∀ j, c.lie q₀ v (r j) = 0 ∨ c.lie q₀ v (r j) = tatePeriod) :
    ∃ m : ℕ, 0 < m ∧ ∃ z ∈ L, z ∈ G.lattice q₀ ∧
      ∀ j, c.lie q₀ z (r j) = (m : ℂ) * c.lie q₀ v (r j) := by
  let f := coordMap c r
  have hz : G.exp q₀ (f.d q₀ v) = 0 := by
    apply c.ext_pt
    intro j
    rw [c.val_exp, c.val_zero, coord_d]
    rcases hp j with h|h <;> simp [h]
  obtain ⟨m,hm,z,hl,hlat,eq⟩ := lift_multiple d (onGroup d d f) (f.d q₀) (G.exp q₀)
    (lattice_countable G) (fun v => AGp.pt_exp f v) H (hc.inter (onGroup_ker d d f)) L hh he hv hz
  refine ⟨m,hm,z,hl,hlat,fun j => ?_⟩
  rw [← coord_d c r z j, ← coord_d c r v j, eq, map_nsmul, Pi.smul_apply,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_mul]

include hc hh he c in
theorem periods :
    L ≤ Submodule.span ℂ {v | v ∈ L ∧ v ∈ G.lattice q₀} := by
  classical
  let B := Submodule.span ℂ {v | v ∈ L ∧ v ∈ G.lattice q₀}
  let a := c.lie q₀
  have aux (s : Finset ι) : ∀ v ∈ L, (∀ j, j ∉ s → a v j = 0) → v ∈ B := by
    induction s using Finset.induction_on with
    | empty =>
      intro v _ hv
      have h : v = 0 := a.injective (by ext i; simp [hv i])
      rw [h]; exact B.zero_mem
    | @insert i s hi ih =>
      intro v hv h
      by_cases e : a v i = 0
      · refine ih v hv (fun j hj => ?_)
        by_cases ji : j = i
        · rwa [ji]
        · exact h j (by simp [ji,hj])
      let r := fun j => if j ∈ s then i else j
      let k := tatePeriod / a v i
      have ki : a (k • v) i = tatePeriod := by
        rw [map_smul, Pi.smul_apply, smul_eq_mul]
        exact div_mul_cancel₀ _ e
      have hp (j : ι) : a (k • v) (r j) = 0 ∨ a (k • v) (r j) = tatePeriod := by
        by_cases hj : j ∈ s
        · right; simpa [r,hj] using ki
        by_cases ji : j = i
        · subst j; right; simpa [r,hi] using ki
        left
        have hj' := h j (by simp [hj,ji])
        simp [r,hj,hj']
      obtain ⟨m,hm,z,hz,hlat,eq⟩ := coord_period d H hc L hh he c r (L.smul_mem k hv) hp
      have zb : z ∈ B := Submodule.subset_span ⟨hz,hlat⟩
      have t : (m : ℂ) • (k • v) - z ∈ B := by
        refine ih _ (L.sub_mem (L.smul_mem _ (L.smul_mem _ hv)) hz) ?_
        intro j hj
        have eqj : a z j = (m : ℂ) * a (k • v) j := by simpa only [r,ite_eq_right hj] using eq j
        rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, eqj, sub_self]
      have y : (m : ℂ) • (k • v) ∈ B := (B.sub_mem_iff_left zb).mp t
      have mn : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
      have kn : k ≠ 0 := div_ne_zero tatePeriod_ne_zero e
      exact (B.smul_mem_iff kn).mp ((B.smul_mem_iff mn).mp y)
  exact fun v hv => aux Finset.univ v hv (by simp)

end Torus

variable {G : AGp (Sp ℂ)} (d : G.SemiData) (H : AddSubgroup (Points d))

/-- The part in the torus kernel is spanned by the integral periods there.
The preimage of H in the torus may be disconnected. -/
theorem torus_span (hc : ZC (H : Set (Points d))) (L : Submodule ℂ (LieG G))
    (hh : ∀ x ∈ H, ∃ v ∈ L, expG d v = x) (he : ∀ v ∈ L, expG d v ∈ H) :
    let q := Sp.pt (.id ℂ)
    Submodule.span ℂ {v | v ∈ L ⊓ (d.p.d q).ker ∧ v ∈ G.lattice q} = L ⊓ (d.p.d q).ker := by
  intro q
  let b := d.torus.semiData
  let i := d.i.d q
  let K := H.comap (onGroup b d d.i)
  have ck : ZC (K : Set (Points b)) := hc.preimage (onGroup_morph b d d.i)
  obtain ⟨A,ak,ia,ca,ma⟩ := subgroup_component b K ck
  obtain ⟨D,cover,sub,_⟩ := lie_image b A ca ia
  have eq : D = L.comap i := by
    apply le_antisymm
    · have dl : D.map i ≤ L := by
        apply exp_space_le d
        rintro _ ⟨v,hv,rfl⟩
        apply hh
        have h : onGroup b d d.i (expG b v) ∈ H := ak (sub v hv)
        exact (congrArg (fun z : Points d => z ∈ H) (AGp.pt_exp d.i v)).mp h
      exact Submodule.map_le_iff_le_comap.mp dl
    · apply exp_space_le_multiple b
      intro v hv
      have hk : expG b v ∈ K :=
        (congrArg (fun z : Points d => z ∈ H) (AGp.pt_exp d.i v)).mpr (he _ hv)
      obtain ⟨m,hm,h⟩ := ma _ hk
      exact ⟨m,hm,cover _ h⟩
  have di : L ⊓ (d.p.d q).ker = D.map i := by
    rw [eq,Submodule.map_comap_eq, (d.seq.exact_d q).linearMap_ker_eq, inf_comm]
  refine le_antisymm (Submodule.span_le.mpr (fun _ hv => hv.1)) ?_
  conv_lhs => rw [di]
  refine (Submodule.map_mono (f := i) (Torus.periods b A ca D cover sub d.torus.coords)).trans ?_
  rw [Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨v,⟨hv,hp⟩,rfl⟩
  apply Submodule.subset_span
  refine ⟨di.symm.le ?_,AGp.mem_lattice.mpr ?_⟩
  · exact ⟨v,hv,rfl⟩
  · change G.exp q (d.i.d q v) = 0
    rw [← AGp.pt_exp, AGp.mem_lattice.mp hp, map_zero]

end JSP1045
