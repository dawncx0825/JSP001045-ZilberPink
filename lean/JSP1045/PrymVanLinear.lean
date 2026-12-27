import JSP1045.PrymRich
import OAI.NumberTheory.Transcendence.MumfordTate.M.MonoReader

/-! A separating Picard–Lefschetz orbit in a self-dual representation.
The separating rank-one variation of the geometric pencil suffices,
without computing intersection numbers between pairs of vanishing cycles. -/
noncomputable section
namespace JSP1045.Prym.Vanishing

open Matrix Module Set Function
open OAI.NumberTheory.Transcendence.MumfordTate.M

variable {G E : Type} [AddCommGroup E] [Module ℚ E]
    {ρ : G → (E ≃ₗ[ℚ] E)}

theorem orbit_top (sharp : SharpVariation ρ)
    (closure : ∀ g h, ∃ k, ∀ c, ρ g (ρ k c) = ρ h c)
    (b : E ≃ₗ[ℚ] Dual ℚ E) (pair : ∀ g c e, b (ρ g c) (ρ g e) = b c e)
    {v : E} (hv : v ≠ 0) : Submodule.span ℚ (range fun g => ρ g v) = ⊤ := by
  let R : Reader ℚ E E E := ⟨b.toLinearMap.flip,LinearMap.id,0⟩
  have hR : R.Exact := by
    refine ⟨fun _ => rfl,fun c => ?_⟩
    change c = 0 ↔ ∀ e : E, (0 : E) = 0 → b e c = 0
    constructor
    · rintro rfl e _
      exact map_zero _
    · intro h
      by_contra hn
      obtain ⟨f,hf⟩ := Projective.exists_dual_ne_zero ℚ hn
      obtain ⟨e,rfl⟩ := b.surjective f
      exact hf (h e rfl)
  refine Submodule.dualAnnihilator_eq_bot_iff.mp (eq_bot_iff.mpr ?_)
  intro l hl
  obtain ⟨x,rfl⟩ := b.surjective l
  have hx := R.separate hR ρ closure ρ sharp (fun g c e => pair g e c)
    (fun _ _ => rfl) v hv x (fun g => (Submodule.mem_dualAnnihilator _).mp hl _
      (Submodule.subset_span (mem_range_self g)))
  rw [hx,map_zero]
  exact Submodule.zero_mem _

variable {n : Type} [DecidableEq n] [Fintype n] [Nonempty n] {A : G → Matrix n n ℚ}

theorem vanishing_orbits (sharp : SharpVariation ρ)
    (closure : ∀ g h, ∃ k, ∀ c, ρ g (ρ k c) = ρ h c)
    (b : E ≃ₗ[ℚ] Dual ℚ E) (pair : ∀ g c e, b (ρ g c) (ρ g e) = b c e)
    (e : E ≃ₗ[ℚ] (n → ℚ)) (rep : ∀ g v, A g *ᵥ e v = e (ρ g v)) :
    ∃ (m : G) (u v : n → ℚ), A m - 1 = vecMulVec u v ∧
      Submodule.span ℚ (range fun g => A g *ᵥ u) = ⊤ ∧
      Submodule.span ℚ (range fun g => v ᵥ* A g) = ⊤ := by
  obtain ⟨m,⟨l,h⟩,detect⟩ := id sharp
  have ne : ∃ x, ρ m x ≠ x := by
    by_contra! he
    obtain ⟨i⟩ := ‹Nonempty n›
    have h0 := congrArg e (detect (e.symm 1) fun g => he _)
    rw [e.apply_symm_apply,map_zero] at h0
    exact one_ne_zero (congrFun h0 i : (1:ℚ) = 0)
  obtain ⟨x,hx⟩ := ne
  have lx : l x ≠ 0 := mt (h x) hx
  let u := (l x)⁻¹ • (ρ m x - x)
  have nu : u ≠ 0 := smul_ne_zero (inv_ne_zero lx) (sub_ne_zero.mpr hx)
  obtain ⟨v,hv⟩ := (dotProductEquiv ℚ n).surjective (l.comp e.symm.toLinearMap)
  have val (y) : v ⬝ᵥ e y = l y := by
    change dotProductEquiv ℚ n v (e y) = _
    rw [hv]
    simp
  have formula (y) : ρ m y - y = l y • u := by
    have h1 := h (y - (l y / l x) • x) (by
      rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ lx,sub_self])
    rw [map_sub,map_smul,sub_eq_sub_iff_sub_eq_sub] at h1
    rw [h1,← smul_sub,div_eq_mul_inv,mul_smul]
  refine ⟨m,e u,v,?_,?_,?_⟩
  · have mat (y) : (A m - 1) *ᵥ y = vecMulVec (e u) v *ᵥ y := by
      obtain ⟨z,rfl⟩ := e.surjective y
      rw [sub_mulVec, one_mulVec, rep, ← map_sub,formula,map_smul,vecMulVec_mulVec,val]
      ext i
      simp [mul_comm]
    exact ext_of_mulVec_single fun _ => mat _
  · have hs := congrArg (Submodule.map e.toLinearMap) (orbit_top sharp closure b pair nu)
    rw [Submodule.map_span,Submodule.map_top,LinearMap.range_eq_top.mpr e.surjective,
      ← range_comp] at hs
    simpa only [Function.comp_def, LinearEquiv.coe_coe,rep] using hs
  · refine Reader.top_of_sep _ (fun y hy => ?_)
    obtain ⟨z,rfl⟩ := e.surjective y
    rw [show z = 0 from ?_,map_zero]
    apply detect
    intro g
    apply h
    have h0 := hy _ (Submodule.subset_span (mem_range_self g))
    rwa [dotProduct_comm, ← dotProduct_mulVec,rep,val] at h0

end JSP1045.Prym.Vanishing
#print axioms JSP1045.Prym.Vanishing.vanishing_orbits
