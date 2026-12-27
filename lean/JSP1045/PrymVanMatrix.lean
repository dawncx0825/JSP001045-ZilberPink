import JSP1045.PrymVanBoth

/-! Full matrix span from the two-sided separation property. -/
noncomputable section
namespace JSP1045.Prym.Vanishing
open OAI.NumberTheory.Transcendence MumfordTate.M
open Set Function Betti Pencil Milnor Curves Plane VanPacket Module Matrix

local notation "η" => algebraMap ℚ ℂ

variable {n : Type} [DecidableEq n] [Fintype n] [Nonempty n]

section
variable {G E : Type} [AddCommGroup E] [Module ℚ E] {ρ : G → (E ≃ₗ[ℚ] E)}
    {A : G → Matrix n n ℚ}

theorem Separating.orbits (hρ : Separating ρ)
    (e : E ≃ₗ[ℚ] (n → ℚ)) (rep : ∀ g v, A g *ᵥ e v = e (ρ g v)) :
    ∃ (m : G) (u v : n → ℚ), A m - 1 = vecMulVec u v ∧
      Submodule.span ℚ (range fun g => A g *ᵥ u) = ⊤ ∧
      Submodule.span ℚ (range fun g => v ᵥ* A g) = ⊤ := by
  obtain ⟨m,⟨l,h⟩,detect,dual⟩ := id hρ
  have ne : ∃ x, ρ m x ≠ x := by
    by_contra! he
    obtain ⟨i⟩ := ‹Nonempty n›
    have h0 := congrArg e (detect (e.symm 1) fun g => he _)
    rw [e.apply_symm_apply,map_zero] at h0
    exact one_ne_zero (congrFun h0 i : (1:ℚ) = 0)
  obtain ⟨x,hx⟩ := ne
  have lx : l x ≠ 0 := mt (h x) hx
  let u := (l x)⁻¹ • (ρ m x - x)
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
  · have hu : Submodule.span ℚ (range fun g => ρ g u) = ⊤ := by
      refine Submodule.dualAnnihilator_eq_bot_iff.mp (eq_bot_iff.mpr ?_)
      intro f hf
      change f = 0
      apply dual f
      intro g y
      have a := (Submodule.mem_dualAnnihilator _).mp hf _
        (Submodule.subset_span (mem_range_self g))
      rw [← sub_eq_zero,← map_sub,← map_sub,formula,map_smul,map_smul,a,smul_zero]
    have hs := congrArg (Submodule.map e.toLinearMap) hu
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

theorem Separating.span (hρ : Separating ρ)
    (e : E ≃ₗ[ℚ] (n → ℚ)) (rep : ∀ g v, A g *ᵥ e v = e (ρ g v))
    (mul : ∀ g h, ∃ k, A k = A g * A h)
    (S : Submodule ℂ (Matrix n n ℂ)) (mem : ∀ g, (A g).map η ∈ S) : S = ⊤ := by
  obtain ⟨m,u,v,eq,hu,hv⟩ := hρ.orbits e rep
  refine tensor_top hu hv S fun g h => ?_
  obtain ⟨i,hi⟩ := mul g m
  obtain ⟨j,hj⟩ := mul i h
  obtain ⟨k,hk⟩ := mul g h
  have a := S.sub_mem (mem j) (mem k)
  rw [← vecMulVec_mul,← mul_vecMulVec,← eq,mul_sub,mul_one,sub_mul,← hi,← hj,← hk]
  convert a using 1
  ext
  simp

end

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    {F : VanPacket X (B × ℂ)} {s : B} {N : Set (F.PB s)} {a : F.good}
    {Y P : Type} [TopologicalSpace Y] [TopologicalSpace P] {G : VanPacket Y P}
    {D : Deck F}

theorem PencilH1.matrix_span (p : PencilH1 F s N) (R : Rescale D G s) (hd : D.Ambient)
    (e : kernel F a ≃ₗ[ℚ] (n → ℚ)) (A : πpath a a → Matrix n n ℚ)
    (rep : ∀ q v, A q *ᵥ e v = e (action q v)) :
    Submodule.span ℂ (range (fun q => (A q).map η)) = ⊤ := by
  have : Nontrivial (kernel F a) := e.symm.injective.nontrivial
  refine (p.separating R hd a).span e rep ?_ _
    (fun q => Submodule.subset_span (mem_range_self q))
  intro g h
  refine ⟨h.trans g,ext_of_mulVec_single (fun i => ?_)⟩
  obtain ⟨v,hv⟩ := e.surjective (Pi.single i 1)
  rw [← hv,← mulVec_mulVec,rep,rep,rep,action_trans]

end JSP1045.Prym.Vanishing
#print axioms JSP1045.Prym.Vanishing.PencilH1.matrix_span
