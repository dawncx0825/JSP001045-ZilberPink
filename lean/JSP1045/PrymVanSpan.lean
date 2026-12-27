import JSP1045.PrymVanLinear

/-! Full matrix span from a rational Picard–Lefschetz packet. -/
noncomputable section
namespace JSP1045.Prym.Vanishing

open Matrix Module Set Function
open OAI.NumberTheory.Transcendence.MumfordTate.M

variable {G E : Type} [AddCommGroup E] [Module ℚ E]
    {ρ : G → (E ≃ₗ[ℚ] E)}
    {n : Type} [DecidableEq n] [Fintype n] [Nonempty n] {A : G → Matrix n n ℚ}

local notation "η" => algebraMap ℚ ℂ

omit [Nonempty n] in
lemma tensor_top {u v : G → n → ℚ}
    (hu : Submodule.span ℚ (range u) = ⊤) (hv : Submodule.span ℚ (range v) = ⊤)
    (S : Submodule ℂ (Matrix n n ℂ))
    (mem : ∀ g h, (vecMulVec (u g) (v h)).map η ∈ S) : S = ⊤ := by
  let T : Submodule ℚ (Matrix n n ℚ) :=
    { carrier := {A | A.map η ∈ S}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy => by
        change (x + y).map η ∈ S
        rw [show (x+y).map η = x.map η + y.map η by ext; simp]
        exact S.add_mem hx hy
      smul_mem' := fun c x hx => by
        change (c • x).map η ∈ S
        rw [show (c • x).map η = η c • x.map η by ext; simp]
        exact S.smul_mem _ hx }
  have h (x y : n → ℚ) : vecMulVec x y ∈ T := by
    let L (y : n → ℚ) : (n → ℚ) →ₗ[ℚ] Matrix n n ℚ :=
      { toFun := fun x => vecMulVec x y
        map_add' := fun x z => add_vecMulVec x z y
        map_smul' := fun c x => smul_vecMulVec c x y }
    change x ∈ T.comap (L y)
    refine (hu.ge.trans (Submodule.span_le.mpr ?_)) Submodule.mem_top
    rintro _ ⟨g,rfl⟩
    let R : (n → ℚ) →ₗ[ℚ] Matrix n n ℚ :=
      { toFun := vecMulVec (u g)
        map_add' := fun a b => vecMulVec_add (u g) a b
        map_smul' := fun c a => vecMulVec_smul c (u g) a }
    change y ∈ T.comap R
    refine (hv.ge.trans (Submodule.span_le.mpr ?_)) Submodule.mem_top
    rintro _ ⟨k,rfl⟩
    exact mem g k
  apply top_unique
  rintro M -
  refine Matrix.induction_on' M S.zero_mem (fun _ _ => S.add_mem) ?_
  intro i j z
  have m := h (Pi.single i 1) (Pi.single j 1)
  rw [← single_eq_single_vecMulVec_single] at m
  change (single i j (1:ℚ)).map η ∈ S at m
  convert S.smul_mem z m using 1
  ext a b
  simp [Matrix.single_apply]

theorem sharp_span (sharp : SharpVariation ρ)
    (closure : ∀ g h, ∃ k, ∀ c, ρ g (ρ k c) = ρ h c)
    (b : E ≃ₗ[ℚ] Dual ℚ E) (pair : ∀ g c e, b (ρ g c) (ρ g e) = b c e)
    (e : E ≃ₗ[ℚ] (n → ℚ)) (rep : ∀ g v, A g *ᵥ e v = e (ρ g v))
    (mul : ∀ g h, ∃ k, A k = A g * A h)
    (S : Submodule ℂ (Matrix n n ℂ)) (mem : ∀ g, (A g).map η ∈ S) : S = ⊤ := by
  obtain ⟨m,u,v,eq,hu,hv⟩ := vanishing_orbits sharp closure b pair e rep
  refine tensor_top hu hv S fun g h => ?_
  obtain ⟨i,hi⟩ := mul g m
  obtain ⟨j,hj⟩ := mul i h
  obtain ⟨k,hk⟩ := mul g h
  have a := S.sub_mem (mem j) (mem k)
  rw [← vecMulVec_mul,← mul_vecMulVec,← eq,mul_sub,mul_one,sub_mul,← hi,← hj,← hk]
  convert a using 1
  ext
  simp

end JSP1045.Prym.Vanishing
#print axioms JSP1045.Prym.Vanishing.sharp_span
