import JSP1045.PrymSpanShear
import JSP1045.PrymCompactColumns

/-! Recover the comparison on a punctured model, retaining the
surviving graph vector and inertia compatibility. -/
noncomputable section
set_option maxHeartbeats 470000
namespace JSP1045.Prym.Near
open Matrix Function Set
open OAI.NumberTheory.Transcendence Betti
local notation "L" => ℚ_[2]
local notation "ρ" => algebraMap ℚ L

variable {m n k r : Type} [Fintype m] [Fintype n] [Fintype k] [Fintype r]

structure OpenData (G : (m → L) → (n → L) → Prop)
    (N : Matrix m m L) (Γ : Matrix m k L) (ζ : (n → ℚ) → Prop)
    (A : Submodule L (m → L)) (β : Matrix n m L) : Prop where
  read : ∀ v w, G v w ↔ v ∈ A ∧ β *ᵥ v = w
  epi : ∀ w, ∃ v ∈ A, β *ᵥ v = w
  sub : N.mulVecLin.ker ≤ A
  var : N.mulVecLin.range ≤ Γ.mulVecLin.range
  ker : ∀ v ∈ A, β *ᵥ v = 0 → v ∈ Γ.mulVecLin.range
  shear : ∀ v w, G v w → ∀ a : L, G (v + a • (N *ᵥ v)) w
  witness : ∃ (x : k → L) (w : n → ℚ), ζ w ∧ Γ *ᵥ x ∈ A ∧ β *ᵥ Γ *ᵥ x ≠ 0 ∧
    β *ᵥ Γ *ᵥ x = ρ ∘ w

namespace Corners.Comparison

variable {X : Type} [TopologicalSpace X] [T2Space X] {p : C(X,ℂ)} {d : C(X,X)}
    {D N : Set X} {ε : ℝ} {V : Set ℂ} {C : Corners p d D N}
    (B : C.Comparison V ε) (hd : Involutive d) (e : ∀ x, p (d x) = p x)
    (u : (m → ℚ) ≃ₗ[ℚ] minusSpace d e ε)
    (j : (n → ℚ) →ₗ[ℚ] partH p D) (inj : Injective j)
    (rj : ∀ y, y ∈ Set.range j ↔ C.tau hd e y = -y)
    {g : (m → ℚ) → (n → ℚ) → Prop}
    (eq : ∀ v w, g v w ↔ B.Rel (u v).val (j w))
    {G : (m → L) → (n → L) → Prop}
    (read : ∀ v w, G v w ↔ (v,w) ∈ spanGraph g)
    {W Y : Type} [AddCommGroup W] [Module ℚ W] [AddCommGroup Y] [Module ℚ Y]

include eq rj inj read in
theorem open_data {R : Matrix m m ℚ} {T : Matrix m m L}
    (log : ∀ v, u (R *ᵥ v) = B.logMinus e (u v)) (res : T = -(R.map ρ))
    (η : (r → ℚ) ≃ₗ[ℚ] W) (i : W →ₗ[ℚ] minusSpace d e ε) (f : W →ₗ[ℚ] Y)
    (b : Matrix m r L) (γ : Matrix r k ℚ)
    {g₀ : (m → ℚ) → (r → ℚ) → Prop}
    (eq₀ : ∀ v w, g₀ v w ↔ i (η w) = u v)
    (sp : ∀ v w, (v,w) ∈ spanGraph g₀ ↔ b *ᵥ w = v)
    (col : ∀ w, w ∈ γ.mulVecLin.range ↔ f (η w) = 0)
    (sub : (B.logMinus e).ker ≤ B.portion e)
    (var : (B.logMinus e).range ≤ f.ker.map i)
    (ker : ∀ x : B.portion e, B.readCut hd e x = 0 → x.val ∈ f.ker.map i)
    (ζ : (n → ℚ) → Prop)
    (one : ∃ (z : W) (w : n → ℚ), f z = 0 ∧ ζ w ∧ w ≠ 0 ∧ B.Rel (i z).val (j w)) :
    ∃ A β, OpenData G T (b * γ.map ρ) ζ A β := by
  obtain ⟨Γ,hΓ,ran⟩ := graph_columns_at u η i f b γ eq₀ sp col
  rw [← ran] at var ker
  obtain ⟨A,β,h,epi,sub',var',ker'⟩ := B.graph_span hd e u j inj rj eq log sub var ker
  rw [← hΓ]
  refine ⟨A,β,fun v w => (read _ _).trans (h _ _),epi,?_,?_,ker',?_,?_⟩
  · intro v hv
    apply sub'
    rw [LinearMap.mem_ker,mulVecLin_apply,res,neg_mulVec,neg_eq_zero] at hv
    exact hv
  · rintro _ ⟨v,rfl⟩
    rw [res,mulVecLin_apply,neg_mulVec]
    exact Submodule.neg_mem _ (var' ⟨v,rfl⟩)
  · exact fun v w h a => (read _ _).mpr (B.span_shear e u j eq log res v w ((read _ _).mp h) a)
  obtain ⟨z,w,hz,hw,nw,hzw⟩ := one
  have ok : i z ∈ Γ.mulVecLin.range.map u.toLinearMap := by rw [ran];exact ⟨z,hz,rfl⟩
  obtain ⟨_,⟨x,rfl⟩,hx⟩ := ok
  change u (Γ *ᵥ x) = i z at hx
  have q : g (Γ *ᵥ x) w := (eq _ _).mpr (by rw [hx];exact hzw)
  have q' : (ρ ∘ (Γ *ᵥ x),ρ ∘ w) ∈ spanGraph g := Submodule.subset_span ⟨_,_,q,rfl⟩
  rw [show ρ ∘ (Γ *ᵥ x) = Γ.map ρ *ᵥ (ρ ∘ x) from funext ((ρ).map_mulVec Γ x)] at q'
  obtain ⟨mem,hb⟩ := (h _ _).mp q'
  refine ⟨_,w,hw,mem,?_,hb⟩
  rw [hb]
  intro h0
  apply nw
  funext t
  apply (ρ).injective
  exact (congrFun h0 t).trans (map_zero _).symm

end Corners.Comparison
end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.Corners.Comparison.open_data
