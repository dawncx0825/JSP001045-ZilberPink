import JSP1045.PrymOpenAlgebra
import JSP1045.PrymScopeCompact

/-! A compact and an open comparison at the same radius have a
common specialization. It controls the two kernel bounds and the
sign of inverse inertia in the open comparison. -/
noncomputable section
set_option maxHeartbeats 490000
namespace JSP1045.Prym.Central
open AlgebraicGeometry CategoryTheory Function Set Matrix Filter _root_.Topology
open OAI.NumberTheory.Transcendence Betti Cell Groups
open Near Near.Corners Near.Corners.Comparison
local notation "L₂" => ℚ_[2]
local notation "ρ" => algebraMap ℚ L₂

variable {T : Scheme.{0}} {X : SFT T} {L : X.X.Line} {a : X.X.Raw}
    (D : DoubleCover L (a^2)) (ha : L.Reg a) (s : T.pt ℂ)
    {M : Type} [TopologicalSpace M] [T2Space M] {p : C(M,ℂ)} {d : C(M,M)}
    {P N P₀ : Set M} {V V₀ : Set ℂ} {ε : ℝ} {C : Corners p d P N}
    {C₀ : Corners p d P₀ N}
    (g : (total D ha).pt s ≃ₜ punct p P₀) (empty : P₀ = ∅)
    (hd : Involutive d) (e : ∀ x, p (d x) = p x)
    (deck : ∀ z, (g ((switch D ha).an s z)).val = d (g z).val)

include deck in
lemma joint_rel (B : C.Comparison V ε) (A : C₀.Comparison V₀ ε)
    (sh : A.S = B.S) (v : minusSpace d e ε) (w : (pair (glue D ha)).HB s ℚ 1) :
    A.Rel v.val (moved D ha s g w) ↔
      specializeMinus D ha s (g.trans (unpunctured p empty)) e (fun z => Subtype.ext (deck z)) B w = v := by
  let k := g.trans (unpunctured p empty)
  have t : moved D ha s g w = puncture p P₀ (moved D ha s k w) := by
    unfold moved puncture
    rw [LinearMap.comp_apply,LinearMap.comp_apply,← pullH_comp_apply]
    rfl
  rw [t,Near.Corners.Comparison.Rel,A.embed_puncture,(C₀.uncut empty _).eq_iff,sh]
  exact ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩

variable {m n k r : Type} [Fintype m] [DecidableEq m] [Fintype n] [Fintype k] [Fintype r]
    {S : Scheme.{0}} {Y : SFT S} {U : Y.X.Line} {b : Y.X.Raw}
    (E : DoubleCover U (b^2)) (hb : U.Reg b) (y : S.pt ℂ)
    (h : (total E hb).pt y ≃ₜ punct p P)
    (deck' : ∀ z, (h ((switch E hb).an y z)).val = d (h z).val)
    (θ : (n → ℚ) ≃ₗ[ℚ] (pair (glue E hb)).HB y ℚ 1)
    (η : (r → ℚ) ≃ₗ[ℚ] (pair (glue D ha)).HB s ℚ 1)
    (γ : Matrix r k ℚ) (col : ∀ w, w ∈ γ.mulVecLin.range ↔ forgetB s ℚ 1 (glue D ha) (η w) = 0)

include hd deck deck' col in
theorem open_bounds [Smooth X.π] (dim : ∀ x, X.π.rdim x = 1)
    (nod : Nodal p N) (sw : ∀ x ∈ N, SwapChart p d x)
    (two : TwoComponents p) (hv : V ∈ 𝓝 (0:ℂ)) (C : Corners p d P N)
    (C₀ : Corners p d P₀ N) (V₀ : Set ℂ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (B : C.Comparison V ε) (A : C₀.Comparison V₀ ε),
      A.S = B.S → ∀ (u : (m → ℚ) ≃ₗ[ℚ] minusSpace d e ε)
      (R : GL m ℚ) (I : GL m L₂),
      (∀ v, u ((R.val - 1) *ᵥ v) = B.logMinus e (u v)) → I.val = R.val.map ρ →
      ∀ (g₀ : (m → ℚ) → (r → ℚ) → Prop) (g₁ : (m → ℚ) → (n → ℚ) → Prop)
      (G : (m → L₂) → (n → L₂) → Prop) (j : Matrix m r L₂),
      (∀ v w, g₀ v w ↔ A.Rel (u v).val (moved D ha s g (η w))) →
      (∀ v w, g₁ v w ↔ B.Rel (u v).val (moved E hb y h (θ w))) →
      (∀ v w, G v w ↔ (v,w) ∈ spanGraph g₁) →
      (∀ v w, (v,w) ∈ spanGraph g₀ ↔ j *ᵥ w = v) →
      (∃ (z : (pair (glue D ha)).HB s ℚ 1) (w : (pair (glue E hb)).HB y ℚ 1),
        forgetB _ ℚ 1 (glue D ha) z = 0 ∧ forgetB _ ℚ 1 (glue E hb) w = 0 ∧ w ≠ 0 ∧
        B.Rel (B.S (moved D ha s (g.trans (unpunctured p empty)) z)) (moved E hb y h w)) →
      ∃ A' β, OpenData G (I⁻¹.val - 1) (j * γ.map ρ)
        (fun w => forgetB _ ℚ 1 (glue E hb) (θ w) = 0) A' β := by
  let l := g.trans (unpunctured p empty)
  have dl (z) : l ((switch D ha).an s z) = onLevel (U := {(0:ℂ)}) d e (l z) :=
    Subtype.ext (deck z)
  let j' := (moved E hb y h).comp θ.toLinearMap
  obtain ⟨inj,im⟩ := moved_spec E hb y h (C.switch hd e) (fun z => Subtype.ext (deck' z))
  have im' (x) : x ∈ Set.range j' ↔ C.tau hd e x = -x := by
    rw [← show x ∈ Set.range (moved E hb y h) ↔ C.tau hd e x = -x from im x]
    exact ⟨fun ⟨w,hw⟩ => ⟨θ w,hw⟩,fun ⟨w,hw⟩ =>
      ⟨θ.symm w,by rw [LinearMap.comp_apply,LinearEquiv.coe_coe,θ.apply_symm_apply];exact hw⟩⟩
  filter_upwards [graph_bounds D ha s l e dl dim nod hd sw two hv C] with ε bound
  intro B A sh u R I log inert g₀ g₁ G j eq₀ eq₁ read sp one
  obtain ⟨_,_,sub,var,ker⟩ := bound B
  have sq : (R.val - 1) * (R.val - 1) = 0 := by
    apply mulVec_injective
    funext v
    rw [← mulVec_mulVec,zero_mulVec,← u.injective.eq_iff,log,log,B.log_sq,map_zero]
  have res : I⁻¹.val - 1 = -((R.val - 1).map ρ) := by
    have hi : I = GeneralLinearGroup.map ρ R := Units.ext inert
    rw [hi,← map_inv]
    change R⁻¹.val.map ρ - 1 = _
    rw [inverse_nil sq]
    ext a b
    simp only [Matrix.map_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply,_root_.map_add,
      Matrix.one_apply]
    split <;> simp
  refine B.open_data hd e u j' (inj.comp θ.injective) im' eq₁ read log res η
    (specializeMinus D ha s l e dl B) (forgetB _ ℚ 1 (glue D ha)) j γ
    (fun v w => (eq₀ _ _).trans (joint_rel D ha s g empty e deck B A sh _ _))
    sp col sub var ker _ ?_
  obtain ⟨z,w,hz,hw,nw,q⟩ := one
  obtain ⟨x,rfl⟩ := θ.surjective w
  exact ⟨z,x,hz,hw,fun h => nw (h ▸ map_zero θ),q⟩

end JSP1045.Prym.Central
#print axioms JSP1045.Prym.Central.open_bounds
