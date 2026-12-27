import JSP1045.PinkJacobiFinite
import OAI.AlgebraicGeometry.ZilberPink.AG.ZPi

/-! Decode all projective factors from a single tuple of affine ratios. -/
noncomputable section
namespace JSP1045.Jacobi
open OAI.NumberTheory.Transcendence Analytic Filter Topology Set
open OAI.AlgebraicGeometry.ZilberPink AG
open _root_.AlgebraicGeometry.PSpace

variable {X I J Y Z : Type} [TopologicalSpace X] [Plots X] [Var Y] [Var Z]
  {D : Reduction X} {d : ℕ}

structure Presentation (D : Reduction X) (f : X → Y) where
  idx : Type
  [finite : Finite idx]
  u : X → idx → ℂ
  w : X → ℝ
  control : ControlData D u w
  frames : Frames (weighted u w)
  nz : ∀ x, ∃ j, u x j ≠ 0
  read : ∀ j : idx, ∃ g : (idx → ℂ) → Y, Morph g ∧ ∀ x, u x j ≠ 0 →
    ∀ y : idx → ℂ, (∀ i, u x i = u x j * y i) → g y = f x

attribute [instance] Presentation.finite
namespace Presentation
variable {f : X → Y}

theorem dim (p : Presentation D f) (x₀ : X) (dm : ∀ x : X, HasDim x d) :
    dimZ (range f) ≤ d := by
  choose g mg e using p.read
  let U (j : p.idx) := patch (fun x (i : Option p.idx) => p.u x (i.getD j))
  have c : range f ⊆ ⋃ j ∈ (univ : Set p.idx), g j '' U j := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨j,hj⟩ := p.nz x
    let y := fun i => p.u x i / p.u x j
    have h (i) : p.u x i = p.u x j * y i := (mul_div_cancel₀ _ hj).symm
    exact mem_iUnion₂.mpr ⟨j,mem_univ _,y,⟨x,hj,h⟩,e j x hj y h⟩
  exact (dimZ_mono c).trans (dimZ_biUnion_le finite_univ fun j _ =>
    (dimZ_image_le (mg j) _).trans ((p.control.reindex (fun i : Option p.idx => i.getD j)).patch_dim
      (p.frames.reindex (fun i : Option p.idx => i.getD j)) x₀ dm))

def map (p : Presentation D f) {g : Y → Z} (m : Morph g) : Presentation D (g ∘ f) where
  idx := p.idx
  u := p.u
  w := p.w
  control := p.control
  frames := p.frames
  nz := p.nz
  read j := by
    obtain ⟨v,a,b⟩ := p.read j
    exact ⟨g ∘ v,m.comp a,fun x hx y e => congrArg g (b x hx y e)⟩

def cp [Fintype I] {a : X → CP I} {u : X → I → ℂ} {w : X → ℝ}
    (ctrl : ControlData D u w) (hf : ∀ x, HolAt a x) (rep : ∀ x, Rep (a x) (u x))
    (c : Continuous (fun x => ‖weighted u w x‖)) : Presentation D a where
  idx := I
  u := u
  w := w
  control := ctrl
  frames := frames_of_norm hf (fun x => CP.rep_smul (rep x)
    (Complex.ofReal_ne_zero.mpr (ctrl.pos x).ne')) c
  nz x := Function.ne_iff.mp (CP.rep_ne_zero (rep x))
  read j := by
    refine ⟨fun v => ofChart j (fun i => v i.val),(morph_ofChart j).comp
      (f := fun v : I → ℂ => fun i : {i // i ≠ j} => v i.val)
      (Morph.pi fun i => morph_apply i.val), fun x n y e => ?_⟩
    have k := (rep_inChart (rep x)).mpr n
    have eq : y = normVec j (a x) := funext fun i =>
      mul_left_cancel₀ n ((e i).symm.trans ((rep x).mul_normVec k i).symm)
    rw [eq]
    exact k.ofChart_normVec

end Presentation
end JSP1045.Jacobi
#print axioms JSP1045.Jacobi.Presentation.dim
#print axioms JSP1045.Jacobi.Presentation.cp
