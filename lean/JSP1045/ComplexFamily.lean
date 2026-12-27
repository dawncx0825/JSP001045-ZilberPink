import JSP1045.ConjugateChart
import JSP1045.DirectService

/-! Finiteness on one complex fibre. F can fix additional coefficients
algebraic over the selected transcendence basis t. -/
noncomputable section
namespace JSP1045
open Set Module Matrix Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
open OAI.AlgebraicGeometry.ZilberPink.Period
open OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
open OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.Direct
open OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

variable {T : Tile} {r n : ℕ} {J : FI} {X : AffineSystem (T.ipow r)}
variable {Y F : Set (T.Ext r J)} {P : Set (Set (T.Ext r J))}
variable {I : Type} [Fintype I]

theorem complex_fibre_finite
    (l : Bridges) (good : X.Good) (tate : X.HasTate) (base : X.base = T.base r)
    (fin : Native Finished X) (inp : T.IntInput n Y) (cy : ZC Y) (dy : Defined Y)
    (cf : ZC F) (cnt : P.Countable)
    (closed : ∀ W ∈ P, ZC W) (irr : ∀ W ∈ P, ZI W) (sub : ∀ W ∈ P, W ⊆ F ∩ Y)
    (anti : ∀ W ∈ P, ∀ U ∈ P, W ⊆ U → U ⊆ W)
    (conj : ∀ W ∈ P, ∀ σ : QGal, (qconj σ '' W ∩ F).Nonempty → qconj σ '' W ∈ P)
    (b : T.Ext r J →L[ℂ] (I → ℂ)) (ι : I → T.iext r J) (proj : ∀ y j, b y j = y (ι j))
    {t : I → ℂ} (gt : GenericPoint univ t) (fixed : ∀ y ∈ F, b y = t)
    (chart : ∀ W ∈ P, ∀ e j z, z ∈ spread W → T.fst z ∈ X.U j →
      ∀ σ : QGal, ∀ y ∈ qconj σ '' W, T.fst y ∈ X.U j →
      Nonempty (ConjugateChart (ask X J n e Y (spread W) j z) b (qconj σ '' W) y)) :
    P.Finite := by
  refine finite_of_spreads cf cnt closed irr (fun W h => (sub W h).trans inter_subset_left)
    anti conj (finite_of_rigidity l good tate base fin inp ?_ ?_)
  · rintro _ ⟨W,h,rfl⟩
    exact ⟨spread_min ((sub W h).trans inter_subset_right) cy dy,
      spread_irr (irr W h) (closed W h).zk,spread_closed,spread_defined⟩
  · rintro _ ⟨W,h,rfl⟩ e j z hz hj
    exact conjugate_rigid (irr W h) (closed W h) rfl b ι proj gt
      (fun y hy => fixed y (sub W h hy).1) good (chart W h e j z hz hj)

end JSP1045
