import JSP1045.PrymActualSlice
import JSP1045.PrymNearGraphSwap
import JSP1045.PrymNearSpec
import OAI.NumberTheory.Transcendence.Geo.An.Separated

/-! Proper one-parameter degenerations for the actual branched cover.
The analytic inverse is prescribed near zero. Away from zero only continuity
is needed. -/
noncomputable section
set_option maxHeartbeats 200000
namespace JSP1045.Prym.WholeCover
open AlgebraicGeometry CategoryTheory Scheme
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi

variable {K J : Hall} {X : Scheme.{0}} {π : X ⟶ Sp K.A}
    {L : X.Line} {s h : X.Raw} {W : BranchSystem L s h π} {u : Pass J K}
    {C : FreeBase (hallChart J) W.ι} (F : WholeCover W u C)
    {b : (Sp (MvPolynomial C.ι J.E)).pt ℂ}

open Analytic Betti Filter Topology
open Near Set

structure SectionAt (y : C.forget.An b) where
  j : C(ℂ,C.forget.An b)
  center : j 0 = y
  left : ∀ᶠ z in 𝓝 y, j (axisTime C z) = z
  right : ∀ᶠ z in 𝓝 0, axisTime C (j z) = z

lemma section_at {y : C.forget.An b} (hy : axisTime C y = 0) : Nonempty (SectionAt (W := W) y) := by
  obtain ⟨j,h,l,r⟩ := time_inverse (axis_local y) hy
  exact ⟨j,h,l,r⟩

variable {y : C.forget.An b} (a : SectionAt (W := W) y)
abbrev disk := Graph (F.toAxis b) a.j
abbrev proj := projection (F.toAxis b) a.j
abbrev exchange := graphDeck a.j (F.deckAt b) (F.deck_axis (b := b))
def singular : Set (F.disk a) :=
  {z | z.val.2 = 0 ∧ ¬ IsUnit (F.q.rawMap s (F.D.p z.val.1.val.support))}

lemma clock_zero {x : F.disk a} (hx : x.1.2 = 0) : F.clock b x.1.1 = 0 := by
  rw [F.clock_eq,x.prop,hx]
  exact a.right.self_of_nhds

lemma proj_proper : IsProperMap (F.proj a) :=
  projection_proper _ _ (F.curve.π.isProperMap_an rfl)

variable [Smooth π] (hd : ∀ x, π.rdim x = 1)
include hd

lemma singular_finite : (F.singular a).Finite := by
  have fin := F.finite_nodes hd y.val
  let i : F.curve.π.An y.val → F.disk a := fun z =>
    ⟨(⟨z.val,by change (F.curve.π ≫ C.forget).pt z.val = b
                rw [pt.pt_comp,z.prop,y.prop]⟩,0),by
      change _ = a.j 0
      rw [a.center]
      exact Subtype.ext z.prop⟩
  apply (fin.image i).subset
  intro z hz
  have e : F.toAxis b z.1.1 = y := z.prop.trans ((congrArg a.j hz.1).trans a.center)
  refine ⟨⟨z.1.1.val,congrArg Subtype.val e⟩,hz.2,Subtype.ext (Prod.ext (Subtype.ext rfl) hz.1.symm)⟩

lemma exchange_chart (z : F.disk a) (hz : z ∈ F.singular a) :
    SwapChart (F.proj a) (F.exchange a) z :=
  graph_swap a.j (F.deckAt b) F.deck_axis (F.deck_invol b) (F.clock b) y
    (axisTime C) F.clock_eq (F.curve.π.continuous_an _) a.center a.left a.right z hz.1
    (F.actual_chart hd (F.clock_zero a hz.1) hz.2)

theorem nodal : Nodal (F.proj a) (F.singular a) := by
  refine ⟨F.proj_proper a,F.singular_finite a hd,?_,?_⟩
  · intro z hz h
    exact projection_move _ _ (F.move_axis (F.clock_zero a hz)
      (Classical.byContradiction fun hn => h ⟨hz,hn⟩))
  · intro z hz
    obtain ⟨e,he,ez,w⟩ := F.exchange_chart a hd z hz
    exact hasBall_of_product e he ez fun x hx => (w x hx).1

end JSP1045.Prym.WholeCover
#print axioms JSP1045.Prym.WholeCover.nodal
#print axioms JSP1045.Prym.WholeCover.exchange_chart
