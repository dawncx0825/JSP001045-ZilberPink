import JSP1045.PrymNodeStrip
import JSP1045.PrymNearWholeChart

/-! Relative coordinates at a smooth point before choosing any disk. -/
noncomputable section
set_option maxHeartbeats 340000
namespace JSP1045.Prym.WholeCover
open AlgebraicGeometry CategoryTheory Scheme Function
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems Analytic
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Near Filter Topology

private lemma reorder {A : Type} [TopologicalSpace A] [Plots A]
    (r : ℂ) (v : (A × ℂ) × (Unit → ℂ)) :
    HolIsoAt (fun z : (A × ℂ) × (Unit → ℂ) => (z.1.1,z.2 () - r,z.1.2)) v := by
  refine ⟨regAt_fst.fst.prodMk ((((regAt_apply ()).comp regAt_snd).sub regAt_const).prodMk
    regAt_fst.snd),fun z => ((z.1,z.2.2),fun _ => z.2.1 + r),
    (regAt_fst.prodMk regAt_snd.snd).prodMk (RegAt.pi fun _ => regAt_snd.fst.add regAt_const),
    .of_forall ?_,.of_forall ?_⟩
  · intro w
    refine Prod.ext rfl ?_
    funext u
    exact sub_add_cancel _ _
  · intro w
    exact Prod.ext rfl (Prod.ext (add_sub_cancel_right _ _) rfl)

variable {K J : Hall} {X : SchFT K.A} {L : X.X.Line} {s h : X.X.Raw}
    {W : BranchSystem L s h X.π} {u : Pass J K} {C : FreeBase (hallChart J) W.ι}
    (F : WholeCover W u C)

def totalTime : C(F.curve.X.pt ℂ,ℂ) :=
  ⟨Near.time C ∘ F.curve.π.pt,
    (continuous_iff_continuousAt.mpr fun _ => (axis_time C _).holAt.snd.continuousAt).comp
      F.curve.π.continuous_pt⟩

def totalFlip : C(F.curve.X.pt ℂ,F.curve.X.pt ℂ) := ⟨F.flip.hom.pt,F.flip.hom.continuous_pt⟩

theorem smooth_total [Smooth X.π] (hd : ∀ x, X.π.rdim x = 1)
    (x : F.curve.X.pt ℂ) (hz : F.totalTime x = 0) (ns : ¬ F.nodalPoint x) :
    ∃ e : F.curve.X.pt ℂ → ℂ × ℂ, e x = 0 ∧ (∀ z, (e z).2 = F.totalTime z) ∧
      HolIsoAt (fun z => (C.forget.pt (F.curve.π.pt z), e z)) x := by
  have ht := F.node_time hz
  have hs : IsUnit (F.q.rawMap s (F.D.p x.support)) := not_not.mp ns
  obtain ⟨r,hr,ch⟩ := (F.off_node ht hs).exists_chart_raw
  let e : Unit ≃ Fin (F.curve.π.rdim x.support) :=
    Fintype.equivOfCardEq (by rw [F.strip_dimension (X := X) hd ht hs];simp)
  let v := fun _ : Unit => r (e ())
  have c : F.curve.π.Chart x.support (fun i => v i x.support) := ch.reindex e
  have j := c.holIsoAt_pt (x := x) v (fun _ => hr _)
  let g := fun z : F.curve.X.pt ℂ => (F.curve.π.pt z,fun i => z.eval (v i))
  have w := ((axis_time C (F.curve.π.pt x)).prodMap
    (HolIsoAt.id (x := fun i => x.eval (v i)))).comp (x := x) (f := g) j
  refine ⟨fun z => (z.eval (v ()) - x.eval (v ()),F.totalTime z),
    Prod.ext (sub_self _) hz,fun _ => rfl,?_⟩
  exact (reorder (x.eval (v ())) _).comp w

end JSP1045.Prym.WholeCover
#print axioms JSP1045.Prym.WholeCover.smooth_total
