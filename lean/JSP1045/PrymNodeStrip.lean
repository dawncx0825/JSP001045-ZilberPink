import JSP1045.PrymNodeLoop
import JSP1045.PrymNearOnto

/-! Smooth charts off the double points, with the time variable
in the second position and the centre at zero. -/
noncomputable section
set_option maxHeartbeats 390000
namespace JSP1045.Prym.WholeCover
open AlgebraicGeometry CategoryTheory Scheme Function
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems Analytic
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Near Filter Topology

private lemma center_strip (r : ℂ) (v : ℂ × (Unit → ℂ)) :
    HolIsoAt (fun z : ℂ × (Unit → ℂ) => (z.2 () - r,z.1)) v := by
  refine ⟨(((regAt_apply ()).comp regAt_snd).sub regAt_const).prodMk regAt_fst,
    fun z => (z.2,fun _ => z.1+r),
    regAt_snd.prodMk (RegAt.pi fun _ => regAt_fst.add regAt_const),
    .of_forall ?_,.of_forall ?_⟩
  · intro w
    refine Prod.ext rfl ?_
    funext u
    exact sub_add_cancel _ _
  · intro w
    exact Prod.ext (add_sub_cancel_right _ _) rfl

variable {K J : Hall} {X : SchFT K.A} {L : X.X.Line} {s h : X.X.Raw}
    {W : BranchSystem L s h X.π} {u : Pass J K} {C : FreeBase (hallChart J) W.ι}
    (F : WholeCover W u C) {b : (Sp (MvPolynomial C.ι J.E)).pt ℂ}
    {y : C.forget.An b} (a : SectionAt (W := W) y)

lemma strip_dimension [Smooth X.π] (hd : ∀ x, X.π.rdim x = 1)
    {z : F.curve.X} (ht : C.t ∈ (F.curve.π z).asIdeal)
    (hs : IsUnit (F.q.rawMap s (F.D.p z))) : F.curve.π.rdim z = 1 := by
  have : IsNoetherianRing C.Y.A := Algebra.FiniteType.isNoetherianRing J.E _
  have : IsLocallyNoetherian F.Y := LocallyOfFiniteType.isLocallyNoetherian F.p
  have uh : IsUnit (F.disc (F.D.p z)) := (Node.unit_iff (F.time_zero ht)).mpr hs
  have et := F.D.universal.etale (z := z) F.reg uh (C.two_unit F.p _)
  change (F.D.p ≫ F.p).rdim z = 1
  erw [et.smoothAt.rdim_comp (F.p.smoothAt _),et.rdim,zero_add,Hom.rdim_baseChange F.pb,hd]

theorem strip_chart [Smooth X.π] (hd : ∀ x, X.π.rdim x = 1)
    (z : F.disk a) (hz : F.proj a z = 0) (ns : z ∉ F.singular a) :
    ∃ c : StripChart (F.proj a) z, HolAt c.lift 0 := by
  let x := z.val.1
  have hs : IsUnit (F.q.rawMap s (F.D.p x.val.support)) := by
    by_contra h
    exact ns ⟨hz,h⟩
  have ht := F.mem_zero (F.clock_zero a hz)
  obtain ⟨r,hr,ch⟩ := (F.off_node ht hs).exists_chart_raw
  let e : Unit ≃ Fin (F.curve.π.rdim x.val.support) :=
    Fintype.equivOfCardEq (by rw [F.strip_dimension hd ht hs];simp)
  let v := fun _ : Unit => r (e ())
  have c : F.curve.π.Chart x.val.support (fun i => v i x.val.support) := ch.reindex e
  have u := c.holIsoAt_anOver (x := x) v (fun _ => hr _) (show F.curve.π ≫ C.forget = F.pencil from rfl)
  have w := ((axis_local (F.toAxis b x)).prodMap
    (HolIsoAt.id (x := fun i => x.1.eval (v i)))).comp (x := x) (f := fun z => (F.toAxis b z,fun i => z.1.eval (v i))) u
  have f := (center_strip (x.1.eval (v ())) _).comp w
  apply Neck.strip (f.comp (x := z) (f := toSpace (F.toAxis b) a.j) (F.disk_hol a z hz))
  · exact Prod.ext (sub_self _) ((F.clock_eq x).symm.trans (F.clock_zero a hz))
  · exact (F.disk_clock a z hz).mono fun t e => e.symm.trans (F.clock_eq _)

end JSP1045.Prym.WholeCover
#print axioms JSP1045.Prym.WholeCover.strip_chart
