import JSP1045.PrymNearCrossing
import JSP1045.PrymActualNodal

/-! Normal coordinates for the individual components, before passage
to a time section. The choice of sign is made by the root coordinate. -/
noncomputable section
set_option maxHeartbeats 350000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Scheme Function Set Filter Topology
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems Analytic
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Near

private lemma one_axis (x : ℂ) : HolIsoAt (fun z : ℂ => fun _ : Fin 1 => z) x := by
  refine ⟨regAt_pi.mpr (fun _ => regAt_id),fun w => w 0,regAt_apply _,.rfl,
    .of_forall fun w => funext fun i => congrArg w (Subsingleton.elim _ _)⟩

private lemma two_axes (v : Unit ⊕ Unit → ℂ) :
    HolIsoAt (fun w => (w (.inl ()),w (.inr ()))) v := by
  refine ⟨(regAt_apply _).prodMk (regAt_apply _),fun w => Node.cross w.1 w.2,
    regAt_pi.mpr ?_,.of_forall (fun _ => funext ?_),.rfl⟩
  · rintro (_ | _)
    · exact regAt_fst
    · exact regAt_snd
  · rintro (⟨⟩|⟨⟩) <;> rfl

private lemma axis_frame {X S : Scheme.{0}} {f : X ⟶ S} {s : S.pt ℂ} {d : X ⟶ X}
    {t y v : X.Raw} {x : f.An s}
    (n : NodeFrame f d t x.1.support) (g : X.Raw) (ug : IsUnit g)
    (ga : n.a = g * (y - v)) (gb : n.b = g * (-(y + v))) :
    BranchChart {z : f.An s | z.val.eval t = 0 ∧ z.val.eval y = z.val.eval v}
      {z | z.val.eval t = 0 ∧ z.val.eval y = -z.val.eval v} x := by
  let a (z : f.An s) := z.val.eval n.a
  let b (z : f.An s) := z.val.eval n.b
  have ch : f.Chart x.1.support (fun i => Node.cross n.a n.b i x.1.support) := by
    convert n.chart using 1
    funext i
    cases i <;> rfl
  have he := ch.holIsoAt_an (x := x) (Node.cross n.a n.b) (by
    rintro (_ | _)
    · exact n.ra
    · exact n.rb)
  have iso : HolIsoAt (fun z => (a z,b z)) x := (two_axes _).comp he
  refine ⟨fun z _ => a z,fun z _ => b z,
    ((one_axis (a x)).prodMap (one_axis (b x))).comp (f := fun z => (a z,b z)) (x := x) iso,?_⟩
  have ct : ContinuousAt (fun z : f.An s => z.val.eval n.c) x :=
    (pt.continuousAt_eval n.rc).comp continuousAt_subtype_val
  filter_upwards [ct.eventually_ne ((x.val.eval_ne_zero_iff _).mpr n.uc)] with z hz
  have nz : z.val.eval g ≠ 0 := (ug.map z.val.eval).ne_zero
  have zero (h : a z = 0 ∨ b z = 0) : z.val.eval t = 0 := by
    have h' : z.val.eval n.a * z.val.eval n.b = 0 := mul_eq_zero.mpr h
    rw [← map_mul,n.eqn,map_mul] at h'
    exact (mul_eq_zero.mp h').resolve_right hz
  have aa : a z = 0 ↔ z.val.eval y = z.val.eval v := by
    simp [a,ga,nz,sub_eq_zero]
  have bb : b z = 0 ↔ z.val.eval y = -z.val.eval v := by
    unfold b
    rw [gb,map_mul,map_neg,map_add,mul_eq_zero,or_iff_right nz,neg_eq_zero,← eq_neg_iff_add_eq_zero]
  exact ⟨⟨fun h => funext fun _ => aa.mpr h.2,fun h =>
    ⟨zero (.inl (congrFun h 0)),aa.mp (congrFun h 0)⟩⟩,
    ⟨fun h => funext fun _ => bb.mpr h.2,fun h =>
    ⟨zero (.inr (congrFun h 0)),bb.mp (congrFun h 0)⟩⟩⟩

namespace WholeCover
variable {K J : Hall} {X : Scheme.{0}} {π : X ⟶ Sp K.A}
    {L : X.Line} {s h : X.Raw} {W : BranchSystem L s h π} {u : Pass J K}
    {C : FreeBase (hallChart J) W.ι} (F : WholeCover W u C)
    {b : (Sp (MvPolynomial C.ι J.E)).pt ℂ}

def firstSheet (b : (Sp (MvPolynomial C.ι J.E)).pt ℂ) : Set (F.pencil.An b) :=
  {z | F.clock b z = 0 ∧ z.val.eval F.D.y = z.val.eval (F.D.p.rawMap (F.q.rawMap s))}

def secondSheet (b : (Sp (MvPolynomial C.ι J.E)).pt ℂ) : Set (F.pencil.An b) :=
  {z | F.clock b z = 0 ∧ z.val.eval F.D.y = -z.val.eval (F.D.p.rawMap (F.q.rawMap s))}

variable [Smooth π] (hd : ∀ x, π.rdim x = 1)
include hd

lemma sheet_axes {x : F.pencil.An b} (e : F.clock b x = 0)
    (n : ¬ IsUnit (F.q.rawMap s (F.D.p x.1.support))) :
    BranchChart (F.firstSheet b) (F.secondSheet b) x := by
  obtain ⟨r,g,ug,ga,gb⟩ := F.framed hd (F.mem_zero e) n
  exact axis_frame (x := x) r g ug ga gb

lemma sheet_smooth {x : F.pencil.An b} (e : F.clock b x = 0)
    (n : IsUnit (F.q.rawMap s (F.D.p x.1.support))) :
    SmoothTime (F.clock b) x := by
  have noeth : IsLocallyNoetherian F.Y := by
    have : IsNoetherianRing C.Y.A := Algebra.FiniteType.isNoetherianRing J.E _
    exact LocallyOfFiniteType.isLocallyNoetherian F.p
  have uh : IsUnit (F.disc (F.D.p x.val.support)) :=
    (Node.unit_iff (F.time_zero (F.mem_zero e))).mpr n
  have et := F.D.universal.etale (z := x.val.support) F.reg uh (C.two_unit F.p _)
  have dim : F.curve.π.rdim x.val.support = 1 := by
    change (F.D.p ≫ F.p).rdim x.val.support = 1
    erw [et.smoothAt.rdim_comp (F.p.smoothAt _),et.rdim,
      Scheme.Hom.rdim_baseChange F.pb,hd,zero_add]
  have ex := (F.off_node (F.mem_zero e) n).exists_anOverChart
    (x := x) (ρ := C.forget) (π := F.pencil) rfl
  rw [dim] at ex
  obtain ⟨k,hk,h⟩ := ex
  have hs : HolIsoAt (fun z => (F.toAxis b z,(k z).2)) x :=
    (k.holIsoAt hk).congr (.of_forall fun y => Prod.ext (h y) rfl)
  have f := (one_axis _).comp (axis_local (F.toAxis b x))
  refine ⟨fun z => (k z).2,?_⟩
  have g := (f.prodMap (HolIsoAt.id (x := (k x).2))).comp
    (f := fun z => (F.toAxis b z,(k z).2)) (x := x) hs
  exact g.congr (.of_forall fun z => Prod.ext (funext fun _ => (F.clock_eq z).symm) rfl)

end WholeCover
end JSP1045.Prym
#print axioms JSP1045.Prym.WholeCover.sheet_axes
#print axioms JSP1045.Prym.WholeCover.sheet_smooth
