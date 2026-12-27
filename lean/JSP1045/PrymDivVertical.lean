import JSP1045.PrymDivCartesian
import JSP1045.PrymDivMarkAction

/-! Every loop at fixed base lifts to the pulled-back punctured chart.
This preserves the entire vertical span, without restrictions on the
constants or any finite-index argument for the monodromy group. -/
noncomputable section
set_option maxHeartbeats 180000
namespace JSP1045.Prym
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems PeriodBounds.ReturnBounds
open OAI.AlgebraicGeometry.ZilberPink Jacobi FlagGeneration.CurveDetection Coefficients
open scoped unitInterval

variable {S T : Hall} {α : Type} [Fintype α]
    {B : FreeBase (hallChart S) α} {C : FreeBase (hallChart T) α}
    {f : Hom T S} {d : Hom C.Y.H B.Y.H} {a : Pass C.star.U.H B.star.U.H}

namespace FreeBase.Cartesian

variable (h : B.Cartesian f C d a)
include h

lemma on_point (y : C.star.U.Pt) :
    B.star.loc.pt (a.pt y) = d.pt (C.star.loc.pt y) :=
  congrArg (fun k => k.pt y) h.onOpen

lemma origin_eq (y : C.star.U.Pt) : f.pt (C.origin y) = B.origin (a.pt y) := by
  unfold origin
  rw [h.on_point]
  exact Sol.ext fun r => congrArg (C.star.loc.pt y) (RingHom.congr_fun h.square.square.comm r)

lemma plain_eq (y : C.star.U.Pt) : C.plain y =
    ((C.origin y,(B.plain (a.pt y)).1.2),(B.plain (a.pt y)).2) := by
  unfold plain
  rw [h.on_point]
  exact Prod.ext (Prod.ext rfl (congrArg (C.star.loc.pt y) h.time.symm))
    (funext fun i => congrArg (C.star.loc.pt y) (h.free i).symm)

lemma lift (x : T.Pt) (z : B.star.U.Pt) (e : f.pt x = B.origin z) :
    ∃ y : C.star.U.Pt, C.origin y = x ∧ a.pt y = z := by
  let w := B.star.loc.pt z
  obtain ⟨g,⟨gx,gw⟩,_⟩ := h.square.universal x.toRingHom w.toRingHom
    ⟨x.commutes,fun r => w.commutes r,congrArg Sol.toRingHom e⟩
  let t : C.Y.Pt := Sol.equivAlgHom.symm g
  have tw : d.pt t = w := Sol.ext (RingHom.congr_fun gw)
  have nx : w B.t ≠ 0 := (B.star.inlet.unit.map z).ne_zero
  have nt : t ∈ Set.range C.star.loc.pt := by
    rw [C.star.range_pt]
    exact (show t C.t = w B.t by rw [← h.time]; exact RingHom.congr_fun gw _).trans_ne nx
  obtain ⟨y,hy⟩ := nt
  refine ⟨y,?_,B.star.inj ?_⟩
  · unfold origin
    rw [hy]
    exact Sol.ext (RingHom.congr_fun gx)
  · rw [h.on_point,hy]
    exact tw

lemma lift_loop {y : C.star.U.Pt} {x : B.star.U.Pt}
    (e : a.pt y = x) (q : Path x x) (hq : FixedBase B.origin q) :
    ∃ r : Path y y, FixedBase C.origin r ∧
      (Path.Homotopic.Quotient.mk r).map a.pt ≍ Path.Homotopic.Quotient.mk q := by
  subst x
  choose r hr er using fun i : I => h.lift (C.origin y) (q i) ((h.origin_eq y).trans (hq i).symm)
  have ec : C.plain ∘ r = fun i : I =>
      ((C.origin y,(B.plain (q i)).1.2),(B.plain (q i)).2) := by
    funext i
    rw [Function.comp_apply,h.plain_eq,hr,er]
  have cp := B.plain_open.morph.continuous.comp q.continuous
  have cr : Continuous r := by
    apply C.plain_open.isOpenEmbedding.isEmbedding.continuous_iff.mpr
    rw [ec]
    exact (continuous_const.prodMk cp.fst.snd).prodMk cp.snd
  have aux (i) (hi : q i = a.pt y) : r i = y := by
    apply C.plain_open.imm.injective
    rw [h.plain_eq,h.plain_eq y,hr,er,hi]
  let g : Path y y := ⟨⟨r,cr⟩,aux 0 q.source,aux 1 q.target⟩
  refine ⟨g,hr,?_⟩
  have eq : g.map a.pt.continuous = q := Path.ext (funext er)
  rw [← Path.Homotopic.Quotient.mk_map,eq]

variable {k : Type} [DecidableEq k] [Fintype k] {V : ArithmeticSystem 2 B.star.U.H k}

theorem full (hv : FullVerticalSpan (B.x.comp B.star.loc) V) :
    FullVerticalSpan (C.x.comp C.star.loc) (V.pull a) := by
  intro y
  refine top_unique ((hv (a.lift y)).ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨q,hq,rfl⟩
  obtain ⟨r,hr,he⟩ := h.lift_loop (a.loc_lift y).symm q hq
  exact ⟨r,hr,congrArg (fun M : Matrix.GeneralLinearGroup k ℚ => M.val.map (algebraMap ℚ ℂ))
    (V.pull_betti a y y (.mk r) (.mk q) he)⟩

theorem rich (hv : FullVerticalSpan (B.x.comp B.star.loc) V) : Rich (V.pull a) :=
  rich_on (h.full hv C.star.U.H.zero)

end FreeBase.Cartesian

namespace MarkedSmoothing
open AlgebraicGeometry CategoryTheory SFT Betti Analytic
variable {X : SNC S.A} {J : Type} {z : J → (base (Sp S.A) ⟶ X.U)} {N : ℕ}
    (Z : MarkedSmoothing X z N) {k : Type} [DecidableEq k] [Fintype k]

theorem full_span (hd : ∀ x, X.U.π.rdim x = 1)
    (pc : PathConnectedSpace (X.U.pt (S.seat (S.loc S.zero))))
    (V : Coeff Z.C.star.U.H k)
    (hv : MinusAction Z.C.star.U.H Z.cov.curve Z.cov.flip V.toArithmeticSystem) :
    FullVerticalSpan (Z.C.x.comp Z.C.star.loc) (Z.coupled V).toArithmeticSystem := by
  let := Connectivity.assemblyStep
  let : StiffGeometry := @StiffGeometry.assemblyStep AnalyticMoves.assemblyStep StiffTopology.assemblyStep
  intro x
  obtain ⟨d,rep⟩ := hv Z.cov.stiff x
  exact Z.joint_span hd pc V x d rep

end MarkedSmoothing
end JSP1045.Prym
#print axioms JSP1045.Prym.FreeBase.Cartesian.full
#print axioms JSP1045.Prym.FreeBase.Cartesian.rich
#print axioms JSP1045.Prym.MarkedSmoothing.full_span
