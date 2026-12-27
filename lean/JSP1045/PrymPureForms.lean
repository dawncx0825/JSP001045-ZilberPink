import JSP1045.FiberCosts
import JSP1045.PrymPureValue

/-! Measuring absolute periods on an affine scheme by the integral of
a single global algebraic form along each loop. -/
noncomputable section
set_option maxHeartbeats 66000
namespace JSP1045.PanelGrowth

open AlgebraicGeometry CategoryTheory Module Opposite SFT Set
open OAI.NumberTheory.Transcendence Geo Cell Betti Analytic Cx
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi.GrowthData
open scoped unitInterval

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into Geo.toForm
  LogFam.space LogFam.Map.space LogFam.spaceScalar dRforms
attribute [local implicit_reducible] SFT.baseChangeFunctor

variable {H : Hall} {X : SchFT H.A} {J : Type} [Fintype J]

local notation "bc" t:arg => Sp.map (Sol.toRingHom t)
local notation "iC" => RingHom.id ℂ
variable {a : ((NΓ H.A).obj (op X)).E 1}

variable [Smooth X.π] [Geo.Comparison]
    {F : TotalSpace H X → J → ℝ} {R : TotalSpace H X × ℝ → Prop}

theorem uniform_loop {T : Type} [SACoord T] {f : T × I → J → ℝ} (sf : SA univ f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u (k : Type) [Field k] (Y : SchFT k) [Smooth Y.π]
        (s : k →+* ℂ) {x : Y.pt (Sp.pt s)} (p : Path x x)
        (coord : Y.pt (Sp.pt s) → J → ℝ), Continuous coord →
        (∀ t, coord (p t) = f (u,t)) →
        ∀ a : ((NΓ k).obj (op Y)).E 1, ((NΓ k).obj (op Y)).Cycle a →
          ∀ K : ℝ, (∀ t j, |f (u,t) j| ≤ K) →
          (∀ t, ChartBound coord (asForm s a) K (p t)) →
          ‖loopValue p (singleB (Sp.pt s) ℂ 1 Y ((Cell.single Y).period s 1
            (Y.formsD 1 (((NΓ k).obj (op Y)).cl a))))‖ ≤ K * (C * K) := by
  obtain ⟨C,hC,h⟩ := uniform_pathEval sf
  refine ⟨C,hC,?_⟩
  intro u k _ Y _ s x p coord cc he a ha K hk chart
  obtain ⟨c,hc,eq,ec⟩ := exists_integral_rep (asForm_closed s ha)
    (restrictSmooth_period_formsD s ha)
  rw [← eq,loopValue_cl _ hc]
  obtain ⟨_,_,_,hb,_⟩ := chart 0
  exact h u _ p coord cc he c hc K K hk ((norm_nonneg _).trans hb.le)
    (local_chart_bound hc ec chart)

theorem loop_maj (ha : ((NΓ H.A).obj (op X)).Cycle a) (cost : FiberCost a F R)
    {V : Set H.Pt} (x : ∀ t : V, X.pt (H.seat t.val)) (p : ∀ t, Path (x t) (x t))
    (sp : SA univ (fun z : V × I => (p z.1 z.2).val))
    (cp : Continuous (fun z : V × I => (p z.1 z.2).val)) :
    Maj (fun t : V => loopValue (p t) (rawN X t.val.toRingHom 1 (singleClass a))) := by
  let w (z : V × I) := totalLift H X z.1.val (p z.1 z.2)
  have sw : SA univ w := SA.subtype_iff.mpr sp
  have cw : Continuous w := cp.subtype_mk _
  obtain ⟨L,sL,hL⟩ := cost.localCost.path_bound sw (fun s => cw.comp
    (continuous_const.prodMk continuous_id))
  obtain ⟨C,_,h⟩ := uniform_loop (cost.sa.comp sw)
  refine ⟨fun t => L t * (C * L t), by sadef, fun t => ?_⟩
  let d := X.cart (bc t.val)
  let Y := X.baseChange (bc t.val)
  have : Smooth Y.π := MorphismProperty.of_isPullback d.pb inferInstance
  obtain ⟨y,q,eq,hq⟩ := single_value (RingHom.id_comp t.val.toRingHom) d ha (p t)
  have peq (r) : fiberPt t.val X (q r) = w (t,r) :=
    congrArg (totalLift H X t.val) (eq r)
  let α := fiberForm t.val a
  have hc : ((NΓ ℂ).obj (op Y)).Cycle α :=
    ha.map (Along.pullObj (NΓbase t.val.toRingHom) d.hom d.over)
  change ‖loopValue (p t) (rawN X t.val.toRingHom 1 (singleClass a))‖ ≤ L t * (C * L t)
  refine (congrArg norm hq.symm).le.trans ?_
  exact h t ℂ Y iC q (F ∘ fiberPt t.val X) (cost.cont.comp (fiberPt_cont _ _))
    (fun r => congrArg F (peq r)) α hc (L t)
    (fun r => cost.coord _ _ (hL t r))
    (fun r => cost.chart t.val (q r) (L t) (by rw [peq]; exact hL t r))

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.loop_maj
