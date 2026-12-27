import JSP1045.FiberCosts

/-! Uniform bounds for readings in terms of chart and endpoint costs. -/
noncomputable section
namespace JSP1045.PanelGrowth

open AlgebraicGeometry CategoryTheory Module Opposite SFT Set
open OAI.NumberTheory.Transcendence Geo Cell Betti Analytic
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi.GrowthData
open scoped unitInterval

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into Geo.toForm
  LogFam.space LogFam.Map.space LogFam.spaceScalar dRforms
attribute [local implicit_reducible] SFT.baseChangeFunctor

variable {H : Hall} {X D : SchFT H.A} {J : Type} [Fintype J]
    [Geo.Comparison] [Smooth X.π] [Smooth D.π]
    {T : Type} [SACoord T] {f : D ⟶ X}
    {a : ((NΓ H.A).obj (op X)).E 1} {b : ((NΓ H.A).obj (op D)).E (1-1)}
    {F : TotalSpace H X → J → ℝ} {R : TotalSpace H X × ℝ → Prop} {B : TotalSpace H D → ℝ}

local notation "bc" t:arg => Sp.map (Sol.toRingHom t)
local instance smooth_spread (t : H.Pt) : Smooth (X.baseChange (bc t)).π :=
  MorphismProperty.of_isPullback (X.cart _).pb inferInstance

theorem uniform_reading (z : closedN f a b) (ha : FiberCost a F R) (hb : ValueCost b B)
    {w : T × I → J → ℝ} (sw : SA univ w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : T) (t : H.Pt) (x y : D.pt (H.seat t))
      (p : Path (f.an _ x) (f.an _ y)) (K : ℝ),
      (∀ r, F (totalLift H X t (p r)) = w (u,r)) →
      (∀ r, R (totalLift H X t (p r),K)) →
      B (totalLift H D t x) ≤ K → B (totalLift H D t y) ≤ K →
      ‖reading f t p ((Cell.pair f).periodN t.toRingHom 1 (classN f 1 a b))‖ ≤ C*K^2 + 2*K := by
  obtain ⟨C,hC,h⟩ := uniform_periods sw
  refine ⟨C,hC,?_⟩
  intro u t x y p K e hr hx hy
  let c := D.cart (bc t)
  let d := X.cart (bc t)
  let g := f.baseChange (bc t)
  have hc : c.Comm d g f := comm_baseChange f (bc t)
  have z' : PairFormCycle g (fiberForm t a) (fiberForm t b) := (specialize_pair c d hc z).1
  obtain ⟨x',y',q,ex,ey,eq,hq⟩ := classN_value (RingHom.id_comp t.toRingHom) c d hc p z
  have xeq : fiberPt t D x' = totalLift H D t x := congrArg (totalLift H D t) ex
  have yeq : fiberPt t D y' = totalLift H D t y := congrArg (totalLift H D t) ey
  have peq (r) : fiberPt t X (q r) = totalLift H X t (p r) := congrArg (totalLift H X t) (eq r)
  refine (congrArg norm hq.symm).le.trans ?_
  refine h u ℂ _ _ g (RingHom.id ℂ) q (F ∘ fiberPt t X)
    (ha.cont.comp (fiberPt_cont t X)) (fun r => (congrArg F (peq r)).trans (e r))
    _ _ z' K (fun r j => ?_) ?_ ?_ (fun r => ?_)
  · rw [← e r]; exact ha.coord _ _ (hr r) j
  · exact (hb.2 t x').trans (xeq.symm ▸ hx)
  · exact (hb.2 t y').trans (yeq.symm ▸ hy)
  · exact ha.chart t (q r) K (by rw [peq]; exact hr r)

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.uniform_reading
