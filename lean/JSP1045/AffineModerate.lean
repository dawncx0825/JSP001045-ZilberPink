import JSP1045.FiberReading

/-! For affine marked families the remaining one-sided growth tests
are pointwise bounds for individual algebraic forms. -/
noncomputable section
namespace JSP1045.PanelGrowth

open AlgebraicGeometry CategoryTheory Module Opposite SFT Set
open OAI.NumberTheory.Transcendence Geo Cell Betti Analytic
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Jacobi.GrowthData Coefficients
open scoped unitInterval

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into Geo.toForm
  LogFam.space LogFam.Map.space LogFam.spaceScalar dRforms
attribute [local implicit_reducible] SFT.baseChangeFunctor

variable {H : Hall} {X : SchFT H.A} {J : Type} [Fintype J]
    [Geo.Comparison] [Smooth X.π]
    {A : Type} [Finite A] {y : A → (base (Sp H.A) ⟶ X)}
    {a : ((NΓ H.A).obj (op X)).E 1}
    {b : ((NΓ H.A).obj (op (markObj (Sp H.A) A))).E (1-1)}
    {F : TotalSpace H X → J → ℝ} {R : TotalSpace H X × ℝ → Prop}
    {B : TotalSpace H (markObj (Sp H.A) A) → ℝ}

omit [Geo.Comparison] [Smooth X.π] in
lemma mark_total_sa (i : A) :
    SA univ (fun t : H.Pt => totalLift H (markObj (Sp H.A) A) t (markPt (H.seat t) A i)) :=
  section_sa (markIn (Sp H.A) i)

theorem pathBound_forms (z : closedN (markMap y) a b)
    (ha : FiberCost a F R) (hb : ValueCost b B) :
    PathBound y (classN (markMap y) 1 a b) := by
  intro i j V _ p sp cp
  let w (z : V × I) := totalLift H X z.1.val (p z.1 z.2)
  have sw : SA univ w := SA.subtype_iff.mpr sp
  have cw : Continuous w := cp.subtype_mk _
  obtain ⟨L,sL,hL⟩ := ha.localCost.path_bound sw (fun s => cw.comp
    (continuous_const.prodMk continuous_id))
  let T (i : A) (t : V) := B (totalLift H (markObj (Sp H.A) A) t.val
    (markPt (H.seat t.val) A i))
  have st (i) : SA univ (T i) := hb.1.comp ((mark_total_sa i).comp SA.self.val)
  let K (t : V) := max (L t) (max (T i t) (T j t))
  have sk : SA univ K := by unfold K; sadef
  obtain ⟨C,_,h⟩ := uniform_reading z ha hb (ha.sa.comp sw)
  refine ⟨fun t => C * K t ^ 2 + 2*K t, by sadef, fun t => ?_⟩
  exact h t t.val (markPt (H.seat t.val) A i) (markPt (H.seat t.val) A j) (p t) (K t)
    (fun _ => rfl) (fun r => ha.localCost.monotone (le_max_left _ _) (hL t r))
    ((le_max_left (T i t) _).trans (le_max_right _ _))
    ((le_max_right _ (T j t)).trans (le_max_right _ _))

def HasFiberCost (X : SchFT H.A) : Prop :=
  ∀ a : ((NΓ H.A).obj (op X)).E 1,
    ∃ (J : Type) (_ : Fintype J) (F : TotalSpace H X → J → ℝ) (R : TotalSpace H X × ℝ → Prop),
      FiberCost a F R

def HasValueCost (D : SchFT H.A) : Prop :=
  ∀ b : ((NΓ H.A).obj (op D)).E (1-1),
    ∃ B : TotalSpace H D → ℝ, ValueCost b B

theorem affine_moderate [IsAffine X.X] {n : Type} [Fintype n] [DecidableEq n]
    {W : Panel 2 H n} (q : Marking H n (Cell.pair (markMap y)) 1)
    (d : n → (Cell.pair (markMap y)).HN 1)
    (hp : ∀ s, FitsPeriod (X := Cell.pair (markMap y)) (i := 1) (H.seat (H.loc s))
      (q.b s) d (W.P s))
    (hv : W.Sound) (hi : W.BettiIntegral)
    (pc : ∀ t, PathConnectedSpace (X.pt (H.seat t))) (o : A)
    (hx : HasFiberCost (H := H) X) (hd : HasValueCost (H := H) (markObj (Sp H.A) A)) :
    Moderate W.P := by
  have := mark_affine (A := H.A) A
  intro S _ _ _ x cx sx k hk
  refine marked_moderate (W := W) (H := H) (y := y) q d hp hv hi pc o ?_ x cx sx k hk
  intro i
  obtain ⟨a,b,z,e⟩ := globalN (markMap y) (d i)
  obtain ⟨J,_,F,R,hF⟩ := hx a
  obtain ⟨B,hB⟩ := hd b
  rw [e]
  exact pathBound_forms z hF hB

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.affine_moderate
