import JSP1045.FixedRigidity
import JSP1045.QuotientVertical
import JSP1045.RelativeMotion

/-! A criterion for relative charts. The base, semiabelian group and
projection may all vary. The projection is fixed inside a single fibre. -/
noncomputable section
namespace JSP1045
open AlgebraicGeometry Set Module Matrix Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Groups OAI.NumberTheory.Transcendence.GeometricPeriods
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
open OAI.AlgebraicGeometry.ZilberPink.Period
open OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.Direct
open OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]

structure FibreChart (q : Question) (b : q.Space →L[ℂ] B) (z : q.Space) where
  split : SplitAt b q.Z z
  G : AGp (Sp ℂ)
  d : G.SemiData
  V : Set q.Space
  lc : Fact (ZLC V)
  j : q.Space → Points d
  emb : letI := lc; Imm (V.domRestrict j)
  sm : letI := lc; Smooth (model V).π
  Y : Set (Points d)
  W : Set (Points d)
  W₀ : Set q.Space
  point : z ∈ W₀
  sub : W₀ ⊆ q.Z
  fixed : ∀ y ∈ W₀, b y = b z
  inside : W₀ ⊆ V
  closed : ZC W₀
  irr : ZI W₀
  dim : dimZ W₀ + finrank ℂ B ≤ dimZ q.Z
  hull : zcl (j '' W₀) = W
  cy : ZC Y
  maxi : Maximal (Atypical (torsionCoset d) Y) W
  around : ∀ᶠ y in 𝓝 z, y ∈ q.Y → b y = b z → y ∈ V ∧ j y ∈ Y
  u : q.X.H.Mark → LieG G
  cont : ContinuousOn u (q.X.H.loc ⁻¹' (q.X.coords ⁻¹' (q.T.fst '' V)))
  proj : ∀ y ∈ V ∩ q.sector, expG d (u (q.mark y)) = j y
  A : Matrix (Option (BettiFrame.Index G)) q.X.n ℂ
  surj : Function.Surjective A.mulVecLin
  compat : ∀ y ∈ V ∩ q.sector, (q.X.V.fiber (q.mark y)).IsHom
      ((BettiFrame.data d).homology.markedMHS (u (q.mark y))) A

variable {q : Question} {b : q.Space →L[ℂ] B} {z : q.Space}
variable {ι : Type} [Fintype ι] {U : Set (ι → ℂ)} {a : ι → ℂ} {f : (ι → ℂ) → q.Space}
variable {N : Subgroup (GL q.X.n ℂ)}

theorem FibreChart.test (C : FibreChart q b z) (good : q.X.Good)
    (ho : IsOpen U) (ha : a ∈ U) (hf : AnalyticAt ℂ f a)
    (fy : f '' U ⊆ q.Y) (sect : MapsTo f U q.sector) (ez : f a = z)
    (lift : ∀ S ∈ 𝓝 a, f '' S ∈ 𝓝[q.Z] z)
    (reg : Function.Surjective (fderiv ℂ (b ∘ f) a))
    (hm : ∀ t ∈ U, (q.X.V.fiber (q.mark (f t))).mt ≤ N)
    (gain : dimZ q.Z + orbitRank (tangent N) (q.X.V.fiber (q.mark z)).F ≤
      finrank ℂ (fderiv ℂ f a).range + mtRank (q.X.V.fiber (q.mark z))) :
    (∀ᶠ t in 𝓝 a, b (f t) = b z → f t ∈ q.Z) ∧
    orbitRank (tangent N) (q.X.V.fiber (q.mark z)).F ≤ mtRank (q.X.V.fiber (q.mark z)) := by
  subst z
  let _ := C.lc
  have near : ∀ᶠ t in 𝓝 a, b (f t) = b (f a) → f t ∈ C.V ∧ C.j (f t) ∈ C.Y := by
    filter_upwards [ho.eventually_mem ha,hf.continuousAt.eventually C.around] with t ht h
    exact h (fy (mem_image_of_mem f ht))
  have hw : expG C.d (C.u (q.mark (f a))) ∈ C.W := by
    rw [C.proj _ ⟨C.inside C.point,sect ha⟩,← C.hull]
    exact subset_zcl (mem_image_of_mem _ C.point)
  have h := quotient_vertical_leaf C.d (u := fun t => C.u (q.mark (f t)))
    (M := fun t => q.X.V.fiber (q.mark (f t))) C.emb C.sm C.closed C.irr C.inside C.hull
    hf ((b.analyticAt _).comp hf) reg C.point C.fixed
    (fun S hS => nhdsWithin_mono _ C.sub (lift S hS)) (by
      intro r hr er lev
      have ht : Tendsto r (𝓝 a) (𝓝 a) := by simpa only [er] using hr.continuousAt.tendsto
      have fv : ∀ᶠ y in 𝓝 a, f (r y) ∈ C.V :=
        ((ht.eventually near).and lev).mono fun _ h => (h.1 h.2).1
      have fs := (ht.eventually (ho.eventually_mem ha)).mono fun _ h => sect h
      have ct : Continuous (q.T.fst (r := q.r) (J := q.J)) :=
        continuous_pi fun _ => continuous_apply _
      exact BettiFrame.sector_log_analytic C.d good q.j C.emb.morph ct C.cont
        ((show AnalyticAt ℂ f (r a) by rw [er];exact hf).comp hr) fv fs
        ((fv.and fs).mono fun _ h => C.proj _ h)) (by
      filter_upwards [near,ho.eventually_mem ha] with t h ht e
      have mem : f t ∈ C.V ∩ q.sector := ⟨(h e).1,sect ht⟩
      exact ⟨(h e).1,(h e).2,C.proj _ mem,hm t ht,C.compat _ mem⟩)
    hw (hm a ha) C.surj (C.compat _ ⟨C.inside C.point,sect ha⟩) C.cy C.maxi
    ((Nat.add_le_add_right C.dim _).trans gain)
  exact ⟨h.1.mono fun _ e he => C.sub (e he),h.2⟩

end JSP1045
