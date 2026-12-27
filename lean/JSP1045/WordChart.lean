import JSP1045.WordCost
import OAI.NumberTheory.Transcendence.Geo.An.Smooth

/-! Uniform semialgebraic chart costs from an immersion in coordinates
that include the letters of a differential word. -/
noncomputable section
namespace JSP1045.PanelGrowth

open AlgebraicGeometry CategoryTheory Module Opposite SFT Set Filter _root_.Topology
open OAI.NumberTheory.Transcendence Geo Cell Betti Analytic Effective
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi.GrowthData

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into Geo.toForm
  LogFam.space LogFam.Map.space LogFam.spaceScalar dRforms
attribute [local implicit_reducible] SFT.baseChangeFunctor

variable {H : Hall} {X : SchFT H.A} {J : Type} [Fintype J]

def realCoord (F : TotalSpace H X → J → ℂ) (z : TotalSpace H X) (i : J × Bool) :=
  if i.2 then (F z i.1).re else (F z i.1).im

lemma realCoord_le (F : TotalSpace H X → J → ℂ) (x y) (j : J) :
    ‖F x j - F y j‖ ≤ ∑ i, |realCoord F x i - realCoord F y i| := by
  rw [Fintype.sum_prod_type]
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun a => ∑ b, |realCoord F x (a,b) - realCoord F y (a,b)|)
    (fun _ _ => by positivity) (Finset.mem_univ j))
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp [realCoord]

set_option maxHeartbeats 650000 in
theorem word_chart [Smooth X.π] (l : DWords Γ(X.X,⊤)) (h : l.Deg 1)
    (F : TotalSpace H X → J → ℂ) (c : Continuous F) (s : SA univ F)
    (hi : ∀ t, HolImmersion (F ∘ fiberPt t X))
    (hd : ∀ a ∈ l.flatMap Prod.snd, ∃ j, ∀ z, F z j = z.val.evalΓ a) :
    ∃ R, FiberCost (NForms.mk X l h) (realCoord F) R := by
  have cf : Continuous (realCoord F) := by
    refine continuous_pi fun ⟨a,k⟩ => ?_
    cases k
    · exact Complex.continuous_im.comp ((continuous_apply a).comp c)
    · exact Complex.continuous_re.comp ((continuous_apply a).comp c)
  have sf : SA univ (realCoord F) := by
    refine SA.pi fun ⟨a,k⟩ => ?_
    cases k
    · exact (SA.pi_iff.mp s a).im
    · exact (SA.pi_iff.mp s a).re
  let A := fun z => ∑ i, |realCoord F z i|
  let B := fun z : TotalSpace H X => wordSize l z.val.evalΓ * ((Fintype.card J : ℝ) * 2)
  have ca : Continuous A := continuous_finsetSum _ fun i _ => ((continuous_apply i).comp cf).abs
  have cb : Continuous B := (word_size_cont l).mul continuous_const
  have sa : SA univ A := SA.sum fun i _ => (SA.pi_iff.mp sf i).abs
  have sb : SA univ B := (word_size_sa l).mul (by sadef)
  refine ⟨fun v => A v.1 < v.2 ∧ B v.1 < v.2,cf,sf,⟨?_,?_,?_⟩,?_,?_⟩
  · exact ((sa.comp SA.self.fst).lt SA.self.snd).and ((sb.comp SA.self.fst).lt SA.self.snd)
  · exact fun h p => ⟨p.1.trans_le h,p.2.trans_le h⟩
  · intro x
    obtain ⟨r,hr⟩ := exists_gt (max (A x) (B x))
    exact ⟨r, (ca.continuousAt.eventually (gt_mem_nhds ((le_max_left _ _).trans_lt hr))).and
      (cb.continuousAt.eventually (gt_mem_nhds ((le_max_right _ _).trans_lt hr)))⟩
  · intro z K hk j
    exact (Finset.single_le_sum (f := fun i => |realCoord F z i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)).trans hk.1.le
  · intro t z K hk
    have : Smooth (X.baseChange (Sp.map t.toRingHom)).π :=
      MorphismProperty.of_isPullback (X.cart _).pb inferInstance
    obtain ⟨e,he⟩ := ((X.baseChange (Sp.map t.toRingHom)).π.smoothAt z.val.support).exists_anChart
      (x := z)
    obtain ⟨n,p,u,hu,huF,bd⟩ := minor_chart (hi t z) e he
    refine ⟨n,u,hu,?_,?_⟩
    · rw [fiber_word t l h (u.symm.smoothAt (u.map_source hu))]
      refine lt_of_le_of_lt (word_estimate l h _ _ (K := (Fintype.card J : ℝ) * 2) ?_) ?_
      · intro a ha
        obtain ⟨j,hj⟩ := hd a ha
        simp only [← hj]
        exact bd j
      · rw [u.left_inv hu]
        exact hk.2
    · intro a _ b _
      refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ∑ i,
        |(realCoord F ∘ fiberPt t X) b i - (realCoord F ∘ fiberPt t X) a i|)).mpr fun i => ?_
      rw [Pi.sub_apply,huF,huF]
      exact realCoord_le F _ _ _
end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.word_chart
