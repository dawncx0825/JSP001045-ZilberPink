import JSP1045.FrameMotion
import OAI.NumberTheory.Transcendence.Geo.SA.TopologyStep

/-! Semialgebraic majorants can be glued across a finite cover. No
openness, compatibility on overlaps or boundedness near the boundary
is required of the pieces. -/
noncomputable section
namespace JSP1045.PanelGrowth

open Set _root_.Topology Filter Matrix
open scoped unitInterval
open OAI.NumberTheory.Transcendence Geo
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi.GrowthData

variable {H : Hall} {F : H.Mark → ℝ} {A : Type} [Finite A]

def PieceBound (H : Hall) (V : Set H.Pt) (F : H.Mark → ℝ) : Prop :=
  ∃ g : V → ℝ, SA univ g ∧ (∀ t, 0 ≤ g t) ∧
    ∀ {S : Type} [SACoord S] [TopologicalSpace S] [SASpace univ S]
      (x : S → H.Mark), Continuous x → SA univ (H.loc ∘ x) →
      ∀ (h : ∀ t, H.loc (x t) ∈ V),
        ∃ C : ℝ, 0 ≤ C ∧ ∀ t, F (x t) ≤ C * g ⟨H.loc (x t),h t⟩

theorem PieceBound.join {V : A → Set H.Pt} (sv : ∀ a, SA univ (· ∈ V a))
    (cov : ∀ t, ∃ a, t ∈ V a) (h : ∀ a, PieceBound H (V a) F) : SemiBound H F := by
  classical
  let _ := Fintype.ofFinite A
  choose g sg ng hg using h
  let f (a) (t : H.Pt) := if e : t ∈ V a then g a ⟨t,e⟩ else 0
  have sf (a) : SA univ (f a) := (sv a).dite (sg a) (by sadef)
  have nf (a t) : 0 ≤ f a t := by
    unfold f
    split
    · exact ng _ _
    exact le_rfl
  refine ⟨fun t => ∑ a, f a t,SA.sum (fun i _ => sf i),
    fun t => Finset.sum_nonneg fun a _ => nf _ _,?_⟩
  intro S _ _ _ x cx sx
  let U (a) := (H.loc ∘ x) ⁻¹' V a
  have su (a) : SASpace univ (U a) := SASpace.subtype ((sv a).comp sx)
  choose C hc ec using fun a => hg a (fun z : U a => x z.val) (cx.comp continuous_subtype_val)
    (sx.comp SA.self.val) (fun z => z.prop)
  refine ⟨∑ a, C a,Finset.sum_nonneg fun a _ => hc a,fun t => ?_⟩
  obtain ⟨a,ha⟩ := cov (H.loc (x t))
  refine (ec a ⟨t,ha⟩).trans (mul_le_mul (Finset.single_le_sum (f := C) (fun i _ => hc i)
    (Finset.mem_univ a)) ?_ (ng a _) (Finset.sum_nonneg fun i _ => hc i))
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => f i (H.loc (x t)))
    (fun i _ => nf _ _) (Finset.mem_univ a))
  unfold f
  rw [dite_eq_left ha]

theorem finite_of_path {S : Type} [SACoord S] [TopologicalSpace S] [SASpace univ S]
    {Y : Type} [Nonempty Y] (f : S → Y)
    (h : ∀ q : C(I,S), f (q 0) = f (q 1)) : (range f).Finite := by
  have : SA.QE := @Effective.DNF.assemblyStepQE Effective.EffQE.assemblyStep
  have := SATopology.assemblyStep
  obtain ⟨n,V,hV⟩ := SATopology.exists_good_cover univ S
  classical
  let z (i : Fin n) := if w : (V i).Nonempty then f w.choose else Classical.arbitrary Y
  refine (Set.finite_range z).subset ?_
  rintro _ ⟨x,rfl⟩
  obtain ⟨i,hi⟩ := hV.cover x
  have w : (V i).Nonempty := ⟨x,hi⟩
  have := (hV.contractible i w).space
  let p := PathConnectedSpace.somePath (⟨w.choose,w.choose_spec⟩ : V i) ⟨x,hi⟩
  refine ⟨i,(dite_eq_left w).trans ?_⟩
  simpa only [ContinuousMap.coe_mk,p.source,p.target] using
    h ⟨fun t => (p t).val,continuous_subtype_val.comp p.continuous⟩

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.PieceBound.join
#print axioms JSP1045.PanelGrowth.finite_of_path
