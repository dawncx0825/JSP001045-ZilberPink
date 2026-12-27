import JSP1045.PrymNearWindow

/-! A disjoint system of relative windows cuts out a path family
admitting local transport in the path direction on one common tube. -/
noncomputable section
namespace JSP1045.Prym.Near
open Set Filter Topology Metric Function
open OAI.NumberTheory.Transcendence Betti MumfordTate.M
open scoped unitInterval

variable {X S B : Type} [TopologicalSpace X] [TopologicalSpace S] [TopologicalSpace B]
    {a : S → B} {t : S → ℂ} {p : X → S} {d : X → X} {J : Ribbon a t}

structure Windows (p : X → S) (d : X → X) (J : Ribbon a t) where
  ι : Type
  fin : Finite ι
  x : ι → X
  w : ∀ i, Window p d J (x i)
  sep : Pairwise (fun i k => Disjoint (w i).c.e.source (w k).c.e.source)

namespace Windows
variable (W : Windows p d J)

def holes := ⋃ i, (W.w i).inner
def A := (W.holes ×ˢ ball (0 : ℂ) J.δ)ᶜ
abbrev Z := J.slab p W.A
abbrev r := J.r p W.A
abbrev b := J.b p W.A
abbrev loc := J.base p W.A

lemma closed : IsClosed W.A :=
  ((isOpen_iUnion (fun i => (W.w i).open_inner)).prod isOpen_ball).isClosed_compl

lemma criterion (i) {y} (h : y ∈ (W.w i).c.e.source) :
    y ∈ W.holes ↔ y ∈ (W.w i).inner := by
  refine ⟨fun m => ?_,fun m => mem_iUnion.mpr ⟨i,m⟩⟩
  obtain ⟨k,hk⟩ := mem_iUnion.mp m
  by_cases e : i = k
  · exact e.symm ▸ hk
  exact False.elim (disjoint_left.mp (W.sep e) h hk.1)

lemma local_rule (i) {z : W.Z} (m : W.loc z ∈ (W.w i).c.e.source) :
    ∀ᶠ y in 𝓝 (W.loc z,(0 : ℂ)),
      y ∈ W.A ↔ ((W.w i).c.e y.1).2 ∈ (ball 0 ((W.w i).R/2))ᶜ := by
  filter_upwards [(W.w i).open_condition m (Ribbon.axis_eq z)] with y hy
  change (¬ (y.1 ∈ W.holes ∧ y.2 ∈ ball 0 J.δ)) ↔ _
  rw [W.criterion i hy.1,and_iff_left (mem_ball_zero_iff.mpr hy.2.2)]
  change (¬ (_ ∧ _ ∧ _)) ↔ ¬ _
  rw [and_iff_right hy.1,and_iff_right hy.2.1]

variable [T2Space X]
lemma cover (z : W.Z) :
    (W.loc z,W.r z) ∈ interior W.A ∨ ∃ i, W.loc z ∈ (W.w i).c.e.source := by
  have := W.fin
  by_cases n : W.loc z ∈ ⋃ i, (W.w i).rim
  · obtain ⟨i,hi⟩ := mem_iUnion.mp n
    exact .inr ⟨i,(W.w i).rim_source hi⟩
  have o := (isClosed_iUnion_of_finite fun i => (W.w i).compact_rim.isClosed).isOpen_compl
  left
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [(continuous_fst.tendsto (W.loc z,W.r z)) (o.mem_nhds n)] with y hy
  exact fun m => hy ((iUnion_mono fun i => (W.w i).inner_rim) m.1)

def GoodAt (p : X → S) (a : S → B) (t : S → ℂ) (d : X → X) :=
  ∀ x, t (p x) = 0 → CanMove p ∅ x ∨ Nonempty (RelativeChart (a ∘ p) (t ∘ p) d x)

theorem motion [T2Space S] (hp : IsProperMap p) (good : GoodAt p a t d) :
    ∃ V ∈ 𝓝 (0 : ℂ), IsClosed V ∧ Motion W.r W.b V := by
  apply motion_of_proper (J.proper p W.A hp W.closed)
  intro z zero
  rcases W.cover z with int|⟨i,m⟩
  · have ht : t (p (W.loc z)) = 0 := (Ribbon.time_eq z
      (by rw [show J.r p W.A z = 0 from zero,norm_zero];exact J.pos)).trans zero
    rcases good _ ht with sm | source
    · exact Ribbon.slides_interior int sm
    let c := Classical.choice source
    apply Ribbon.slides_chart hp.continuous c c.mem zero Set.univ
    rw [← zero]
    filter_upwards [mem_interior_iff_mem_nhds.mp int] with y hy
    exact iff_of_true hy (mem_univ _)
  exact Ribbon.slides_chart hp.continuous (W.w i).c m zero _ (W.local_rule i m)

end Windows
end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.Windows.motion
