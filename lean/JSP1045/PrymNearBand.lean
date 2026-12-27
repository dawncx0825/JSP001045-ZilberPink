import JSP1045.PrymNearExcise

/-! A nonzero fiber in a bidisk is an annulus. The same formula at
zero parametrizes one branch of the punctured central fiber. -/
noncomputable section
namespace JSP1045.Prym.Near.Corner
open Set Function Filter Topology Metric
open OAI.NumberTheory.Transcendence Betti MumfordTate.M

variable {X : Type} [TopologicalSpace X] {p : C(X,ℂ)} {d : C(X,X)} {x : X}
    (c : Corner p d x) (t : ℂ)

def band := {z : ℂ | ‖t‖ / c.R < ‖z‖ ∧ ‖z‖ < c.R}

lemma nz (w : c.band t) : w.val ≠ 0 :=
  norm_pos_iff.mp ((div_nonneg (norm_nonneg t) c.pos.le).trans_lt w.prop.1)

lemma div_bound (w : c.band t) : ‖t / w.val‖ < c.R := by
  rw [norm_div,div_lt_iff₀ (norm_pos_iff.mpr (c.nz t w)),mul_comm]
  exact (div_lt_iff₀ c.pos).mp w.prop.1

def uv : C(c.band t,ℂ × ℂ) :=
  ⟨fun w => (w.1,t/w.1),continuous_subtype_val.prodMk
    (continuous_const.div continuous_subtype_val (c.nz t))⟩

lemma uv_ball (w : c.band t) : c.uv t w ∈ ball 0 c.R := by
  rw [mem_ball_zero_iff,Prod.norm_def,max_lt_iff]
  exact ⟨w.prop.2,c.div_bound _ w⟩

def param : C(c.band t,X) :=
  ⟨fun w => c.e.symm (c.uv t w), c.e.symm.continuousOn.comp_continuous
    (c.uv t).continuous (fun w => c.room (c.uv_ball t w))⟩

lemma coord (w : c.band t) : c.e (c.param t w) = (w.val,t/w.val) :=
  c.e.right_inv (c.room (c.uv_ball t w))

lemma param_outer (w : c.band t) : c.param t w ∈ c.outer :=
  ⟨c.e.map_target (c.room (c.uv_ball t w)),show c.e (c.param t w) ∈ ball _ _
    by rw [c.coord]; exact c.uv_ball t w⟩

lemma over (w : c.band t) : p (c.param t w) = t := by
  rw [(c.chart _ (c.param_outer t w).1).1,c.coord]
  exact mul_div_cancel₀ _ (c.nz t w)

lemma embedding : IsEmbedding (c.param t) := by
  let f : c.band t → c.e.target := fun z => ⟨c.uv t z,c.room (c.uv_ball t z)⟩
  have e : IsEmbedding f :=
    IsEmbedding.of_comp ((c.uv t).continuous.subtype_mk _) continuous_subtype_val.fst .subtypeVal
  exact c.e.symm.isOpenEmbedding_restrict.isEmbedding.comp e

lemma reach {y : X} (hy : y ∈ c.outer) (e : p y = t) (ne : (c.e y).1 ≠ 0) :
    y ∈ range (c.param t) := by
  have eq : t/(c.e y).1 = (c.e y).2 := (div_eq_iff ne).mpr
    (e.symm.trans (((c.chart _ hy.1).1).trans (mul_comm ..)))
  have a : max ‖(c.e y).1‖ ‖(c.e y).2‖ < c.R := mem_ball_zero_iff.mp hy.2
  have b : ‖t‖ / c.R < ‖(c.e y).1‖ := by
    rw [div_lt_iff₀ c.pos,mul_comm,← div_lt_iff₀ (norm_pos_iff.mpr ne),← norm_div,eq]
    exact (max_lt_iff.mp a).2
  let z : c.band t := ⟨_,b,(max_lt_iff.mp a).1⟩
  refine ⟨z,c.e.injOn (c.param_outer _ z).1 hy.1 ?_⟩
  rw [c.coord]
  exact Prod.ext rfl eq

variable {Y : Set X}

def into (m : ∀ w, c.param t w ∈ Y) : C(c.band t,Y) :=
  ⟨fun w => ⟨_,m w⟩,(c.param t).continuous.subtype_mk _⟩

lemma range_into (m : ∀ w, c.param t w ∈ Y) (yp : ∀ y : Y, p y.val = t)
    (y : Y) : y ∈ range (c.into t m) ↔ y.val ∈ c.outer ∧ (c.e y.val).1 ≠ 0 := by
  constructor
  · rintro ⟨w,rfl⟩
    refine ⟨c.param_outer _ _,?_⟩
    change (c.e (c.param t w)).1 ≠ 0
    rw [c.coord]
    exact c.nz _ w
  · intro h
    obtain ⟨w,hw⟩ := c.reach t h.1 (yp y) h.2
    exact ⟨w,Subtype.ext hw⟩

lemma open_into (m : ∀ w, c.param t w ∈ Y) (yp : ∀ y : Y, p y.val = t) :
    IsOpenEmbedding (c.into t m) := by
  refine ⟨(IsEmbedding.of_comp_iff .subtypeVal).mp (c.embedding t),?_⟩
  apply isOpen_iff_mem_nhds.mpr
  intro y h
  obtain ⟨a,b⟩ := (c.range_into t m yp y).mp h
  have k : ContinuousAt (fun z : Y => (c.e z.val).1) y :=
    (c.e.continuousAt a.1).fst.comp continuousAt_subtype_val
  filter_upwards [(c.open_outer.preimage continuous_subtype_val).mem_nhds a,
    k.eventually_ne b] with z hz ne
  exact (c.range_into t m yp z).mpr ⟨hz,ne⟩

end JSP1045.Prym.Near.Corner
#print axioms JSP1045.Prym.Near.Corner.open_into
