import JSP1045.PieceBound
import JSP1045.TubeBound

/-! A semialgebraic estimate on a dense set controls any function
whose local variations satisfy the differential motion bound. -/
noncomputable section
namespace JSP1045.PanelGrowth

open Set _root_.Topology Filter Matrix
open scoped unitInterval
open OAI.NumberTheory.Transcendence Geo
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi.GrowthData

variable {H : Hall} {J : Type} [Fintype J]

lemma Variation.reverse {w : I → J → ℝ} {a : ℝ} (h : Variation w a) :
    Variation (w ∘ unitInterval.symm) a := by
  intro n t ht
  let u (i : ℕ) := unitInterval.symm (t (n-i))
  have hu : Monotone u := by
    intro i j hij
    change 1 - (t (n-i) : ℝ) ≤ 1 - (t (n-j) : ℝ)
    exact sub_le_sub_left (show (t (n-j) : ℝ) ≤ (t (n-i) : ℝ) from ht (Nat.sub_le_sub_left hij n)) _
  refine le_trans ?_ (h n u hu)
  rw [← Finset.sum_range_reflect (fun i => ∑ j, |w (u (i+1)) j - w (u i) j|)]
  refine Finset.sum_le_sum fun i hi => ?_
  have := Finset.mem_range.mp hi
  simp only [u,show n - (n-1-i+1) = i by omega,show n - (n-1-i) = i+1 by omega,
    Function.comp_apply]
  exact Finset.sum_le_sum fun j _ => (abs_sub_comm _ _).le

variable {F : H.Mark → ℝ} {f : H.Pt → J → ℝ} {K : H.Pt → ℝ}
    {V : Set H.Pt} {g : V → ℝ} {C : ℝ}
    {S : Type} [SACoord S] [TopologicalSpace S] [SASpace univ S]
    {x : S → H.Mark}

local notation "T" => H.Pt × H.Pt × ℝ

set_option maxHeartbeats 650000 in
private theorem Motion.from_dense_piece [SASpace univ V] (m : Motion H F f K)
    (cx : Continuous x) (sx : SA univ (H.loc ∘ x))
    (h : ∀ {S : Type} [SACoord S] [TopologicalSpace S] [SASpace univ S]
      (x : S → H.Mark), Continuous x → SA univ (H.loc ∘ x) →
      ∀ (h : ∀ t, H.loc (x t) ∈ V),
        ∃ C : ℝ, 0 ≤ C ∧ ∀ t, F (x t) ≤ C * g ⟨H.loc (x t),h t⟩)
    {P : Set T} (sp : SA univ (· ∈ P))
    (p : ∀ z : P, Path z.val.1 z.val.2.1)
    (cp : Continuous (fun z : P × I => p z.1 z.2))
    (bound : ∀ z, 0 < z.val.2.2 ∧
          (∀ t j, |f (p z t) j - f z.val.2.1 j| ≤ z.val.2.2) ∧
          Variation (f ∘ p z) (C * z.val.2.2)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t (y : V) r, (y.val,H.loc (x t),r) ∈ P → r ≤ 1 →
      K (H.loc (x t)) * (C*r) ≤ 1/2 → F (x t) ≤ B * g y := by
  let d : S × V × ℝ → T := fun z => (z.2.1.val,H.loc (x z.1),z.2.2)
  have sd : SA univ d := SA.self.snd.fst.val.prod_mk ((sx.comp SA.self.fst).prod_mk SA.self.snd.snd)
  have cd : Continuous d :=
    continuous_snd.fst.subtype_val.prodMk (((H.loc.continuous.comp cx).comp continuous_fst).prodMk
      continuous_snd.snd)
  let U := d ⁻¹' P
  have : SASpace univ U := SASpace.subtype (sp.comp sd)
  let a : U → P := P.restrictPreimage d
  have ca : Continuous a := (cd.comp continuous_subtype_val).subtype_mk _
  let q : C(I × U,H.Pt) := ⟨fun z => (p (a z.2)).symm z.1,
    cp.comp ((ca.comp continuous_snd).prodMk (unitInterval.continuous_symm.comp continuous_fst))⟩
  let w : C(U,H.Mark) := ⟨fun z => x z.val.1,cx.comp continuous_subtype_val.fst⟩
  have e (z) : q (0,z) = H.loc (w z) := (p (a z)).symm.source
  let L := H.covering.liftHomotopy q w e
  have hl (t z) : H.loc (L (t,z)) = (p (a z)).symm t :=
    congrFun (H.covering.liftHomotopy_lifts q w e) (t,z)
  have hl1 (z) : H.loc (L (1,z)) = z.val.2.1.val := (hl _ _).trans (p (a z)).symm.target
  have hsa : SA univ (fun z => H.loc (L (1,z))) :=
    SA.self.val.snd.fst.val.congr fun z => (hl1 z).symm
  obtain ⟨B,hB,hb⟩ := h (fun z => L (1,z)) (by fun_prop) hsa
    (fun z => (hl1 z).symm ▸ z.val.2.1.prop)
  refine ⟨2*B,by positivity,fun t y r hr r1 small => ?_⟩
  let z : U := ⟨(t,y,r),hr⟩
  let v : I → H.Mark := fun u => L (u,z)
  have ev : v 0 = x t := H.covering.liftHomotopy_zero q w e z
  have eq : (f ∘ H.loc) ∘ v = (f ∘ p (a z)) ∘ unitInterval.symm :=
    funext fun u => congrArg f (hl u z)
  have a1 := bound (a z)
  have est := motion_cost m.cont m.nonneg (show Continuous v by unfold v; fun_prop)
    (m.hk _).le small (f := f ∘ H.loc) (by rw [eq]; exact a1.2.2.reverse)
    (fun u => m.local_bound _ (v u) (fun j => by
      unfold v; rw [hl]; exact (a1.2.1 (unitInterval.symm u) j).trans r1))
  rw [ev] at est
  rw [mul_assoc]
  have hy : F (v 1) ≤ B * g y := (hb z).trans (le_of_eq
    (congrArg (fun t => B * g t) (Subtype.ext (hl1 z))))
  exact est.trans (mul_le_mul_of_nonneg_left hy (by norm_num))


set_option maxHeartbeats 650000 in
theorem Motion.of_dense (m : Motion H F f K)
    (sv : SA univ (· ∈ V)) (dv : Dense V) (h : PieceBound H V F) : SemiBound H F := by
  have : SASpace univ H.Pt := SASpace.of_embedding (bar_sa H) (bar_emb H).isEmbedding
  have : SASpace univ V := SASpace.subtype sv
  obtain ⟨g,sg,ng,hg⟩ := h
  obtain ⟨A,_,P,sp,near,C,cC,p⟩ := short_arcs m.sf m.cf
  choose path cp bd using p
  let R := fun z : H.Pt × ℝ => ∃ (y : V) (r : ℝ), (∃ i, (y.val,z.1,r) ∈ P i) ∧ r ≤ 1 ∧
    K z.1 * (C*r) ≤ 1/2 ∧ g y ≤ z.2
  have sr : SA univ R := by
    have sk := m.sk
    unfold R
    sadef
  have er (x : H.Pt) : ∃ k, R (x,k) := by
    have kx := m.hk x
    let r := min 1 ((1/2) / (K x * C))
    have hr : 0 < r := by unfold r; positivity
    have sm : K x * (C*r) ≤ 1/2 := by
      rw [← mul_assoc,mul_comm]
      exact (le_div_iff₀ (by positivity : 0 < K x * C)).mp (min_le_right _ _)
    obtain ⟨y,hp,hy⟩ := (mem_closure_iff_nhdsWithin_neBot.mp (dv x)).nonempty_of_mem
      (inter_mem_nhdsWithin V (near x r hr))
    exact ⟨g ⟨y,hp⟩,⟨y,hp⟩,r,hy,min_le_left _ _,sm,le_rfl⟩
  obtain ⟨M,sM,hM⟩ := sa_bound sr er (by
    rintro a u v h ⟨y,r,i,hr,k,l⟩
    exact ⟨y,r,i,hr,k,l.trans h⟩)
  refine ⟨M,sM,fun x => ?_,?_⟩
  · obtain ⟨y,-,-,-,-,hy⟩ := hM x
    exact (ng _).trans hy
  intro S _ _ _ x cx sx
  choose B hB est using fun i => m.from_dense_piece cx sx hg (sp i) (path i) (cp i) (bd i)
  obtain ⟨L,hL⟩ := (finite_range B).bddAbove
  refine ⟨max L 0,le_max_right _ _,fun t => ?_⟩
  obtain ⟨y,r,⟨i,hi⟩,hr,k,l⟩ := hM (H.loc (x t))
  exact (est i t y r hi hr k).trans
    (mul_le_mul ((hL (mem_range_self i)).trans (le_max_left _ _)) l (ng y) (le_max_right _ _))

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.Motion.of_dense
