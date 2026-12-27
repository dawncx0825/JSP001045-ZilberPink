import JSP1045.MotionCost
import JSP1045.PathGrowth

/-! Removing interior blowups of semialgebraic majorants by short
continuations in the base, with the homotopy lifting property. -/
noncomputable section
namespace JSP1045.PanelGrowth

open Set _root_.Topology Filter Matrix
open scoped unitInterval
open OAI.NumberTheory.Transcendence Geo
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink.Coefficients
open OAI.AlgebraicGeometry.ZilberPink.PurePeriod
open OAI.AlgebraicGeometry.ZilberPink.Jacobi.GrowthData

variable {H : Hall} {J : Type} [Fintype J]

def SemiBound (H : Hall) (F : H.Mark → ℝ) : Prop :=
  ∃ g : H.Pt → ℝ, SA univ g ∧ (∀ x, 0 ≤ g x) ∧
    ∀ {S : Type} [SACoord S] [TopologicalSpace S] [SASpace univ S]
      (x : S → H.Mark), Continuous x → SA univ (H.loc ∘ x) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t, F (x t) ≤ C * g (H.loc (x t))

structure Motion (H : Hall) (F : H.Mark → ℝ) (f : H.Pt → J → ℝ) (K : H.Pt → ℝ) : Prop where
  cont : Continuous F
  nonneg (s) : 0 ≤ F s
  sf : SA univ f
  cf : Continuous f
  sk : SA univ K
  hk (y) : 0 < K y
  local_bound (y : H.Pt) (s) : (∀ j, |f (H.loc s) j - f y j| ≤ 1) →
    LocalMotion F (f ∘ H.loc) s (K y)

variable {F : H.Mark → ℝ} {f : H.Pt → J → ℝ} {K : H.Pt → ℝ}
    {g : H.Pt → ℝ} {C : ℝ}
    {S : Type} [SACoord S] [TopologicalSpace S] [SASpace univ S]
    {x : S → H.Mark}

local notation "T" => H.Pt × H.Pt × ℝ

set_option maxHeartbeats 650000 in
private theorem Motion.along [SASpace univ H.Pt] (m : Motion H F f K)
    (cx : Continuous x) (sx : SA univ (H.loc ∘ x))
    (h : ∀ {S : Type} [SACoord S] [TopologicalSpace S] [SASpace univ S]
      (x : S → H.Mark), Continuous x → SA univ (H.loc ∘ x) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t, F (x t) ≤ C * g (H.loc (x t)))
    {P : Set T} (sp : SA univ (· ∈ P))
    (p : ∀ z : P, Path z.val.1 z.val.2.1)
    (cp : Continuous (fun z : P × I => p z.1 z.2))
    (bound : ∀ z, 0 < z.val.2.2 ∧
          (∀ t j, |f (p z t) j - f z.val.2.1 j| ≤ z.val.2.2) ∧
          Variation (f ∘ p z) (C * z.val.2.2)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t y r, (H.loc (x t),y,r) ∈ P → r ≤ 1 →
      K y * (C*r) ≤ 1/2 → F (x t) ≤ B * g y := by
  let d : S × H.Pt × ℝ → T := fun z => (H.loc (x z.1),z.2)
  have sd : SA univ d := (sx.comp SA.self.fst).prod_mk SA.self.snd
  have cd : Continuous d := ((H.loc.continuous.comp cx).comp continuous_fst).prodMk continuous_snd
  let U := d ⁻¹' P
  have : SASpace univ U := SASpace.subtype (sp.comp sd)
  let a : U → P := P.restrictPreimage d
  have ca : Continuous a := (cd.comp continuous_subtype_val).subtype_mk _
  let q : C(I × U,H.Pt) := ⟨fun z => p (a z.2) z.1,
    cp.comp ((ca.comp continuous_snd).prodMk continuous_fst)⟩
  let w : C(U,H.Mark) := ⟨fun z => x z.val.1,cx.comp continuous_subtype_val.fst⟩
  have e (z) : q (0,z) = H.loc (w z) := (p (a z)).source
  let L := H.covering.liftHomotopy q w e
  have hl (t z) : H.loc (L (t,z)) = p (a z) t :=
    congrFun (H.covering.liftHomotopy_lifts q w e) (t,z)
  have hl1 (z) : H.loc (L (1,z)) = z.val.2.1 := (hl _ _).trans (p (a z)).target
  have hsa : SA univ (fun z => H.loc (L (1,z))) :=
    SA.self.val.snd.fst.congr fun z => (hl1 z).symm
  obtain ⟨B,hB,hb⟩ := h (fun z => L (1,z)) (by fun_prop) hsa
  refine ⟨2*B,by positivity,fun t y r hr r1 small => ?_⟩
  let z : U := ⟨(t,y,r),hr⟩
  let v : I → H.Mark := fun u => L (u,z)
  have ev : v 0 = x t := H.covering.liftHomotopy_zero q w e z
  have eq : (f ∘ H.loc) ∘ v = f ∘ p (a z) := funext fun u => congrArg f (hl u z)
  have a1 := bound (a z)
  have est := motion_cost m.cont m.nonneg (show Continuous v by unfold v; fun_prop)
    (m.hk y).le small (f := f ∘ H.loc) (by rw [eq]; exact a1.2.2)
    (fun u => m.local_bound y (v u) (fun j => by
      unfold v; rw [hl]; exact (a1.2.1 u j).trans r1))
  rw [ev] at est
  rw [mul_assoc]
  have hy := hb z
  rw [hl1] at hy
  exact est.trans (mul_le_mul_of_nonneg_left hy (by norm_num))

set_option maxHeartbeats 680000 in
theorem Motion.bound (m : Motion H F f K) (h : SemiBound H F)
    (cx : Continuous x) (sx : SemialgebraicMark x) {b : Growth S} (hb : b.marks x) :
    b.Bound (F ∘ x) := by
  have : SASpace univ H.Pt := SASpace.of_embedding (bar_sa H) (bar_emb H).isEmbedding
  obtain ⟨g,sg,ng,w⟩ := h
  obtain ⟨A,_,P,sp,near,C,cC,p⟩ := short_arcs m.sf m.cf
  choose path cp bd using p
  choose B hB h using fun i => m.along cx (air_iff.mpr sx) w (sp i) (path i) (cp i) (bd i)
  obtain ⟨L,hL⟩ := (finite_range B).bddAbove
  let R := fun z : H.Pt × ℝ => ∃ y r, (∃ i, (z.1,y,r) ∈ P i) ∧ r ≤ 1 ∧
    K y * (C*r) ≤ 1/2 ∧ g y ≤ z.2
  have cr : LocalCost R := by
    refine ⟨?_,?_,fun y => ?_⟩
    · have sk := m.sk
      unfold R
      sadef
    · rintro a u v e ⟨y,r,i,hr,k,hg⟩
      exact ⟨y,r,i,hr,k,hg.trans e⟩
    · have ky := m.hk y
      let r := min 1 ((1/2) / (K y * C))
      have hr : 0 < r := by unfold r; positivity
      have sm : K y * (C*r) ≤ 1/2 := by
        rw [← mul_assoc,mul_comm]
        exact (le_div_iff₀ (by positivity : 0 < K y * C)).mp (min_le_right _ _)
      exact ⟨g y,(near y r hr).mono fun _ h => ⟨y,r,h,min_le_left _ _,sm,le_rfl⟩⟩
  obtain ⟨n,hn⟩ := cr.global (pressure_sa H) (pressure_two H) (pressure_compact H)
  have hx := mild (H := H) (p := H.loc ∘ x) (b := b.base)
    (air_iff.mpr sx) (fun i => (hb i).soft)
  apply Growth.bound_iff_soft.mpr
  refine ((Soft.const L).mul (hx.press.pow n)).of_le (.of_forall fun t => ?_)
  obtain ⟨y,r,⟨i,hi⟩,hr,k,hg⟩ := hn (H.loc (x t))
  have cl := hL (mem_range_self i)
  have l0 := (hB i).trans cl
  simp only [Function.comp_apply,Real.norm_of_nonneg (m.nonneg _)]
  exact (h i t y r hi hr k).trans (mul_le_mul cl hg (ng y) l0)

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.Motion.bound
