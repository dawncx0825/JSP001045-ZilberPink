import JSP1045.PrymLoopUniform
import JSP1045.PrymVanRemoval
import JSP1045.PrymLoopVaryParts

/-! Choose the sheet of a local cap and the complementary exterior arcs.
The latter can represent any prescribed relative homotopy class. -/
noncomputable section
set_option maxHeartbeats 210000
namespace JSP1045.Prym.Near.Vary
open Filter _root_.Topology Set
open OAI.NumberTheory.Transcendence Analytic Betti Curves
open Path.Homotopic.Quotient
open scoped unitInterval

variable {Y X : Type} [TopologicalSpace X] [TopologicalSpace Y]

lemma orient {d : C(X,X)} (A : Set X) (h : IsClosed A)
    (f : C(I,X)) (hf : ∀ t, f t ∈ A ∨ d (f t) ∈ A)
    (he : f 0 ∈ A) (hd : d (f 0) = f 0)
    (dj : ∀ t : I, t ≠ 0 → f t ∈ A → d (f t) ∈ A → False) :
    (∀ t, f t ∈ A) ∨ (∀ t, d (f t) ∈ A) := by
  have c : IsPreconnected (Ioi (0 : I)) := isPreconnected_Ioi
  have se : Ioi (0 : I) ∩ (f ⁻¹' A ∩ (d.comp f) ⁻¹' A) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro t ⟨p,x,y⟩
    exact dj t (ne_of_gt p) x y
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp c _ _
    (h.preimage f.continuous) (h.preimage (d.comp f).continuous) (fun t _ => hf t) se with l|r
  · left
    intro t
    rcases (show 0 ≤ t from bot_le).eq_or_lt with e|e
    · rwa [← e]
    exact l e
  · right
    intro t
    rcases (show 0 ≤ t from bot_le).eq_or_lt with e|e
    · rwa [← e,hd]
    exact r e

lemma lift_arc {a b : Y} (φ : C(Y,X)) (emb : IsEmbedding φ)
    (f : C(I,X)) (start : f 0 = φ a) (stop : f 1 = φ b)
    (image : ∀ i, f i ∈ range φ) :
    ∃ γ : Path a b, ∀ i, φ (γ i) = f i := by
  choose g hg using image
  have gc : Continuous g := emb.continuous_iff.mpr (by rw [show φ ∘ g = ⇑f from funext hg];exact f.continuous)
  exact ⟨⟨⟨g,gc⟩,emb.injective ((hg 0).trans start),emb.injective ((hg 1).trans stop)⟩,hg⟩

variable [Plots Y] [CManifold Y]
    {x y : Y} {U V : Set Y}

theorem route_in (hu : HolLarge U) (ou : IsOpen U) (a b : U)
    (α : πpath x (subVal U a)) (β : πpath y (subVal U b)) (γ : πpath x y) :
    ∃ p : πpath a b, (α.trans (p.map (subVal U))).trans β.symm = γ := by
  obtain ⟨p,e⟩ := Vanishing.large_paths hu ou a b ((α.symm.trans γ).trans β)
  refine ⟨p,?_⟩
  dsimp only at e
  rw [e,← trans_assoc,← trans_assoc,trans_symm,refl_trans,trans_assoc,trans_symm,trans_refl]

theorem route_two [PathConnectedSpace Y]
    (hu : HolLarge U) (ou : IsOpen U) (hv : HolLarge V) (ov : IsOpen V)
    (a : U) (b : V)
    (α : πpath x (subVal U a)) (β : πpath y (subVal V b)) (γ : πpath x y) :
    ∃ (z : Y) (u : z ∈ U) (v : z ∈ V)
      (p : πpath a (⟨z,u⟩ : U)) (q : πpath (⟨z,v⟩ : V) b),
      (α.trans (p.map (subVal U))).trans ((q.map (subVal V)).trans β.symm) = γ := by
  obtain ⟨z,u,v⟩ := hv.dense.inter_open_nonempty _ ou ⟨a.val,a.prop⟩
  let t := mk (PathConnectedSpace.somePath z b.val)
  obtain ⟨q,qe⟩ := Vanishing.large_paths hv ov ⟨z,v⟩ b t
  obtain ⟨p,pe⟩ := Vanishing.large_paths hu ou a ⟨z,u⟩
    (((α.symm.trans γ).trans β).trans t.symm)
  refine ⟨z,u,v,p,q,?_⟩
  dsimp only at pe qe
  erw [pe,qe,← trans_assoc α,← trans_assoc α,← trans_assoc α,trans_symm,refl_trans,
    trans_assoc,trans_assoc,← trans_assoc t.symm, symm_trans,refl_trans,trans_symm,trans_refl]

end JSP1045.Prym.Near.Vary
#print axioms JSP1045.Prym.Near.Vary.orient
#print axioms JSP1045.Prym.Near.Vary.route_two

end

noncomputable section
set_option maxHeartbeats 220000
namespace JSP1045.Prym.Near.Vary
open Filter _root_.Topology Set Metric
open scoped unitInterval

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B] {p : C(X,ℂ)}
  {base : X → B} {q : ℂ × I → B} {x y : X} {U : Set X}

structure MovingSection (p : C(X,ℂ)) (base : X → B) (q : ℂ × I → B) (x : X) where
  run : ℝ × I → X
  origin : ∀ h, run (0,h) = x
  good : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ h, ContinuousAt run (ε,h) ∧
    p (run (ε,h)) = (ε:ℂ)^2 ∧ base (run (ε,h)) = q ((ε:ℂ)^2,h)

lemma MovingSection.near (a : MovingSection p base q x) (V : Set X) (h : V ∈ 𝓝 x) :
    ∀ᶠ ε in 𝓝 (0:ℝ), ∀ i, a.run (ε,i) ∈ V := by
  apply uniformly
  intro i
  apply (a.good.self_of_nhds i).1.preimage_mem_nhds
  rw [a.origin]
  exact h

namespace StripChart
variable (T : StripChart p base q x)

def movingSection : MovingSection p base q x where
  run z := T.lift z.2 (0,(z.1:ℂ)^2)
  origin i := by simp only [Complex.ofReal_zero,zero_pow (by decide : (2:ℕ) ≠ 0)];exact T.center i
  good := by
    have t : Tendsto (fun ε : ℝ => ((0:ℂ),(ε:ℂ)^2)) (𝓝 0) (𝓝 0) := by
      exact (show Continuous (fun ε : ℝ => ((0:ℂ),(ε:ℂ)^2)) by fun_prop).tendsto' _ _ (by simp)
    filter_upwards [t.eventually T.uniformCont,
      t.eventually (uniformly (P := fun z h => p (T.lift h z) = z.2) T.time),
      t.eventually (uniformly (P := fun z h => base (T.lift h z) = q (z.2,h)) T.project)]
      with ε c a b
    intro h
    let F (z : ℝ × I) := (((0:ℂ),(z.1:ℂ)^2),z.2)
    have ct : Continuous F := by unfold F;fun_prop
    exact ⟨ContinuousAt.comp' (f := F) (g := fun z : (ℂ × ℂ) × I => T.lift z.2 z.1)
      (x := (ε,h)) (c h) ct.continuousAt,a h,b h⟩

lemma box (hq : ∀ i, q (0,i) = q (0,0)) (o : IsOpen U) (u : x ∈ U) :
    ∀ᶠ z in 𝓝 (0 : ℂ × ℂ), ∀ h,
      ContinuousAt (fun a : (ℂ × ℂ) × I => T.lift a.2 a.1) (z,h) ∧
      p (T.lift h z) = z.2 ∧ base (T.lift h z) = q (z.2,h) ∧
      T.lift h z ∈ U ∧ (z.2 = 0 → T.lift h z = T.lift 0 z) := by
  filter_upwards [T.uniformCont,uniformly (P := fun z h => p (T.lift h z) = z.2) T.time,
    uniformly (P := fun z h => base (T.lift h z) = q (z.2,h)) T.project,
    T.near U (o.mem_nhds u), T.zero_same hq] with z c t b m fix
  intro i
  exact ⟨c i,t i,b i,m i,fun h => fix i ((t i).trans h) (by rw [b i,h])⟩

def Works (R : ℝ) (U : Set X) : Prop :=
  ∀ z : ℂ × ℂ, ‖z‖ < R → ∀ h,
      ContinuousAt (fun a : (ℂ × ℂ) × I => T.lift a.2 a.1) (z,h) ∧
      p (T.lift h z) = z.2 ∧ base (T.lift h z) = q (z.2,h) ∧
      T.lift h z ∈ U ∧ (z.2 = 0 → T.lift h z = T.lift 0 z)

def chartRegion (R : ℝ) : Set X :=
  interior {y | ContinuousAt T.inv y ∧ ‖T.inv y‖ < R ∧
    ∀ i, base y = q (p y,i) → T.lift i (T.inv y) = y}

lemma region_mem {R : ℝ} (h : 0 < R) : T.chartRegion R ∈ 𝓝 x := by
  apply isOpen_interior.mem_nhds
  apply mem_interior_iff_mem_nhds.mpr
  have cl := T.back.self_of_nhds.preimage_mem_nhds
    (show ball (0:ℂ × ℂ) R ∈ 𝓝 (T.inv x) by rw [T.inv_center]; exact ball_mem_nhds _ h)
  filter_upwards [T.back,cl,T.uniformRight] with y b a c
  exact ⟨b,mem_ball_zero_iff.mp a,c⟩

def coord (a : MovingSection p base q y) (z : ℝ × I) := (T.inv (a.run z)).1

lemma coord_ok {R : ℝ} (good : T.Works R U) (h : y ∈ T.chartRegion R)
    (a : MovingSection p base q y) :
    ∀ᶠ ε in 𝓝 (0:ℝ), ∀ i, ContinuousAt (T.coord a) (ε,i) ∧
      ‖T.coord a (ε,i)‖ < R ∧ T.lift i (T.coord a (ε,i),(ε:ℂ)^2) = a.run (ε,i) := by
  filter_upwards [a.good,a.near _ (show T.chartRegion R ∈ 𝓝 y from isOpen_interior.mem_nhds h)]
    with ε t u
  intro i
  obtain ⟨b,bnd,l⟩ := interior_subset (u i)
  obtain ⟨c,tm,pr⟩ := t i
  have e := l i (pr.trans (congrArg (fun z => q (z,i)) tm.symm))
  have eq := (good _ bnd i).2.1
  rw [e,tm] at eq
  refine ⟨(b.comp c).fst,lt_of_le_of_lt (norm_fst_le _) bnd,?_⟩
  unfold coord
  rw [eq]
  exact e

end StripChart
end JSP1045.Prym.Near.Vary
#print axioms JSP1045.Prym.Near.Vary.StripChart.coord_ok
