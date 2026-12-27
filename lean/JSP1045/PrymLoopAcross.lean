import JSP1045.PrymLoopKit
import JSP1045.PrymLoopCenter
import JSP1045.PrymLoopRoute
import JSP1045.PrymLoopSafe
import JSP1045.PrymVanRemoval
import JSP1045.PrymLoopNeck
import JSP1045.PrymNearSheets
import JSP1045.PrymFilAcross

/-! Path-class preservation for finite chains of local strips. -/
noncomputable section
set_option maxHeartbeats 230000
namespace JSP1045.Prym.Near.Vary
open Filter _root_.Topology Set Metric
open OAI.NumberTheory.Transcendence Betti Curves
open Path.Homotopic.Quotient
open scoped unitInterval

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B] {p : C(X,ℂ)} {d : C(X,X)}
  {base : X → B} {q : ℂ × I → B} {N : Set X}
  {K : LoopKit p base q d N} {U V : Set X}
  {x y z : Center p base q}
  {a : MovingSection p base q x.val} {b : MovingSection p base q y.val} {c : MovingSection p base q z.val}

def Fits (f : Strip X) (a : MovingSection p base q x.val)
    (b : MovingSection p base q y.val) (γ : Path x y) : Prop :=
  Safe p base q f ∧
  (∀ᶠ ε in 𝓝[≥] (0:ℝ), ∀ i, f (ε,i) 0 = a.run (ε,i) ∧ f (ε,i) 1 = b.run (ε,i)) ∧
  ∀ i t, f (0,i) t = (γ t).val

lemma Fits.meets {f g : Strip X} {γ : Path x y} {δ : Path y z}
    (h : Fits f a b γ) (j : Fits g b c δ) : Meets f g := by
  filter_upwards [h.2.1,j.2.1] with ε s t i
  exact (s i).2.trans (t i).1.symm

lemma Fits.splice_fit {f g : Strip X} {γ : Path x y} {δ : Path y z}
    (h : Fits f a b γ) (j : Fits g b c δ) : Fits (splice f g) a c (γ.trans δ) := by
  refine ⟨h.1.join j.1 (h.meets j),?_,?_⟩
  · filter_upwards [h.2.1,j.2.1] with ε s t i
    rw [splice_left,splice_right]
    exact ⟨(s i).1,(t i).2⟩
  · intro i t
    rw [Path.trans_apply,splice]
    split
    · exact h.2.2 i _
    · exact j.2.2 i _

lemma Fits.reverse {f : Strip X} {γ : Path x y} (h : Fits f a b γ) :
    Fits (backwards f) b a γ.symm := by
  refine ⟨h.1.reverse,?_,fun i t => h.2.2 i _⟩
  filter_upwards [h.2.1] with ε s i
  rw [backwards_left,backwards_right]
  exact ⟨(s i).2,(s i).1⟩

def Realizes (K : LoopKit p base q d N) (U : Set X) (a : MovingSection p base q x.val)
    (b : MovingSection p base q y.val) (u : πpath x y) : Prop :=
  ∃ (f : Strip X) (γ : Path x y), ChartPart K U f ∧ Fits f a b γ ∧ mk γ = u

lemma Realizes.trans {u : πpath x y} {v : πpath y z}
    (h : Realizes K U a b u) (j : Realizes K U b c v) :
    Realizes K U a c (u.trans v) := by
  obtain ⟨f,γ,hf,ff,rfl⟩ := h
  obtain ⟨g,δ,hg,gg,rfl⟩ := j
  exact ⟨_,_,hf.join hg (ff.meets gg),ff.splice_fit gg,rfl⟩

lemma Realizes.symm {u : πpath x y} (h : Realizes K U a b u) :
    Realizes K U b a u.symm := by
  obtain ⟨f,γ,hf,ff,rfl⟩ := h
  exact ⟨_,_,hf.reverse,ff.reverse,rfl⟩

lemma LoopKit.has_section (K : LoopKit p base q d N) (x : Center p base q) (h : x.val ∉ N) :
    Nonempty (MovingSection p base q x.val) := by
  obtain ⟨T,_,_,_⟩ := K.smooth _ x.2.1 x.2.2 h
  exact ⟨T.movingSection⟩

variable {Y : Type} [TopologicalSpace Y] (φ : C(Y,Center p base q))
  (smooth : ∀ x, (φ x).val ∉ N)

include smooth in
theorem Realizes.globalize
    (loc : ∀ x, ∃ W ∈ 𝓝 x, ∀ y z (γ : Path y z), range γ ⊆ W →
      ∀ (a : MovingSection p base q (φ y).val) (b : MovingSection p base q (φ z).val),
        Realizes K U a b ((mk γ).map φ)) :
    ∀ x y (u : πpath x y)
      (a : MovingSection p base q (φ x).val) (b : MovingSection p base q (φ y).val),
      Realizes K U a b (u.map φ) := by
  apply path_induction
  · rintro i j k ⟨γ⟩ ⟨δ⟩ h m l r
    let mid := Classical.choice (K.has_section (φ j) (smooth j))
    have a := (h l mid).trans (m mid r)
    change Realizes K U l r (mk ((γ.trans δ).map φ.continuous))
    rw [Path.map_trans]
    exact a
  exact loc

end JSP1045.Prym.Near.Vary
#print axioms JSP1045.Prym.Near.Vary.Realizes.globalize

end

noncomputable section
set_option maxHeartbeats 310000
namespace JSP1045.Prym.Near.Vary
open Filter _root_.Topology Set Metric
open OAI.NumberTheory.Transcendence Betti Curves
open Path.Homotopic.Quotient
open scoped unitInterval

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B] {p : C(X,ℂ)} {d : C(X,X)}
  {base : X → B} {q : ℂ × I → B} {N : Set X} {U : Set X}
  {K : LoopKit p base q d N} {x y : Center p base q} {w : X}
  {T : StripChart p base q w} {R : ℝ}

def seg (u v : ℂ) (s : I) := (1 - (s:ℝ) : ℂ) * u + (s:ℝ) * v

lemma seg_bound {u v : ℂ} (a : ‖u‖ < R) (b : ‖v‖ < R) (s : I) :
    ‖seg u v s‖ < R := by
  have hu := mem_ball_zero_iff.mpr a
  have hv := mem_ball_zero_iff.mpr b
  have h := convex_ball (0:ℂ) R hu hv (sub_nonneg.mpr s.prop.2) s.prop.1
    (sub_add_cancel 1 (s:ℝ))
  simpa only [Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one,seg] using
    mem_ball_zero_iff.mp h

@[simp] lemma seg_zero (a b : ℂ) : seg a b 0 = a := by simp [seg]
@[simp] lemma seg_one (a b : ℂ) : seg a b 1 = b := by simp [seg]

namespace StripChart
variable (good : T.Works R U)

include good in
lemma safe (a : MovingSection p base q x.val) (b : MovingSection p base q y.val)
    (ha : x.val ∈ T.chartRegion R) (hb : y.val ∈ T.chartRegion R) :
    Safe p base q (regularPart T (T.coord a) (T.coord b)) := by
  have ca := T.coord_ok good ha a
  have cb := T.coord_ok good hb b
  have rp := (norm_nonneg _).trans_lt (ca.self_of_nhds 0).2.1
  have small : ∀ᶠ ε : ℝ in 𝓝 (0:ℝ), ‖(ε:ℂ)^2‖ < R :=
    (show Continuous (fun ε : ℝ => ‖(ε:ℂ)^2‖) by fun_prop).continuousAt (x := 0) |>.eventually
      (gt_mem_nhds (show ‖((0:ℝ):ℂ)^2‖ < R by simpa using rp))
  filter_upwards [small_Ico (ca.filter_mono nhdsWithin_le_nhds),
    small_Ico (cb.filter_mono nhdsWithin_le_nhds),
    small_Ico (small.filter_mono nhdsWithin_le_nhds)] with r f g h
  let u (z : Ico 0 r × I) := (z.1.val,z.2)
  let v (z : Ico 0 r × I) t := (seg (T.coord a (u z)) (T.coord b (u z)) t,(z.1.val:ℂ)^2)
  have hv (z : Ico 0 r × I) (t : I) : ‖v z t‖ < R := by
    unfold v; rw [Prod.norm_mk]
    exact max_lt (seg_bound (f z.1 z.2).2.1 (g z.1 z.2).2.1 _) (h z.1)
  refine ⟨?_,fun z t => ⟨(good _ (hv z t) z.2).2.1,(good _ (hv z t) z.2).2.2.1⟩⟩
  apply continuous_iff_continuousAt.mpr
  intro z
  have ca' : ContinuousAt (fun w : (Ico 0 r × I) × I => T.coord a (u w.1)) z :=
    (f z.1.1 z.1.2).1.comp (f := fun w : (Ico 0 r × I) × I => u w.1) (by unfold u;fun_prop)
  have cb' : ContinuousAt (fun w : (Ico 0 r × I) × I => T.coord b (u w.1)) z :=
    (g z.1.1 z.1.2).1.comp (f := fun w : (Ico 0 r × I) × I => u w.1) (by unfold u;fun_prop)
  apply (good _ (hv z.1 z.2) z.1.2).1.comp (f := fun w : (Ico 0 r × I) × I => (v w.1 w.2,w.1.2))
  unfold v seg
  fun_prop

include good in
lemma line {H : ℝ} (ord : K.ordinary w T H) (le : R ≤ H)
    (a : MovingSection p base q x.val) (b : MovingSection p base q y.val)
    (ha : x.val ∈ T.chartRegion R) (hb : y.val ∈ T.chartRegion R) :
    ∃ γ : Path x y, (∃ f, ChartPart K U f ∧ Fits f a b γ) ∧
      ∀ t, (γ t).val = T.lift 0 (seg (T.inv x.val).1 (T.inv y.val).1 t,0) := by
  let f := regularPart T (T.coord a) (T.coord b)
  have ca := T.coord_ok good ha a
  have cb := T.coord_ok good hb b
  let v (t : I) := (seg (T.inv x.val).1 (T.inv y.val).1 t,(0:ℂ))
  have bound (t) : ‖v t‖ < R := by
    have h := seg_bound (ca.self_of_nhds 0).2.1 (cb.self_of_nhds 0).2.1 t
    rw [coord,coord,a.origin,b.origin] at h
    unfold v
    rw [Prod.norm_mk,norm_zero]
    exact max_lt h ((norm_nonneg _).trans_lt h)
  have zero (h : I) (t) : f (0,h) t = T.lift 0 (v t) := by
    simpa [f,regularPart,coord,a.origin,b.origin,v,seg] using
      (good _ (bound t) h).2.2.2.2 rfl
  have ends : ∀ᶠ ε in 𝓝[≥] (0:ℝ), ∀ i, f (ε,i) 0 = a.run (ε,i) ∧ f (ε,i) 1 = b.run (ε,i) := by
    filter_upwards [ca.filter_mono nhdsWithin_le_nhds,cb.filter_mono nhdsWithin_le_nhds]
      with ε h k i
    simpa [f,regularPart] using And.intro (h i).2.2 (k i).2.2
  have ee := ends.self_of_nhdsWithin (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) 0
  rw [zero,zero,a.origin,b.origin] at ee
  let γ : Path x y :=
    ⟨⟨fun t => ⟨T.lift 0 (v t),(good _ (bound t) 0).2.1,(good _ (bound t) 0).2.2.1⟩,
      (continuous_iff_continuousAt.mpr fun t =>
        (good _ (bound t) 0).1.comp (f := fun s => (v s,0)) (by unfold v seg; fun_prop)).subtype_mk _⟩,
      Subtype.ext ee.1,Subtype.ext ee.2⟩
  refine ⟨γ,⟨f,?_,⟨safe good a b ha hb,ends,zero⟩⟩,fun _ => rfl⟩
  have u : w ∈ U := (T.center 0) ▸ (good 0 (by simpa using (show 0 < R from (norm_nonneg _).trans_lt (bound 0))) 0).2.2.2.1
  apply ChartPart.regular ord u (ca.self_of_nhds 1).1 (cb.self_of_nhds 1).1
    ((ca.self_of_nhds 1).2.1.trans_le le) ((cb.self_of_nhds 1).2.1.trans_le le)
  intro t
  change f (0,1) t ∈ U
  rw [zero]
  exact (good _ (bound t) 0).2.2.2.1

end StripChart
end JSP1045.Prym.Near.Vary
#print axioms JSP1045.Prym.Near.Vary.StripChart.line

namespace JSP1045.Prym.Near.Vary
open Filter _root_.Topology Set Metric
open OAI.NumberTheory.Transcendence Betti Curves
open Path.Homotopic.Quotient
open scoped unitInterval
variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B] {p : C(X,ℂ)} {d : C(X,X)}
  {base : X → B} {q : ℂ × I → B} {N : Set X} {U : Set X}
  {K : LoopKit p base q d N} {x y : Center p base q} {w : X}
  {T : StripChart p base q w} {R : ℝ}

lemma StripChart.central_valid (good : T.Works R U) (h : x.val ∈ T.chartRegion R) :
    ContinuousAt T.inv x.val ∧ ‖(T.inv x.val).1‖ < R ∧
      T.lift 0 ((T.inv x.val).1,0) = x.val := by
  obtain ⟨c,b,a⟩ := interior_subset h
  have eq := a 0 (by rw [x.2.1,x.2.2])
  have t := (good _ b 0).2.1
  rw [eq,x.2.1] at t
  exact ⟨c,(norm_fst_le _).trans_lt b,(congrArg (fun u : ℂ => T.lift 0 ((T.inv x.val).1,u)) t).trans eq⟩

theorem StripChart.line_eq (good : T.Works R U)
    (γ δ : Path x y) (h : ∀ i, (γ i).val ∈ T.chartRegion R)
    (e : ∀ i, (δ i).val = T.lift 0 (seg (T.inv x.val).1 (T.inv y.val).1 i,0)) :
    Path.Homotopic.Quotient.mk δ = Path.Homotopic.Quotient.mk γ := by
  have hy (i) := central_valid good (h i)
  have ax := hy 0
  have ay := hy 1
  rw [γ.source] at ax
  rw [γ.target] at ay
  have pos := (norm_nonneg _).trans_lt ax.2.1
  let D := ball (0:ℂ) R
  have : ContractibleSpace D := (convex_ball _ _).contractibleSpace ⟨0,mem_ball_self pos⟩
  let f (z : D) := (z.val,(0:ℂ))
  have b (z : D) : ‖f z‖ < R :=
    max_lt (mem_ball_zero_iff.mp z.prop) (by simpa [f] using pos)
  let g : C(D,Center p base q) := ⟨fun z =>
    ⟨T.lift 0 (f z),(good _ (b z) 0).2.1,(good _ (b z) 0).2.2.1⟩,
    (continuous_iff_continuousAt.mpr fun z => (good _ (b z) 0).1.comp
      (f := fun u : D => (f u,0)) (by unfold f;fun_prop)).subtype_mk _⟩
  let a₀ : D := ⟨(T.inv x.val).1,mem_ball_zero_iff.mpr ax.2.1⟩
  let a₁ : D := ⟨(T.inv y.val).1,mem_ball_zero_iff.mpr ay.2.1⟩
  let α : Path a₀ a₁ := ⟨⟨fun i => ⟨seg a₀.val a₁.val i,
    mem_ball_zero_iff.mpr (seg_bound ax.2.1 ay.2.1 i)⟩,by unfold seg;fun_prop⟩,
    Subtype.ext (seg_zero _ _),Subtype.ext (seg_one _ _)⟩
  have co : Continuous (fun i => T.inv (γ i).val) :=
    continuous_iff_continuousAt.mpr fun i => (hy i).1.comp
      (f := fun s => (γ s).val) (by fun_prop)
  let β : Path a₀ a₁ := ⟨⟨fun i => ⟨(T.inv (γ i).val).1,
    mem_ball_zero_iff.mpr (hy i).2.1⟩,co.fst.subtype_mk _⟩,
    Subtype.ext (by change (T.inv (γ 0).val).1 = _;rw [γ.source]),
    Subtype.ext (by change (T.inv (γ 1).val).1 = _;rw [γ.target])⟩
  have sx : x = g a₀ := Subtype.ext ax.2.2.symm
  have sy : y = g a₁ := Subtype.ext ay.2.2.symm
  have eq₁ : (α.map g.continuous).cast sx sy = δ := by
    ext i
    exact (e i).symm
  have eq₂ : (β.map g.continuous).cast sx sy = γ := by
    ext i
    exact (hy i).2.2
  rw [← eq₁,← eq₂,mk_cast,mk_cast,mk_map,mk_map,show Path.Homotopic.Quotient.mk α = Path.Homotopic.Quotient.mk β from Subsingleton.elim _ _]

theorem exterior {Y : Type} [TopologicalSpace Y] (φ : C(Y,Center p base q))
    (hq : ∀ i, q (0,i) = q (0,0)) (o : IsOpen U)
    (inside : ∀ y, (φ y).val ∈ U) (out : ∀ y, (φ y).val ∉ N) :
    ∀ x y (u : πpath x y)
      (a : MovingSection p base q (φ x).val) (b : MovingSection p base q (φ y).val),
      Realizes K U a b (u.map φ) := by
  apply Realizes.globalize φ out
  intro z
  obtain ⟨T,H,pos,ord⟩ := K.smooth _ (φ z).2.1 (φ z).2.2 (out z)
  obtain ⟨r,hr,box⟩ := Metric.mem_nhds_iff.mp (T.box hq o (inside z))
  let R := min r H
  have g : T.Works R U := fun t ht => box (mem_ball_zero_iff.mpr (lt_min_iff.mp ht).1)
  have reg := T.region_mem (lt_min hr pos)
  let ψ (y : Y) := (φ y).val
  refine ⟨ψ ⁻¹' T.chartRegion R,(show Continuous ψ by unfold ψ;fun_prop).continuousAt.preimage_mem_nhds reg,?_⟩
  intro i j γ h a b
  obtain ⟨δ,ok,e⟩ := StripChart.line g ord (min_le_right _ _) a b
    (h γ.source_mem_range) (h γ.target_mem_range)
  have eq := StripChart.line_eq g (γ.map φ.continuous) δ (fun t => h (mem_range_self t)) e
  rw [mk_map] at eq
  rw [← eq]
  obtain ⟨f,u,v⟩ := ok
  exact ⟨f,δ,u,v,rfl⟩

end JSP1045.Prym.Near.Vary
#print axioms JSP1045.Prym.Near.Vary.exterior
end

/-! The diagonal starting section is fixed by the involution. The
other endpoint lies off the nodes, on a chosen sheet after a possible
application of the deck transformation. -/
noncomputable section
set_option maxHeartbeats 320000
namespace JSP1045.Prym.Near.Vary
open Filter _root_.Topology Set Metric
open OAI.NumberTheory.Transcendence Betti Curves
open Path.Homotopic.Quotient
open scoped unitInterval

variable {X B Y : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace Y]
  {p : C(X,ℂ)} {d : C(X,X)}
  {base : X → B} {q : ℂ × I → B} {N : Set X} {U : Set X}
  {K : LoopKit p base q d N} {x : X} {T : BridgeChart p base q d x}

def FixedStart (d : C(X,X)) (a : MovingSection p base q x) : Prop :=
  ∀ᶠ ε in 𝓝[≥] (0:ℝ), ∀ i, d (a.run (ε,i)) = a.run (ε,i)

lemma BridgeChart.endpoint {v : ℝ → ℂ × ℂ} (b : ∀ᶠ ε in 𝓝 (0:ℝ),
    ContinuousAt v ε ∧ (v ε).1 * (v ε).2 = (ε:ℂ)^2)
    (cl : ∀ i, T.lift i (v 0) = T.lift 0 (v 0))
    (g : ∀ᶠ z in 𝓝 (v 0), ∀ h,
      ContinuousAt (fun a : (ℂ × ℂ) × I => T.lift a.2 a.1) (z,h) ∧
      p (T.lift h z) = z.1*z.2 ∧ base (T.lift h z) = q (z.1*z.2,h)) :
    ∃ a : MovingSection p base q (T.lift 0 (v 0)), a.run = fun z => T.lift z.2 (v z.1) := by
  refine ⟨⟨fun z => T.lift z.2 (v z.1),cl,?_⟩,rfl⟩
  filter_upwards [b,b.self_of_nhds.1.tendsto.eventually g] with ε h l
  intro i
  exact ⟨(l i).1.comp (x := (ε,i)) (f := fun z : ℝ × I => (v z.1,z.2))
    ((h.1.comp (x := (ε,i)) (f := Prod.fst) continuousAt_fst).prodMk continuousAt_snd),
    (l i).2.1.trans h.2,(l i).2.2.trans (congrArg (fun z => q (z,i)) h.2)⟩

lemma half_start (T : BridgeChart p base q d x) (r : ℝ) (z : ℝ × I) :
    halfPart T r z 0 = T.lift z.2 ((z.1:ℂ),(z.1:ℂ)) := by
  simp [halfPart,Neck.pt,sq,mul_self_div_self]

lemma half_stop (T : BridgeChart p base q d x) (r : ℝ) (z : ℝ × I) :
    halfPart T r z 1 = T.lift z.2 (Neck.pt z.1 r) := by
  simp [halfPart]

lemma half_center (T : BridgeChart p base q d x) (r : ℝ) (i t : I) :
    halfPart T r (0,i) t = T.lift i (((t:ℝ)*r : ℝ),0) := by
  simp [halfPart,Neck.pt]

structure Sheets (p : C(X,ℂ)) (base : X → B) (q : ℂ × I → B) (d : C(X,X)) (N : Set X)
    (φ : C(Y,Center p base q)) : Prop where
  fixed : ∀ i, q (0,i) = q (0,0)
  time : ∀ x, p (d x) = p x
  project : ∀ x, base (d x) = base x
  invol : ∀ x, d (d x) = x
  nodes : ∀ x ∈ N, d x = x
  closed : IsClosedEmbedding (fun y => (φ y).val)
  cover : ∀ x, p x = 0 → base x = q (0,0) →
    x ∈ range (fun y => (φ y).val) ∨ d x ∈ range (fun y => (φ y).val)
  share : ∀ y z, d (φ y).val = (φ z).val → d (φ y).val = (φ y).val

end JSP1045.Prym.Near.Vary

namespace JSP1045.Prym.Near.Vary
open Filter _root_.Topology Set Metric
open OAI.NumberTheory.Transcendence Betti Curves
open Path.Homotopic.Quotient
open scoped unitInterval
variable {X B Y : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace Y]
  {p : C(X,ℂ)} {d : C(X,X)}
  {base : X → B} {q : ℂ × I → B} {N : Set X} {U : Set X}
  {K : LoopKit p base q d N} {x : X}

def MovingSection.deck (a : MovingSection p base q x)
    (ht : ∀ x, p (d x) = p x) (hb : ∀ x, base (d x) = base x) :
    MovingSection p base q (d x) where
  run z := d (a.run z)
  origin h := congrArg d (a.origin h)
  good := a.good.mono fun ε h i =>
    ⟨d.continuous.continuousAt.comp (h i).1,(ht _).trans (h i).2.1,(hb _).trans (h i).2.2⟩

def HasEnd (p : C(X,ℂ)) (base : X → B) (q : ℂ × I → B) (f : Strip X) : Prop :=
  ∃ e : MovingSection p base q (f (0,0) 1), ∀ z, f z 1 = e.run z

theorem cap_data (hq : ∀ i, q (0,i) = q (0,0)) (o : IsOpen U) (u : x ∈ U)
    (h : x ∈ N) :
    ∃ (a : MovingSection p base q x) (f : Strip X),
    FixedStart d a ∧ ChartPart K U f ∧ Safe p base q f ∧ CentralFixed f ∧
    (∀ z, f z 0 = a.run z) ∧ HasEnd p base q f ∧
    (∀ i, f (0,0) i ∈ U) ∧ ∀ i : I, i ≠ 0 → d (f (0,0) i) ≠ f (0,0) i := by
  obtain ⟨T,H,hH,k⟩ := K.node x h
  obtain ⟨R,pos,ok,_⟩ := T.uniform hq o u
  have bound := (T.box hq o u).and T.uniformLeft
  obtain ⟨D,v,m⟩ := Metric.mem_nhds_iff.mp bound
  obtain ⟨r,pr,s⟩ := exists_between (lt_min hH (lt_min pos v))
  obtain ⟨rh,rr,rd⟩ := show r < H ∧ r < R ∧ r < D by simpa only [lt_min_iff] using s
  let f := halfPart T r
  have coords (i : I) : ‖((((i:ℝ)*r : ℝ):ℂ),(0:ℂ))‖ < D := by
    rw [Prod.norm_mk,norm_zero,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg i.prop.1 pr.le)]
    exact max_lt ((mul_le_of_le_one_left pr.le i.prop.2).trans_lt rd) v
  have local_box (i : I) := m (mem_ball_zero_iff.mpr (coords i))
  have inside (j i : I) : f (0,j) i ∈ U := by
    unfold f;rw [half_center]
    exact ((local_box i).1 j).2.2.2.1
  let a₀ (ε : ℝ) := ((ε:ℂ),(ε:ℂ))
  have zero : a₀ 0 = 0 := by simp [a₀]
  have start (z : ℝ × I) : f z 0 = T.lift z.2 (a₀ z.1) := half_start T r z
  let a : MovingSection p base q x := {
    run := fun z => T.lift z.2 (a₀ z.1)
    origin := fun i => by rw [zero,T.center]
    good := by
      have tend : Tendsto a₀ (𝓝 0) (𝓝 0) :=
        (show Continuous a₀ by unfold a₀;fun_prop).tendsto' _ _ zero
      filter_upwards [tend.eventually bound] with ε t i
      refine ⟨(t.1 i).1.comp (x := (ε,i)) (f := fun z : ℝ × I => (a₀ z.1,z.2))
        (by unfold a₀;fun_prop),?_,?_⟩
      · simpa [a₀,sq] using (t.1 i).2.1
      · simpa [a₀,sq] using (t.1 i).2.2.1 }
  refine ⟨a,f,?_,.half k pr rh (inside 1),ok _ (radius_in pr rr),?_,start,?_,inside 0,?_⟩
  · have tend : Tendsto a₀ (𝓝[≥] 0) (𝓝 0) :=
      ((show Continuous a₀ by unfold a₀;fun_prop).tendsto' _ _ zero).mono_left nhdsWithin_le_nhds
    filter_upwards [tend.eventually bound] with ε t i
    exact (t.1 i).2.2.2.2.1.symm
  · intro j i
    unfold f
    rw [half_center,half_center]
    exact ((local_box i).1 j).2.2.2.2.2 (mul_zero _)
  · have hh : ∀ᶠ z in 𝓝 (Neck.pt 0 r), ∀ i,
        ContinuousAt (fun a : (ℂ × ℂ) × I => T.lift a.2 a.1) (z,i) ∧
        p (T.lift i z) = z.1*z.2 ∧ base (T.lift i z) = q (z.1*z.2,i) := by
      have a1 : Neck.pt 0 r ∈ ball (0:ℂ × ℂ) D :=
        mem_ball_zero_iff.mpr (by simpa [Neck.pt] using coords 1)
      filter_upwards [isOpen_ball.mem_nhds a1] with z e i
      exact ⟨((m e).1 i).1,((m e).1 i).2.1,((m e).1 i).2.2.1⟩
    have b : ∀ᶠ ε in 𝓝 (0:ℝ), ContinuousAt (fun ε => Neck.pt ε r) ε ∧
        (Neck.pt ε r).1 * (Neck.pt ε r).2 = (ε:ℂ)^2 := by
      refine Eventually.of_forall fun ε => ⟨by unfold Neck.pt;fun_prop,?_⟩
      change (r:ℂ) * ((ε^2 / r : ℝ):ℂ) = (ε:ℂ)^2
      rw [← Complex.ofReal_mul,mul_div_cancel₀ _ pr.ne',Complex.ofReal_pow]
    have cl (i : I) : T.lift i (Neck.pt 0 r) = T.lift 0 (Neck.pt 0 r) := by
      simpa [Neck.pt] using (((local_box 1).1 i).2.2.2.2.2 (mul_zero _))
    obtain ⟨e,eq⟩ := BridgeChart.endpoint (T := T) (v := fun ε => Neck.pt ε r) b cl hh
    unfold HasEnd f
    rw [half_stop]
    refine ⟨e,fun z => ?_⟩
    rw [eq,half_stop]
  · intro i ne fix
    unfold f at fix
    rw [half_center] at fix
    let z : ℂ × ℂ := (((i:ℝ)*r:ℝ),0)
    have sw : ‖z.swap‖ < D := by
      have c : ‖z‖ < D := coords i
      simpa only [Prod.norm_def,Prod.fst_swap,Prod.snd_swap,max_comm] using c
    have eq : z.swap = z :=
      ((m (mem_ball_zero_iff.mpr sw)).2 0).symm.trans
        ((congrArg T.inv ((((local_box i).1 0).2.2.2.2.1).trans fix)).trans ((local_box i).2 0))
    have eq' : (0:ℝ) = (i:ℝ)*r := Complex.ofReal_injective (by simpa [z] using congrArg Prod.fst eq)
    exact ne (Subtype.ext ((mul_eq_zero.mp eq'.symm).resolve_right pr.ne'))

end JSP1045.Prym.Near.Vary
#print axioms JSP1045.Prym.Near.Vary.cap_data

namespace JSP1045.Prym.Near.Vary
open Filter _root_.Topology Set Metric
open OAI.NumberTheory.Transcendence Betti Curves
open Path.Homotopic.Quotient
open scoped unitInterval
variable {X B Y : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace Y]
  {p : C(X,ℂ)} {d : C(X,X)} {base : X → B} {q : ℂ × I → B} {N : Set X} {U : Set X}
  {K : LoopKit p base q d N} {φ : C(Y,Center p base q)}

lemma Safe.central {f : Strip X} (hf : Safe p base q f) :
    Continuous (f (0,0)) ∧ ∀ t, p (f (0,0) t) = 0 ∧ base (f (0,0) t) = q (0,0) := by
  obtain ⟨r,hr,c,h⟩ := ((eventually_mem_nhdsWithin.and hf)).exists
  let z : Ico 0 r × I := (⟨0,le_rfl,hr⟩,0)
  exact ⟨c.comp (f := fun t : I => (z,t)) (by fun_prop),
    fun t => by simpa [slice,z] using h z t⟩

def Shell (φ : C(Y,Center p base q)) (U N : Set X) : Set Y :=
  {y | (φ y).val ∈ U ∧ (φ y).val ∉ N}

def Enters (K : LoopKit p base q d N) (φ : C(Y,Center p base q)) (U : Set X)
    (x : Y) (a : MovingSection p base q (φ x).val) : Prop :=
  ∃ (y : Y), y ∈ Shell φ U N ∧ ∃ (b : MovingSection p base q (φ y).val) (γ : Path x y),
    Realizes K U a b ((mk γ).map φ) ∧ (∀ t, (φ (γ t)).val ∈ U) ∧
    ∃ f, ChartPart K U f ∧ Fits f a b (γ.map φ.continuous)

lemma Sheets.enter_raw (j : Sheets p base q d N φ) {x : Y}
    (a : MovingSection p base q (φ x).val) {f : Strip X} (part : ChartPart K U f)
    (safe : Safe p base q f) (cl : CentralFixed f)
    (edge : ∀ᶠ ε in 𝓝[≥] (0:ℝ), ∀ i, f (ε,i) 0 = a.run (ε,i))
    (stop : HasEnd p base q f) (u : ∀ i, f (0,0) i ∈ U)
    (nf : d (f (0,0) 1) ≠ f (0,0) 1)
    (side : ∀ i, f (0,0) i ∈ range (fun y => (φ y).val)) :
    Enters K φ U x a := by
  obtain ⟨y,hy⟩ := side 1
  change (φ y).val = f (0,0) 1 at hy
  have start := edge.self_of_nhdsWithin (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) 0
  rw [a.origin] at start
  let ψ : C(Y,X) := ⟨fun y => (φ y).val,by fun_prop⟩
  obtain ⟨γ,s⟩ := lift_arc (a := x) (b := y) ψ j.closed.isEmbedding
    ⟨_,safe.central.1⟩ start hy.symm side
  have stop' : ∃ e : MovingSection p base q (φ y).val, ∀ z, f z 1 = e.run z := by
    rw [hy]
    exact stop
  obtain ⟨e,he⟩ := stop'
  have fit : Fits f a e (γ.map φ.continuous) :=
    ⟨safe,edge.mono fun ε t i => ⟨t i,he _⟩,fun i t => (cl i t).trans (s t).symm⟩
  refine ⟨y,⟨hy.symm ▸ u 1,fun n => nf (by rw [← hy];exact j.nodes _ n)⟩,
    e,γ,⟨f,γ.map φ.continuous,part,fit,rfl⟩,?_,f,part,fit⟩
  intro i
  exact (show (φ (γ i)).val = f (0,0) i from s i).symm ▸ u i

theorem Sheets.enter (j : Sheets p base q d N φ)
    (o : IsOpen U) (ud : ∀ x ∈ U, d x ∈ U)
    (x : Y) (u : (φ x).val ∈ U) (nx : (φ x).val ∈ N) :
    ∃ a, FixedStart d a ∧ Enters K φ U x a := by
  obtain ⟨a,f,fa,pf,hf,cl,front,back,inside,away⟩ := cap_data (K := K) j.fixed o u nx
  have start : f (0,0) 0 = (φ x).val := (front _).trans (a.origin _)
  have both (t : I) := j.cover _ (hf.central.2 t).1 (hf.central.2 t).2
  have side := orient (d := d) _ j.closed.isClosed_range ⟨_,hf.central.1⟩ both
    ⟨x,start.symm⟩ (by change d (f (0,0) 0) = f (0,0) 0;rw [start];exact j.nodes _ nx)
    (by
      rintro t nt ⟨y,e⟩ ⟨z,b⟩
      change (φ y).val = f (0,0) t at e
      change (φ z).val = d (f (0,0) t) at b
      refine away t nt ?_
      rw [← e] at b ⊢
      exact j.share y z b.symm)
  refine ⟨a,fa,?_⟩
  have n := away 1 one_ne_zero
  rcases side with l|r
  · exact j.enter_raw a pf hf cl (Eventually.of_forall fun _ _ => front _) back inside n l
  · apply j.enter_raw a pf.deck (hf.deck j.time j.project)
      (fun i t => congrArg d (cl i t)) _ _ (fun i => ud _ (inside i)) _ r
    · filter_upwards [fa] with ε h i
      unfold deckStrip
      rw [front,h i]
    · obtain ⟨e,h⟩ := back
      exact ⟨e.deck j.time j.project,fun z => congrArg d (h z)⟩
    · unfold deckStrip
      rw [j.invol]
      exact ne_comm.mp n

end JSP1045.Prym.Near.Vary
#print axioms JSP1045.Prym.Near.Vary.Sheets.enter
end

/-! Closing exterior path strips along the involution. The closing
strips have exactly the two-open form required by the Čech pairing. -/
noncomputable section
set_option maxHeartbeats 260000
namespace JSP1045.Prym.Near.Vary
open Filter _root_.Topology Set Metric
open OAI.NumberTheory.Transcendence Betti Curves
open Path.Homotopic.Quotient
open scoped unitInterval
variable {X B Y : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace Y]
  {p : C(X,ℂ)} {d : C(X,X)} {base : X → B} {q : ℂ × I → B} {N : Set X} {U V : Set X}
  {K : LoopKit p base q d N} {φ : C(Y,Center p base q)}
  {x y z : Center p base q} {a : MovingSection p base q x.val}
  {b : MovingSection p base q y.val} {c : MovingSection p base q z.val}
  {f g : Strip X}

def Sheets.flip (j : Sheets p base q d N φ) : C(Center p base q,Center p base q) :=
  ⟨fun x => ⟨d x.val,(j.time _).trans x.prop.1,(j.project _).trans x.prop.2⟩,by fun_prop⟩

def returnArc (r : C(Center p base q,Center p base q)) {u v : Center p base q}
    (hx : u = r x) (hy : v = r y) (γ : Path x y) : Path v u :=
  (γ.map r.continuous).symm.cast hy hx

lemma Fits.flip {u v : Center p base q} {a' : MovingSection p base q u.val}
    {b' : MovingSection p base q v.val} {γ : Path x y} (h : Fits f a b γ)
    (j : Sheets p base q d N φ) (hx : u = j.flip x) (hy : v = j.flip y)
    (left : ∀ᶠ ε in 𝓝[≥] (0:ℝ), ∀ i, d (a.run (ε,i)) = a'.run (ε,i))
    (right : ∀ᶠ ε in 𝓝[≥] (0:ℝ), ∀ i, d (b.run (ε,i)) = b'.run (ε,i)) :
    Fits (backwards (deckStrip d f)) b' a' (returnArc j.flip hx hy γ) := by
  refine ⟨(h.1.deck j.time j.project).reverse,?_,fun i t => congrArg d (h.2.2 i _)⟩
  filter_upwards [h.2.1,left,right] with ε k l r i
  rw [backwards_left,backwards_right]
  unfold deckStrip
  rw [(k i).1,(k i).2]
  exact ⟨r i,l i⟩

def Overlay (L : Loop p base q) (γ : Path x x) : Prop :=
  ∃ e : x = L.centralPoint 0, mk (L.central.cast e e) = mk γ

lemma Fits.close {γ : Path x x} (h : Fits f a a γ) (split : ChartSplit K U V f) :
    ∃ L : Loop p base q, L.Located K U V ∧ Overlay L γ := by
  obtain ⟨L,e⟩ := make_loop h.1 (h.2.1.mono fun ε s i => (s i).2.trans (s i).1.symm)
    (fun i t => (h.2.2 i t).trans (h.2.2 0 t).symm)
  have center (t : I) : L.central t = γ t := Subtype.ext ((e L.zero t).trans (h.2.2 0 t))
  have a₀ := center 0
  rw [γ.source] at a₀
  refine ⟨L,⟨f,split,e⟩,a₀.symm,congrArg mk ?_⟩
  ext t
  exact congrArg Subtype.val (center t)

lemma close_one (j : Sheets p base q d N φ) (hx : x = j.flip x) (hy : y = j.flip y)
    (ha : FixedStart d a) (hb : FixedStart d b)
    (γ : Path x y) (h : Realizes K U a b (mk γ)) :
    ∃ L : Loop p base q, L.Located K U V ∧ Overlay L (γ.trans (returnArc j.flip hx hy γ)) := by
  obtain ⟨f,α,s,t,k⟩ := h
  have r := t.flip (a' := a) (b' := b) j hx hy ha hb
  obtain ⟨L,e,c,eq⟩ := (t.splice_fit r).close (K := K) (U := U) (V := V)
    (.inl (s.join s.deck.reverse (t.meets r)))
  refine ⟨L,e,c,eq.trans ?_⟩
  unfold returnArc
  rw [mk_trans,mk_cast,mk_symm,mk_map,k,mk_trans,mk_cast,mk_symm,mk_map]

lemma close_two (j : Sheets p base q d N φ) (hx : x = j.flip x) (hz : z = j.flip z)
    (ha : FixedStart d a) (hc : FixedStart d c)
    (γ : Path x z) (u : πpath x y) (v : πpath y z) (eq : u.trans v = mk γ)
    (h : Realizes K U a b u) (k : Realizes K V b c v) :
    ∃ L : Loop p base q, L.Located K U V ∧ Overlay L (γ.trans (returnArc j.flip hx hz γ)) := by
  obtain ⟨f,α,s,t,rfl⟩ := h
  obtain ⟨g,β,m,n,rfl⟩ := k
  let e : MovingSection p base q (j.flip y).val := b.deck j.time j.project
  have eg : ∀ᶠ ε in 𝓝[≥] (0:ℝ), ∀ i, d (b.run (ε,i)) = e.run (ε,i) :=
    Eventually.of_forall fun _ _ => rfl
  have l := t.flip (a' := a) (b' := e) j hx rfl ha eg
  have r := n.flip (a' := e) (b' := c) j rfl hz eg hc
  have both := n.splice_fit r
  obtain ⟨L,ad,c₀,co⟩ := (t.splice_fit (both.splice_fit l)).close (K := K) (U := U) (V := V)
    (.inr (.inr ⟨_,_,_,s,m.join m.deck.reverse (n.meets r),s.deck.reverse,
      t.meets both,both.meets l,rfl⟩))
  refine ⟨L,ad,c₀,co.trans ?_⟩
  have cat : (returnArc j.flip rfl hz β).trans (returnArc j.flip hx rfl α) =
      returnArc j.flip hx hz (α.trans β) := by
    unfold returnArc
    rw [Path.map_trans,Path.trans_symm]
    rfl
  rw [mk_trans,mk_trans,mk_trans,trans_assoc (mk β),← trans_assoc (mk α),← mk_trans,← mk_trans,cat]
  have e' : mk (α.trans β) = mk γ := eq
  unfold returnArc
  rw [mk_cast,mk_symm,mk_map,e',mk_trans,mk_cast,mk_symm,mk_map]

end JSP1045.Prym.Near.Vary
#print axioms JSP1045.Prym.Near.Vary.close_two

namespace JSP1045.Prym.Near.Vary
open Filter _root_.Topology Set Metric
open OAI.NumberTheory.Transcendence Betti Curves Analytic
open Path.Homotopic.Quotient
open scoped unitInterval
variable {X B Y : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace Y]
  {p : C(X,ℂ)} {d : C(X,X)} {base : X → B} {q : ℂ × I → B} {N : Set X} {U V : Set X}
  {K : LoopKit p base q d N} {φ : C(Y,Center p base q)}
  {x y z : Y}

lemma map_join (u : πpath x y) (v : πpath y z) (φ : C(Y,X)) :
    (u.trans v).map φ = (u.map φ).trans (v.map φ) := by
  obtain ⟨α⟩ := u
  obtain ⟨β⟩ := v
  exact congrArg mk (α.map_trans β φ.continuous)

lemma along {a b : Shell φ U N} (j : Sheets p base q d N φ)
    (o : IsOpen U) (u : πpath a b)
    (e : MovingSection p base q (φ a.val).val) (f : MovingSection p base q (φ b.val).val) :
    Realizes K U e f ((u.map (subVal _)).map φ) := by
  rw [← map_comp]
  exact exterior (φ.comp (subVal _)) j.fixed o (fun t => t.prop.1) (fun t => t.prop.2) a b u e f

structure Patch [Plots Y] (φ : C(Y,Center p base q)) (d : C(X,X)) (N U : Set X) : Prop where
  isOpen : IsOpen U
  stable : ∀ x ∈ U, d x ∈ U
  shell : (Shell φ U N).Nonempty → IsOpen (Shell φ U N)
  large : (Shell φ U N).Nonempty → HolLarge (Shell φ U N)

variable [Plots Y] [CManifold Y]

theorem one_patch (j : Sheets p base q d N φ) (h : Patch φ d N U)
    (hx : (φ x).val ∈ U) (hy : (φ y).val ∈ U)
    (nx : (φ x).val ∈ N) (ny : (φ y).val ∈ N)
    (sx : φ x = j.flip (φ x)) (sy : φ y = j.flip (φ y)) (γ : Path x y) :
    ∃ L : Loop p base q, L.Located K U V ∧ Overlay L
      ((γ.map φ.continuous).trans (returnArc j.flip sx sy (γ.map φ.continuous))) := by
  obtain ⟨a,ga,i,oi,e,α,ta,_⟩ := j.enter (K := K) h.isOpen h.stable x hx nx
  obtain ⟨b,gb,k,ok,f,β,tb,_⟩ := j.enter (K := K) h.isOpen h.stable y hy ny
  obtain ⟨r,eq⟩ := route_in (h.large ⟨i,oi⟩) (h.shell ⟨i,oi⟩) ⟨i,oi⟩ ⟨k,ok⟩ (mk α) (mk β) (mk γ)
  apply close_one j sx sy ga gb
  rw [mk_map,← eq,map_join,map_join]
  exact (ta.trans (along j h.isOpen r e f)).trans tb.symm

variable [PathConnectedSpace Y]

theorem two_patches (j : Sheets p base q d N φ)
    (h : Patch φ d N U) (l : Patch φ d N V)
    (hx : (φ x).val ∈ U) (hy : (φ y).val ∈ V)
    (nx : (φ x).val ∈ N) (ny : (φ y).val ∈ N)
    (sx : φ x = j.flip (φ x)) (sy : φ y = j.flip (φ y)) (γ : Path x y) :
    ∃ L : Loop p base q, L.Located K U V ∧ Overlay L
      ((γ.map φ.continuous).trans (returnArc j.flip sx sy (γ.map φ.continuous))) := by
  obtain ⟨a,ga,i,oi,e,α,ta,_⟩ := j.enter (K := K) h.isOpen h.stable x hx nx
  obtain ⟨b,gb,k,ok,f,β,tb,_⟩ := j.enter (K := K) l.isOpen l.stable y hy ny
  obtain ⟨z,u,v,r,s,eq⟩ := route_two (h.large ⟨i,oi⟩) (h.shell ⟨i,oi⟩) (l.large ⟨k,ok⟩) (l.shell ⟨k,ok⟩) ⟨i,oi⟩ ⟨k,ok⟩
    (mk α) (mk β) (mk γ)
  let mid := Classical.choice (K.has_section (φ z) u.2)
  refine close_two j sx sy ga gb _ _ _ ?_ (ta.trans (along j h.isOpen r e mid))
    ((along j l.isOpen s mid f).trans tb.symm)
  erw [mk_map,← eq,map_join,map_join,map_join] <;> rfl

theorem doubled (K : LoopKit p base q d N) (j : Sheets p base q d N φ)
    (h : Patch φ d N U) (l : Patch φ d N V) (all : N ⊆ U ∪ V)
    (nx : (φ x).val ∈ N) (ny : (φ y).val ∈ N) (γ : Path x y) :
    ∃ L : Loop p base q, (L.Located K U V ∨ L.Located K V U) ∧ Overlay L
      ((γ.map φ.continuous).trans (returnArc j.flip (Subtype.ext (j.nodes _ nx).symm)
        (Subtype.ext (j.nodes _ ny).symm) (γ.map φ.continuous))) := by
  have sx : φ x = j.flip (φ x) := Subtype.ext (j.nodes _ nx).symm
  have sy : φ y = j.flip (φ y) := Subtype.ext (j.nodes _ ny).symm
  rcases all nx with hx|hx <;> rcases all ny with hy|hy
  · obtain ⟨L,a,b⟩ := one_patch (K := K) (V := V) j h hx hy nx ny sx sy γ
    exact ⟨L,.inl a,b⟩
  · obtain ⟨L,a,b⟩ := two_patches (K := K) j h l hx hy nx ny sx sy γ
    exact ⟨L,.inl a,b⟩
  · obtain ⟨L,a,b⟩ := two_patches (K := K) j l h hx hy nx ny sx sy γ
    exact ⟨L,.inr a,b⟩
  · obtain ⟨L,a,b⟩ := one_patch (K := K) (V := U) j l hx hy nx ny sx sy γ
    exact ⟨L,.inr a,b⟩

end JSP1045.Prym.Near.Vary
#print axioms JSP1045.Prym.Near.Vary.doubled
end

/-! The lifted path on the actual normalization and the homotopy
on the special fiber used to compare its Betti value. -/
noncomputable section
set_option maxHeartbeats 270000
namespace JSP1045.Prym.Central
open AlgebraicGeometry CategoryTheory Function Set
open OAI.NumberTheory.Transcendence Betti Cell Analytic
open Near.Vary
open scoped unitInterval
variable {T : Scheme.{0}} {X : SFT T} {L : X.X.Line} {a : X.X.Raw}
    (D : DoubleCover L (a^2)) (ha : L.Reg a) (s : T.pt ℂ)
    {W B : Type} [TopologicalSpace W] [TopologicalSpace B]
    {p : C(W,ℂ)} {base : W → B} {q : ℂ × I → B} {d : C(W,W)}
    {N U V : Set W} (h : (total (X := X) D ha).pt s ≃ₜ Center p base q)

def sheet : C(X.pt s,Center p base q) :=
  ⟨fun y => h ((right D ha).an s y),h.continuous.comp ((right D ha).an s).continuous⟩

lemma right_left (y : X.pt s) :
    (switch D ha).an s ((right D ha).an s y) = (left D ha).an s y := rfl

lemma back_right (y : X.pt s) :
    (switch D ha).an s ((left D ha).an s y) = (right D ha).an s y := by
  have e : left (X := X) D ha ≫ switch D ha = right D ha := by
    apply SFT.Hom.ext'
    change (top D ha ≫ D.universal.deck) ≫ D.universal.deck = top D ha
    rw [Category.assoc,D.universal.deck_sq,Category.comp_id]
  exact DFunLike.congr_fun ((SFT.comp_an _ _ s).symm.trans
    (congrArg (fun f => SFT.Hom.an f s) e)) y

lemma same_under (y z : X.pt s)
    (h : (left D ha).an s y = (right D ha).an s z) : y = z := by
  have e := congrArg ((proj D ha).an s) h
  apply Subtype.ext
  have E := congrArg Subtype.val e
  change D.p.pt ((bottom D ha).pt y.val) = D.p.pt ((top D ha).pt z.val) at E
  rw [← Scheme.pt.pt_comp,← Scheme.pt.pt_comp,bottom_p,top_p] at E
  exact E

variable (deck : ∀ z, d (h z).val = (h ((switch D ha).an s z)).val)

include deck in
theorem two_sheets [T2Space W] [CompactSpace (X.pt s)]
    (fixed : ∀ i, q (0,i) = q (0,0))
    (time : ∀ x, p (d x) = p x) (project : ∀ x, base (d x) = base x)
    (inv : ∀ x, d (d x) = x) (nod : ∀ x ∈ N, d x = x) :
    Sheets p base q d N (sheet D ha s h) := by
  refine ⟨fixed,time,project,inv,nod,?_,?_,?_⟩
  · apply Continuous.isClosedEmbedding (by fun_prop)
    intro y z e
    have k : (right D ha).an s y = (right D ha).an s z := h.injective (Subtype.ext e)
    apply Subtype.ext
    have E := congrArg Subtype.val (congrArg ((proj D ha).an s) k)
    change D.p.pt ((top D ha).pt y.val) = D.p.pt ((top D ha).pt z.val) at E
    rw [← Scheme.pt.pt_comp,← Scheme.pt.pt_comp,top_p] at E
    exact E
  · intro t u v
    obtain ⟨z,hz⟩ := h.surjective ⟨t,u,v⟩
    have eq : (h z).val = t := congrArg Subtype.val hz
    rcases sheet_at D ha z with ⟨w,rfl⟩|⟨w,rfl⟩
    · exact .inl ⟨w,eq⟩
    exact .inr ⟨w,by rw [← eq,deck,back_right];rfl⟩
  · intro y z e
    change d (h ((right D ha).an s y)).val = (h ((right D ha).an s z)).val at e
    have eq := e
    rw [deck,right_left] at eq
    have k := same_under D ha s y z (h.injective (Subtype.ext eq))
    subst z
    exact e

include deck in
theorem lift_across [CManifold (X.pt s)] [PathConnectedSpace (X.pt s)]
    (K : LoopKit p base q d N)
    (j : Sheets p base q d N (sheet D ha s h))
    (hu : Patch (sheet D ha s h) d N U) (hv : Patch (sheet D ha s h) d N V)
    (all : N ⊆ U ∪ V)
    (nodesIn : ∀ i, (sheet D ha s h ((glue D ha).an s i)).val ∈ N)
    {x y : (nodes (X := X) D ha).pt s}
    (γ : Path ((glue D ha).an s x) ((glue D ha).an s y)) :
    ∃ F : Loop p base q, (F.Located K U V ∨ F.Located K V U) ∧
      ∃ f : C(I × I,Center p base q),
      (∀ t, f (0,t) = F.central t) ∧ (∀ t, f (1,t) = h (across D ha s γ t)) ∧
      ∀ t, f (t,0) = f (t,1) := by
  obtain ⟨F,a,e,b⟩ := doubled K j hu hv all (nodesIn x) (nodesIn y) γ
  obtain ⟨g⟩ := Path.Homotopic.Quotient.eq.mp b
  refine ⟨F,a,⟨_,g.continuous⟩,fun t => g.map_zero_left t,?_,
    fun t => (g.source t).trans (g.target t).symm⟩
  intro t
  refine (g.map_one_left t).trans ?_
  have app {u v : Center p base q} (β : Path u v) : β.toContinuousMap t = β t := rfl
  rw [app,across,Path.trans_apply,Path.trans_apply]
  split
  · rfl
  · apply Subtype.ext
    exact deck _

end JSP1045.Prym.Central
#print axioms JSP1045.Prym.Central.two_sheets
#print axioms JSP1045.Prym.Central.lift_across
