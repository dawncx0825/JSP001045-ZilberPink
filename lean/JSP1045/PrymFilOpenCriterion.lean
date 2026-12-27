import JSP1045.PrymNearUnique
import JSP1045.PrymNearSmooth
import JSP1045.PrymFilCircleRows
import JSP1045.PrymGraphDisplay
import JSP1045.PrymFilBound
import JSP1045.PrymFilHomotopy
import JSP1045.PrymLoopKit



/-! Local charts on both punctured branches of a deleted central node.
The cut intersects each in a smaller annulus. -/
noncomputable section
namespace JSP1045.Prym.Near
open Set Function Filter Topology
open OAI.NumberTheory.Transcendence Betti MumfordTate.M

variable {X : Type} [TopologicalSpace X] {p : C(X,ℂ)} {d : C(X,X)} {x : X}
    {D N : Set X}


namespace Corner
variable (c : Corner p d x)

private lemma annulus_two {s : Set (c.band 0)} (hs : ∀ z : c.band 0, z ∈ s ↔ c.a ≤ ‖z.val‖) :
    Subsingleton (subH ℚ s 2) := by
  have ha := c.positive
  have e : c.band 0 = {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < c.R} := by simp [band]
  have u := RingBand.opened le_rfl ha c.lt e
  let B := {z : ℂ | c.a ≤ ‖z‖ ∧ ‖z‖ < c.R}
  have k : RingBand.Radial B c.a := by
    refine ⟨ha,fun z => norm_pos_iff.mp (ha.trans_le z.prop.1),
      fun w hw => ⟨hw.ge,hw.trans_lt c.lt⟩,?_⟩
    intro t z w hw
    change ‖w‖ ∈ Set.Ico c.a c.R
    rw [hw]
    exact (convex_Ico (𝕜 := ℝ) c.a c.R) (show c.a ∈ Set.Ico c.a c.R from ⟨le_rfl,c.lt⟩)
      (show ‖z.val‖ ∈ Set.Ico c.a c.R from z.prop)
      (sub_nonneg.mpr t.prop.2) t.prop.1 (sub_add_cancel _ _)
  let i : C(B,c.band 0) := ⟨fun z => ⟨z.val,e.ge ⟨ha.trans_le z.prop.1,z.prop.2⟩⟩,
    continuous_subtype_val.subtype_mk _⟩
  let l : C(s,B) := ⟨fun z => ⟨z.val.val,(hs z.val).mp z.prop,z.val.prop.2⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  have homeo : IsHomeomorph l := by
    refine isHomeomorph_iff_isEmbedding_surjective.mpr
      ⟨(IsEmbedding.of_comp_iff .subtypeVal).mp (show IsEmbedding
        (fun z : s => z.val.val) from (show IsEmbedding (fun z : c.band 0 => z.val)
          from IsEmbedding.subtypeVal).comp (show IsEmbedding (fun z : s => z.val) from IsEmbedding.subtypeVal)),
        fun z => ⟨⟨i z,(hs _).mpr z.prop.1⟩,rfl⟩⟩
  apply Cx.fiber.acyclic_iff.mpr
  intro n
  change Bijective (pullH ℚ (i.comp l) n)
  rw [pullH_comp]
  exact (pullH_bijective ℚ l homeo n).comp (u.restriction k i (fun _ => rfl) n)

end Corner

namespace Corners
variable (C : Corners p d D N) (hd : Involutive d) (e : ∀ x, p (d x) = p x)

private lemma pair_two (hd : Involutive d) (e : ∀ x, p (d x) = p x) (i : D × Bool) :
    Subsingleton (subH ℚ (C.side hd e i ⁻¹' C.P) 2) := by
  apply (C.c i.1).annulus_two
  intro w
  refine Iff.trans ?_ (C.first_criterion i.1 w)
  unfold side
  split
  · change d (C.first i.1 w).val ∈ C.A ↔ (C.first i.1 w).val ∈ C.A
    exact ⟨fun h => hd (C.first i.1 w).val ▸ C.invariant hd h,fun h => C.invariant hd h⟩
  · exact Iff.rfl

variable [T2Space X]
include hd e in
theorem cut_surjective : Surjective C.centralCut := by
  have := C.fin.to_subtype
  let restore : C(fiber C.clock 0,C.P) :=
    ⟨fun z => ⟨C.toPunct z,z.val.prop⟩,C.toPunct.continuous.subtype_mk _⟩
  intro x
  have m : pullH ℚ C.reset 1 x ∈ range (pullH ℚ (subVal C.P) 1) := by
    apply (exact_pullH_δH ℚ _ (show (1:ℤ)+1 = 2 from rfl) _).mp
    refine zero_local (C.side hd e) (C.side_open hd e) (C.side_disjoint hd e)
      ?_ (boundary C.P (pullH ℚ C.reset 1 x)) ?_
    · intro y
      rcases C.cover y.val with a|⟨i,o⟩
      · exact .inl (preimage_interior_subset_interior_preimage (subVal _).continuous a)
      exact .inr (C.side_reach hd e y o)
    intro i
    have := C.pair_two hd e i
    exact Subsingleton.elim _ _
  obtain ⟨y,hy⟩ := m
  refine ⟨y,?_⟩
  have q := congrArg (pullH ℚ restore 1) hy
  rw [← pullH_comp_apply,← pullH_comp_apply,show C.reset.comp restore = ContinuousMap.id _ from rfl,
    pullH_id] at q
  exact q

end Corners
end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.Corners.cut_surjective
end



/-! Vanishing periods at the retained nodes characterize extension of
a nearby class from the punctured central fibre after restriction. -/
noncomputable section
set_option maxHeartbeats 340000
namespace JSP1045.Prym.Near.Corners
open Set Function Filter _root_.Topology
open OAI.NumberTheory.Transcendence Betti MumfordTate.M
open scoped unitInterval
variable {X : Type} [TopologicalSpace X] [T2Space X] {p : C(X,ℂ)} {d : C(X,X)}
    {D N : Set X} (C : Corners p d D N) {V : Set ℂ}
    (hd : Involutive d) (e : ∀ x, p (d x) = p x)
local notation "𝓕" => 𝓝[>] (0:ℝ)

lemma small_sq : Tendsto (fun ε : ℝ => ε^2) 𝓕 𝓕 :=
  tendsto_nhdsWithin_iff.mpr ⟨((continuous_id.pow 2).tendsto' 0 0 (by simp)).mono_left
    nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun x e => pow_pos (show 0 < x from e) 2⟩

private lemma vanishes {Y : Type} [TopologicalSpace Y] (f : C(Y,X)) (W : Set X)
    (U : Set Y) (h : MapsTo f U W) {t : ℂ} (c : H p t)
    (k : pullH ℚ (subMap (subVal W) (mapsTo_preimage _ (fiber p t))) 1 c = 0) :
    pullH ℚ (subMap (subVal U) (mapsTo_preimage _ (fiber (p.comp f) t))) 1
      (along (p := p.comp f) (q := p) f (fun _ => rfl) t c) = 0 := by
  let j := subMap (subMap f h) (show MapsTo (subMap f h)
    (subVal U ⁻¹' fiber (p.comp f) t) (subVal W ⁻¹' fiber p t) from fun _ hx => hx)
  have m := congrArg (pullH ℚ j 1) k
  rw [← pullH_comp_apply,map_zero] at m
  unfold along
  rw [← pullH_comp_apply]
  exact m

include hd e in
theorem retained_test (h : Nodal p N) (hv : V ∈ 𝓝 (0:ℂ))
    (l : (N \ D : Set X) → LiftedLoop p)
    (hl : ∀ i : (N \ D : Set X), Meridian i.val (l i)) :
    ∀ᶠ ε : ℝ in 𝓕, ∀ (J : C.Comparison V (ε^2)) (c : H p (ε^2:ℝ)),
      (∀ i (g : ε ∈ Ico 0 (l i).r), loopValue ((l i).nearby g) c = 0) → c ∈ J.Q := by
  have hc := C.nodal h
  have := hc.finite.to_subtype
  let T := subVal C.A ⁻¹' N
  let inc (i : T) : (N \ D : Set X) := ⟨i.val.val,i.prop,fun m => disjoint_left.mp C.avoids i.val.prop m⟩
  choose W hw read using fun i : T => hl (inc i)
  obtain ⟨S,s,dj⟩ := hc.finite.t2_separation
  let U (i : T) := S i.val ∩ subVal C.A ⁻¹' interior (W i)
  let j (i : T) := subVal (U i)
  have emb (i : T) : IsOpenEmbedding (j i) :=
    IsOpen.isOpenEmbedding_subtypeVal ((s i).2.inter
      (isOpen_interior.preimage (subVal C.A).continuous))
  have dis : Pairwise fun i k => Disjoint (range (j i)) (range (j k)) := by
    intro i k ne
    exact (dj i.prop k.prop (fun e => ne (Subtype.ext e))).mono
      (by rintro _ ⟨z,rfl⟩;exact z.prop.1) (by rintro _ ⟨z,rfl⟩;exact z.prop.1)
  obtain ⟨D',hd',test⟩ := detect_many (Z := fun i => U i) C.clock hc.proper j emb dis
    (fun x hx miss => hc.move x hx fun m => miss ⟨x,m⟩
      ⟨⟨x,(s x).1,mem_interior_iff_mem_nhds.mpr (hw ⟨x,m⟩)⟩,rfl⟩)
  obtain ⟨D₀,h₀,adm⟩ := hc.admits
  obtain ⟨Z,hZ,cl,sub⟩ := exists_mem_nhds_isClosed_subset (inter_mem h₀ (inter_mem hv hd'))
  have step (i : T) : ∀ᶠ ε : ℝ in 𝓕, ε ∈ Ico 0 (l (inc i)).r := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (l (inc i)).pos)]
      with ε he le using ⟨le_of_lt he,le⟩
  filter_upwards [small_sq.eventually (adm Z (sub.trans inter_subset_left) hZ cl),
    eventually_all.mpr step,eventually_all.mpr read] with ε hε g re
  intro J c hk
  obtain ⟨b,hb⟩ := hε
  have k := J.cutSpec.shrink hb (fun _ z => (sub z).2.1)
  have hm := (sub hb.mem).2.2
  have ex : C.cut (ε^2:ℝ) c ∈ range (restrict C.clock D' hm) := by
    refine lift_of_zero _ _ (test _ hm 2 _ fun i => ?_)
    rw [boundary_pull]
    have w := re i (g i) (W i) (Subset.refl _) c (hk (inc i) _)
    rw [show pullH ℚ (subMap (j i) (mapsTo_preimage _ (fiber C.clock (ε^2:ℝ)))) 1
      (C.cut (ε^2:ℝ) c) = 0 from
      vanishes (subVal C.A) _ _ (fun _ m => interior_subset m.2) c w,map_zero]
  obtain ⟨x,hx⟩ := ex
  let y := Tube.res C.clock (show Z ⊆ D' from fun _ z => (sub z).2.2) x
  obtain ⟨z,eq⟩ := C.cut_surjective hd e (restrict C.clock Z k.zero y)
  refine ⟨z,?_⟩
  rw [Comparison.embed,LinearMap.comp_apply,eq,k.factor]
  unfold y
  rw [Tube.eval_res,hx]

end JSP1045.Prym.Near.Corners
#print axioms JSP1045.Prym.Near.Corners.retained_test
end



/-! Read the punctured part of the specialization by any lifted loop
whose centre avoids the deleted nodes. A smaller cut may be chosen
separately for each path, since the nearby relation is intrinsic. -/
noncomputable section
set_option maxHeartbeats 300000
namespace JSP1045.Prym.Near.LiftedLoop
open Set Function Filter _root_.Topology Metric
open OAI.NumberTheory.Transcendence Betti
open scoped unitInterval
variable {X : Type} [TopologicalSpace X] {p : C(X,ℂ)} {d : C(X,X)}
    {D N : Set X} (L : LiftedLoop p)
local notation "𝓕" => 𝓝[>] (0:ℝ)

def Clear (D : Set X) := ∀ i, L.f (L.zero,i) ∉ D

def coreMap (h : L.Clear D) : C(I,punct p D) :=
  ⟨fun t => ⟨_,(L.central t).prop,h t⟩,by
    change Continuous (fun t => (⟨L.f (L.zero,t),_⟩ : punct p D))
    fun_prop⟩

def core (h : L.Clear D) : Path (L.coreMap h 0) (L.coreMap h 0) :=
  ⟨L.coreMap h,rfl,Subtype.ext (L.edge L.zero).symm⟩

variable [T2Space X] (h : Nodal p N)
    (sw : ∀ x ∈ N, SwapChart p d x) (sub : D ⊆ N)

include h sw sub in
lemma outside (clear : L.Clear D) :
    ∃ (K : Corners p d D N) (M : LiftedLoop K.clock),
      ∃ le : M.r ≤ L.r, ∀ z t, (M.f (z,t)).val =
        L.f (⟨z.val,z.prop.1,lt_of_lt_of_le z.prop.2 le⟩,t) := by
  obtain ⟨U,o,l⟩ := h.finite.t2_separation
  let Z := range (fun t => L.f (L.zero,t))
  have closed : IsClosed Z := (isCompact_range (by fun_prop : Continuous (fun t => L.f (L.zero,t)))).isClosed
  have ne (i : D) : i.val ∈ Zᶜ := by
    rintro ⟨t,e⟩
    change L.f (L.zero,t) = i.val at e
    exact clear t (e.symm ▸ i.prop)
  choose c lim using fun i : D => (sw i (sub i.prop)).inside (U i ∩ Zᶜ)
    (inter_mem ((o i).2.mem_nhds (o i).1) (closed.isOpen_compl.mem_nhds (ne i)))
  have inc (i) := (lim i).trans inter_subset_left
  have only (i : D) (z : X) (hz : z ∈ (c i).outer) (m : z ∈ N) : z = i.val := by
    by_contra e
    exact disjoint_left.mp (l m (sub i.prop) e) (o z).1 (inc i hz)
  let K : Corners p d D N := ⟨h.finite.subset sub,sub,c,fun i k e =>
    (l (sub i.prop) (sub k.prop) (fun r => e (Subtype.ext r))).mono (inc i) (inc k),only⟩
  have m : ({L.zero} : Set _) ×ˢ (univ : Set I) ⊆ L.f ⁻¹' interior K.A := by
    rintro ⟨z,t⟩ ⟨e,_⟩
    change z = L.zero at e
    subst z
    rcases K.cover (L.f (L.zero,t)) with a|⟨i,b⟩
    · exact a
    exact False.elim ((lim i b).2 ⟨t,rfl⟩)
  obtain ⟨u,v,ou,_,hu,hv,t⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
    (isOpen_interior.preimage L.f.continuous) m
  obtain ⟨r,hr,ball⟩ := Metric.mem_nhds_iff.mp (ou.mem_nhds (hu rfl))
  let j : Ico 0 (min L.r r) → Ico 0 L.r := fun z => ⟨z.val,z.prop.1,(lt_min_iff.mp z.prop.2).1⟩
  have hj : Continuous j := by unfold j;fun_prop
  have valid (z : Ico 0 (min L.r r) × I) : L.f (j z.1,z.2) ∈ K.A := by
    refine interior_subset (t (show (j z.1,z.2) ∈ u ×ˢ v from ⟨ball ?_,hv (mem_univ _)⟩))
    change dist z.1.val 0 < r
    rw [Real.dist_eq,sub_zero,abs_of_nonneg z.1.prop.1]
    exact (lt_min_iff.mp z.1.prop.2).2
  let M : LiftedLoop K.clock :=
    ⟨_,lt_min L.pos hr,⟨fun z => ⟨_,valid z⟩,by fun_prop⟩,
      fun z => Subtype.ext (L.edge (j z)),fun z => L.time (j z)⟩
  exact ⟨K,M,min_le_left _ _,fun _ _ => rfl⟩

include h sw sub in
theorem rel_value (clear : L.Clear D) (hd : Involutive d) (e : ∀ x, p (d x) = p x)
    (A : Corners p d D N) {V : Set ℂ} (hv : V ∈ 𝓝 (0:ℂ)) :
    ∀ᶠ ε : ℝ in 𝓕, ∃ g : ε ∈ Ico 0 L.r, ∀ (J : A.Comparison V (ε^2)) (c : H p (ε^2:ℝ))
      (z : partH p D), J.Rel c z → loopValue (L.nearby g) c = loopValue (L.core clear) z := by
  obtain ⟨K,M,le,tie⟩ := L.outside h sw sub clear
  obtain ⟨W,hw,adm⟩ := K.comparison h hd sw
  have rep : M.Represents (Homeomorph.refl _) M.central := fun _ => rfl
  filter_upwards [Corners.small_sq.eventually (A.eventual_rel K h hd e hv hw),
    Corners.small_sq.eventually adm,LiftedLoop.Represents.value M rep hw] with ε rel a k
  obtain ⟨J'⟩ := a
  obtain ⟨g,read⟩ := k
  have gl : ε ∈ Ico 0 L.r := ⟨g.1,lt_of_lt_of_le g.2 le⟩
  refine ⟨gl,fun J c z w => ?_⟩
  have pick := read J'.cutSpec (K.centralCut z)
  have val := rel J J' c z w
  change J'.R (K.centralCut z) = K.cut (ε^2:ℝ) c at val
  change loopValue (M.nearby g) _ = loopValue M.central (K.centralCut z) at pick
  rw [val,Corners.cut,along,pullH_apply,loopValue_pull,Corners.centralCut,pullH_apply,
    loopValue_pull] at pick
  refine Eq.trans ?_ (pick.trans ?_)
  · exact DFunLike.congr_fun (loopValue_congr
      (fun t => Subtype.ext (tie ⟨ε,g⟩ t).symm)) c
  exact DFunLike.congr_fun (loopValue_congr (fun t => Subtype.ext (tie M.zero t))) z

end JSP1045.Prym.Near.LiftedLoop
#print axioms JSP1045.Prym.Near.LiftedLoop.rel_value
end



/-! Equations for the rational graph on the open curve. The circle
tests cut out its domain; the doubled path tests recover its value. -/
noncomputable section
set_option maxHeartbeats 350000
namespace JSP1045.Prym.Central
open AlgebraicGeometry CategoryTheory Function Set Matrix Filter _root_.Topology
open OAI.NumberTheory.Transcendence Betti Cell Groups
open Near Near.Corners Near.Corners.Comparison
open scoped unitInterval
local notation "𝓕" => 𝓝[>] (0:ℝ)

variable {M : Type} [TopologicalSpace M] [T2Space M] {p : C(M,ℂ)} {d : C(M,M)}
    {P N : Set M} {V : Set ℂ}
    (C : Corners p d P N) (hd : Involutive d) (e : ∀ x, p (d x) = p x)
    {m n : Type} [Fintype m] [Fintype n]
    {S : Scheme.{0}} {Y : SFT S} {U : Y.X.Line} {b : Y.X.Raw}
    (E : DoubleCover U (b^2)) (hb : U.Reg b) (y : S.pt ℂ)
    (h : (total E hb).pt y ≃ₜ punct p P)
    (deck : ∀ z, (h ((switch E hb).an y z)).val = d (h z).val)
    (θ : (n → ℚ) ≃ₗ[ℚ] (pair (glue E hb)).HB y ℚ 1)
    (nod : Nodal p N) (sw : ∀ x ∈ N, SwapChart p d x)
    (hv : V ∈ 𝓝 (0:ℂ))
    (G : (m → ℚ) → (n → ℚ) → Prop)
    (mark : ∀ ε : ℝ, C.Comparison V (ε^2) → ((m → ℚ) ≃ₗ[ℚ] minusSpace d e (ε^2)) → Prop)
    (avail : ∀ᶠ ε : ℝ in 𝓕, ∃ J φ, mark ε J φ ∧
      ∀ v w, G v w ↔ J.Rel (φ v).val (moved E hb y h (θ w)))

include hd nod sw hv avail in
theorem punctured_eval {v w} (hit : G v w)
    {a : m → ℚ} {L : LiftedLoop p} (clear : L.Clear P) (read : Measured e C mark a L) :
    a ⬝ᵥ v = loopValue (L.core clear) (moved E hb y h (θ w)) := by
  obtain ⟨ε,⟨J,φ,f,q⟩,r,g,t⟩ :=
    (avail.and (read.and (L.rel_value nod sw C.sub clear hd e C hv))).exists
  exact (r g J φ f v).trans (t J _ _ ((q v w).mp hit))

include hd nod deck hv avail in
theorem punctured_domain {v : m → ℚ}
    (a : (N \ P : Set M) → m → ℚ)
    (loops : ∀ i, ∃ L : LiftedLoop p, Meridian i.val L ∧ Measured e C mark (a i) L)
    (zero : ∀ i, a i ⬝ᵥ v = 0) : ∃ w, G v w := by
  have := (nod.finite.subset (show N \ P ⊆ N from diff_subset)).to_subtype
  choose l mer test using loops
  obtain ⟨ε,⟨J,φ,f,q⟩,r,t⟩ :=
    (avail.and ((C.retained_test hd e nod hv l mer).and (eventually_all.mpr test))).exists
  have mem := r J (φ v).val (fun i g => (t i g J φ f v).symm.trans (zero i))
  let u : J.Q := ⟨(φ v).val,mem⟩
  have neg := J.rho_anti hd e u ((in_minus e _).mp (φ v).prop)
  have im := (moved_spec E hb y h (C.switch hd e) (fun z => Subtype.ext (deck z))).2
  obtain ⟨z,hz⟩ := (im _).mpr neg
  refine ⟨θ.symm z,(q _ _).mpr ?_⟩
  rw [θ.apply_symm_apply,hz]
  exact J.rho_eq hd e u

variable [PathConnectedSpace (Y.pt y)] [Nonempty ((nodes (X := Y) E hb).pt y)]
    (a : (N \ P : Set M) → m → ℚ)
    (loops : ∀ i, ∃ L : LiftedLoop p, Meridian i.val L ∧ Measured e C mark (a i) L ∧
      ∃ c : L.Clear P, ∀ t, L.core c t = L.core c 0)
    (r : TestIndex E hb y → m → ℚ)
    (edges : ∀ i, ∃ L : LiftedLoop p, Measured e C mark (r i) L ∧
      ∃ c : L.Clear P, ∀ z : cohom ℚ (punct p P) 1,
        loopValue (L.core c) z = loopValue ((across E hb y i.2.2).map h.continuous) z)

include hd deck nod sw hv avail loops edges in
theorem punctured_iff (v : m → ℚ) (w : n → ℚ) :
    G v w ↔ (∀ i, a i ⬝ᵥ v = 0) ∧ (∀ i, r i ⬝ᵥ v = testForm E hb y i (θ w)) := by
  have read {u} (hit : G v u) (i) : r i ⬝ᵥ v = testForm E hb y i (θ u) := by
    obtain ⟨L,m,c,k⟩ := edges i
    rw [punctured_eval C hd e E hb y h θ nod sw hv G mark avail hit c m,k,
      moved,LinearMap.comp_apply,pullH_apply,loopValue_pull]
    exact DFunLike.congr_fun (loopValue_congr
      (q := across E hb y i.2.2) (fun _ => h.symm_apply_apply _)) _
  constructor
  · intro hit
    refine ⟨fun i => ?_,read hit⟩
    obtain ⟨L,_,m,c,k⟩ := loops i
    rw [punctured_eval C hd e E hb y h θ nod sw hv G mark avail hit c m]
    have eq := loopValue_congr (A := ℚ) (p := L.core c) (q := Path.refl (L.core c 0)) k
    rw [eq,loopValue_refl]
  rintro ⟨z,t⟩
  obtain ⟨u,hu⟩ := punctured_domain C hd e E hb y h deck θ nod hv G mark avail a
    (fun i => (loops i).imp fun _ k => ⟨k.1,k.2.1⟩) z
  have uw := θ.injective (detect E hb y (θ u) (θ w) (fun i => (read hu i).symm.trans (t i)))
  exact uw ▸ hu

end JSP1045.Prym.Central
#print axioms JSP1045.Prym.Central.punctured_iff
end





/-! Assemble the two types of rational rows on a fixed pair of windows. -/
noncomputable section
set_option maxHeartbeats 330000
namespace JSP1045.Prym.WholeCover
open AlgebraicGeometry CategoryTheory Scheme Function Set Filter _root_.Topology Matrix
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems Betti
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Near Near.Vary
open scoped unitInterval
variable {K J : Hall} {X : SchFT K.A} {L : X.X.Line} {s h : X.X.Raw}
    {W : BranchSystem L s h X.π} {u : Pass J K} {C : FreeBase (hallChart J) W.ι}
    (F : WholeCover W u C) {q : ℂ × I → (Sp C.Y.A).pt ℂ}
    {b : (Sp (MvPolynomial C.ι J.E)).pt ℂ} {y : C.forget.An b} (a : SectionAt (W := W) y)
    (origin : ∀ᶠ t in 𝓝 (0:ℂ), q (t,0) = (a.j t).val)
    (mot : Motion (Near.time C) q y.val)
    (K' : LoopKit F.totalTime F.curve.π.pt q F.totalFlip (F.centralNodesSet q))
    {U V : Set (F.curve.X.pt ℂ)} (ou : IsOpen U) (ov : IsOpen V)
    (all : F.centralNodesSet q ⊆ U ∪ V)

abbrev Varying := Vary.Loop F.totalTime F.curve.π.pt q

def FrozenEnd (G : F.Varying (q := q)) (l : LiftedLoop (F.proj a)) :=
  ∃ le : l.r ≤ G.r, ∀ u t, F.above a (l.f (u,t)) =
    G.f ((⟨u.val,u.prop.1,lt_of_lt_of_le u.prop.2 le⟩,0),t)

include origin mot ou ov all in
theorem ring_loops (i : F.singular a) :
    ∃ (G : F.Varying (q := q)) (l : LiftedLoop (F.proj a)),
      (G.Located K' U V ∨ G.Located K' V U) ∧ Meridian i.val l ∧ F.FrozenEnd a G l := by
  have e : F.proj a i.val = 0 := i.prop.1
  have m : F.above a i.val ∈ F.centralNodesSet q :=
    ⟨(F.above_eq a i.val).trans ((congrArg (fun z => (a.j z).val) e).trans
      origin.self_of_nhds.symm),i.prop.2⟩
  obtain ⟨T,R,r,k⟩ := K'.node _ m
  have cc : ∀ h, q (0,h) = q (0,0) := fun h => (mot.center h).trans (mot.center 0).symm
  have loop : ∃ G : F.Varying (q := q),
      (G.Located K' U V ∨ G.Located K' V U) ∧
      ∀ z t, G.f (z,t) = T.lift z.2 (Neck.mid z.1.val (2 * Real.pi * (t:ℝ))) := by
    rcases all m with hx|hx
    · obtain ⟨G,ok,t⟩ := circle_located (V := V) cc ou hx k r
      exact ⟨G,.inl ok,t⟩
    · obtain ⟨G,ok,t⟩ := circle_located (V := U) cc ov hx k r
      exact ⟨G,.inr ok,t⟩
  obtain ⟨G,ok,t⟩ := loop
  obtain ⟨l,le,eq⟩ := F.frozen a G origin
  exact ⟨G,l,ok,F.frozen_meridian a origin cc (fun _ => rfl) T e
    (fun v i => (eq v i).trans (t _ i)),le,eq⟩

end JSP1045.Prym.WholeCover
#print axioms JSP1045.Prym.WholeCover.ring_loops
end

noncomputable section
set_option maxHeartbeats 380000
namespace JSP1045.Prym.WholeCover
open AlgebraicGeometry CategoryTheory Scheme Function Set Filter _root_.Topology Matrix
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems Betti
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Near Near.Vary Near.Corners Near.Corners.Comparison Central
open scoped unitInterval
local notation "η" => algebraMap ℚ ℂ
local notation "𝓕" => 𝓝[>] (0:ℝ)
variable {K J : Hall} {X : SchFT K.A} {L : X.X.Line} {s h : X.X.Raw}
    {W : BranchSystem L s h X.π} {u : Pass J K} {C : FreeBase (hallChart J) W.ι}
    (F : WholeCover W u C) {q : ℂ × I → (Sp C.Y.A).pt ℂ}
    {b : (Sp (MvPolynomial C.ι J.E)).pt ℂ} {y : C.forget.An b} (a : SectionAt (W := W) y)
    (origin : ∀ᶠ t in 𝓝 (0:ℂ), q (t,0) = (a.j t).val)
    (mot : Motion (Near.time C) q y.val)
    (K' : LoopKit F.totalTime F.curve.π.pt q F.totalFlip (F.centralNodesSet q))
    {U V : Set (F.curve.X.pt ℂ)} (ou : IsOpen U) (ov : IsOpen V)
    (all : F.centralNodesSet q ⊆ U ∪ V)
    {T : Scheme.{0}} {Y : SFT T} {L' : Y.X.Line} {s' : Y.X.Raw}
    (D : DoubleCover L' (s'^2)) (ha : L'.Reg s') (t : T.pt ℂ)
    (g : (total D ha).pt t ≃ₜ fiber (F.proj a) 0)
    (deck : ∀ z, g ((switch D ha).an t z) =
      onLevel (U := {(0:ℂ)}) (F.exchange a) (F.exchange_proj a) (g z))

local notation "LP" => Vary.Loop F.totalTime F.curve.π.pt q
local notation "Z₀" => Center F.totalTime F.curve.π.pt q
local notation "coh" => minusSpace (F.exchange a) (F.exchange_proj a)

def Traces (i : TestIndex D ha t) (G : LP) :=
  ∃ f : C(I × I,Z₀), (∀ z, f (0,z) = G.central z) ∧
    (∀ z, f (1,z) = F.frozenView a origin (p := F.totalTime) (fun _ => rfl)
      (g (across D ha t i.2.2 z))) ∧
    ∀ z, f (z,0) = f (z,1)

variable (lifts : ∀ i : TestIndex D ha t, ∃ G : Vary.Loop F.totalTime F.curve.π.pt q,
      (G.Located K' U V ∨ G.Located K' V U) ∧ F.Traces a origin D ha t g i G)
    {n : Type} [Fintype n] [DecidableEq n]
    (read : Vary.Loop F.totalTime F.curve.π.pt q → (n → ℚ) → Prop)
    {E : Set (F.disk a)} {S : Set ℂ}
    (A : Corners (F.proj a) (F.exchange a) E (F.singular a))
    (m : ∀ ε : ℝ, A.Comparison S (ε^2) → ((n → ℚ) ≃ₗ[ℚ] minusSpace (F.exchange a) (F.exchange_proj a) (ε^2)) → Prop)
    (pairing : ∀ G : Vary.Loop F.totalTime F.curve.π.pt q, ∀ l : LiftedLoop (F.proj a), F.FrozenEnd a G l →
      ∃ r : n → ℚ, read G r ∧ Measured (F.exchange_proj a) A m r l)

def testedRows (U V : Set (F.curve.X.pt ℂ)) : Set (n → ℚ) :=
  {r | ∃ G : LP, (G.Located K' U V ∨ G.Located K' V U) ∧ read G r}

include origin lifts pairing in
theorem traced_rows (i : TestIndex D ha t) :
    ∃ (G : LP) (r : n → ℚ) (l : LiftedLoop (F.proj a)),
      (G.Located K' U V ∨ G.Located K' V U) ∧ F.Traces a origin D ha t g i G ∧
      read G r ∧ l.Represents g (across D ha t i.2.2) ∧ Measured (F.exchange_proj a) A m r l := by
  obtain ⟨G,ok,trace⟩ := lifts i
  obtain ⟨f,x,z,e⟩ := trace
  obtain ⟨l,rep,tie⟩ := F.frozen_test a G origin (fun _ => rfl) g
    (across D ha t i.2.2) f x z e
  obtain ⟨r,h,k⟩ := pairing G l tie
  exact ⟨G,r,l,ok,⟨f,x,z,e⟩,h,rep,k⟩

variable [PathConnectedSpace (Y.pt t)] [Nonempty ((nodes (X := Y) D ha).pt t)]
    [T2Space (F.disk a)] (nod : Nodal (F.proj a) (F.singular a))
    (sw : ∀ x ∈ F.singular a, SwapChart (F.proj a) (F.exchange a) x)
    (two : TwoComponents (F.proj a)) (hv : S ∈ 𝓝 (0:ℂ))
    (avail : ∀ᶠ ε : ℝ in 𝓕, ∃ J φ, m ε J φ)

include mot ou ov all origin lifts deck pairing nod sw two hv avail in
theorem separate_rows :
    ∀ v w : n → ℚ, (∀ i : F.testedRows K' read U V, i.val ⬝ᵥ v = i.val ⬝ᵥ w) → v = w := by
  refine separating D ha t g (F.exchange_proj a) deck nod sw two hv A m avail _ ?_ ?_
  · intro i
    obtain ⟨G,l,ok,h,tie⟩ := F.ring_loops a origin mot K' ou ov all i
    obtain ⟨r,e,j⟩ := pairing G l tie
    exact ⟨⟨r,G,ok,e⟩,l,h,j⟩
  intro i
  obtain ⟨G,r,l,ok,_,e,h,j⟩ := F.traced_rows a origin K' D ha t g lifts read A m pairing i
  exact ⟨⟨r,G,ok,e⟩,l,h,j⟩

include mot ou ov all origin lifts deck pairing nod sw two hv avail in
theorem slow_rows (u : ℝ → n → ℂ)
    (slow : ∀ G : LP, (G.Located K' U V ∨ G.Located K' V U) →
      ∀ r, read G r → Neck.Slow (fun ε => (η ∘ r) ⬝ᵥ u ε)) :
    ∀ i, Neck.Slow (fun ε => u ε i) := by
  have sep := F.separate_rows a origin mot K' ou ov all D ha t g deck lifts read A m
    pairing nod sw two hv avail
  refine Neck.Slow.by_rows (fun r : F.testedRows K' read U V => r.val) sep u ?_
  rintro ⟨r,G,ok,e⟩
  exact slow G ok r e

include origin lifts deck pairing nod sw two hv in
theorem unit_rows [DiscreteTopology ((nodes (X := Y) D ha).pt t)]
    (P : Matrix n n ℚ) (nil : P * P = 0)
    (χ : (nodes (X := Y) D ha).pt t → ℚ) (v : n → ℂ)
    (u : ℝ → n → ℂ)
    (lim : Tendsto (fun ε => u ε + Bank.radial (ε^2) • (P.map η *ᵥ u ε)) 𝓕 (𝓝 v))
    (mer : ∀ i, ∃ h : ℂ → ℂ, MeromorphicAt h 0 ∧ ∀ᶠ ε : ℝ in 𝓕,
      (P.map η *ᵥ u ε) i = h ((ε:ℂ)^2))
    (point : ∀ (i : TestIndex D ha t) (G : LP),
      (G.Located K' U V ∨ G.Located K' V U) → F.Traces a origin D ha t g i G →
      ∀ r, read G r → Tendsto (fun ε => (η ∘ r) ⬝ᵥ u ε) 𝓕
        (𝓝 (η (2 * (χ i.2.1 - χ i.1)))))
    {l : Type} {W' : Type} [AddCommGroup W'] [Module ℚ W']
    (rel : (n → ℚ) → (l → ℚ) → Prop)
    (forget : (l → ℚ) → W')
    (ready : ∀ᶠ ε : ℝ in 𝓕, ∃ J φ, m ε J φ ∧
      (∀ w, φ (P *ᵥ w) = J.logMinus (F.exchange_proj a) (φ w)) ∧
      ∀ x, (φ x).val = J.S (moved D ha t g (nodeClass D ha t χ)) →
        x ≠ 0 ∧ P *ᵥ x = 0 ∧ x ∈ P.mulVecLin.range ∧ ∃ w, rel x w ∧ w ≠ 0 ∧ forget w = 0) :
    ∃ (x : n → ℚ) (w : l → ℚ), v = η ∘ x ∧ x ≠ 0 ∧ P *ᵥ x = 0 ∧ x ∈ P.mulVecLin.range ∧
      rel x w ∧ w ≠ 0 ∧ forget w = 0 := by
  refine join_graph D ha t g (F.exchange_proj a) deck nod sw two hv A P χ v nil
    rel forget m ready ?_
  intro i
  obtain ⟨G,r,l,ok,tr,k,h,j⟩ := F.traced_rows a origin K' D ha t g lifts read A m pairing i
  have sq : P.map η * P.map η = 0 := by
    rw [← Matrix.map_mul,nil,Matrix.map_zero _ (map_zero _)]
  obtain ⟨ev,z⟩ := JSP1045.Prym.Graph.row_limit (P.map η) u v (η ∘ r) _ sq
    (point i G ok tr r k) lim mer JSP1045.Prym.Graph.squared_time
  exact ⟨r,l,h,ev,z,j⟩

end JSP1045.Prym.WholeCover
#print axioms JSP1045.Prym.WholeCover.slow_rows
#print axioms JSP1045.Prym.WholeCover.unit_rows
end



/-! Freeze circles at the retained nodes and paths doubled on the
open normalization. The resulting central homotopies stay punctured. -/
noncomputable section
set_option maxHeartbeats 330000
namespace JSP1045.Prym.WholeCover
open AlgebraicGeometry CategoryTheory Scheme Function Set Filter _root_.Topology Matrix
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems Betti
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Near Near.Vary
open scoped unitInterval
variable {K J : Hall} {X : SchFT K.A} {L : X.X.Line} {s h : X.X.Raw}
    {W : BranchSystem L s h X.π} {u : Pass J K} {C : FreeBase (hallChart J) W.ι}
    (F : WholeCover W u C) {q : ℂ × I → (Sp C.Y.A).pt ℂ}
    {b : (Sp (MvPolynomial C.ι J.E)).pt ℂ} {y : C.forget.An b} (a : SectionAt (W := W) y)
    (origin : ∀ᶠ t in 𝓝 (0:ℂ), q (t,0) = (a.j t).val)
    (mot : Motion (Near.time C) q y.val)
    (K' : LoopKit F.totalTime F.curve.π.pt q F.totalFlip (F.centralNodesSet q))
    {U V : Set (F.curve.X.pt ℂ)} (ou : IsOpen U) (ov : IsOpen V)
    (all : F.centralNodesSet q ⊆ U ∪ V)

variable {P : Set (F.disk a)}
open Central
local notation "LP" => Vary.Loop F.totalTime F.curve.π.pt q
local notation "view" => F.frozenView a origin (p := F.totalTime) (fun _ => rfl)
include origin mot ou in
theorem retained_circle (i : (F.singular a \ P : Set (F.disk a))) (u : F.above a i.val ∈ U) :
    ∃ (G : LP) (l : LiftedLoop (F.proj a)), G.Located K' U U ∧
      (∀ t, (G.central t).val = F.above a i.val) ∧ Meridian i.val l ∧ F.FrozenEnd a G l ∧
      ∃ h : l.Clear P, ∀ t, l.core h t = l.core h 0 := by
  have e : F.proj a i.val = 0 := i.prop.1.1
  have m : F.above a i.val ∈ F.centralNodesSet q :=
    ⟨(F.above_eq a i.val).trans ((congrArg (fun z => (a.j z).val) e).trans
      origin.self_of_nhds.symm),i.prop.1.2⟩
  obtain ⟨T,R,r,k⟩ := K'.node _ m
  have cc : ∀ h, q (0,h) = q (0,0) := fun h => (mot.center h).trans (mot.center 0).symm
  obtain ⟨G,ok,t⟩ := circle_located (V := U) cc ou u k r
  obtain ⟨l,le,eq⟩ := F.frozen a G origin
  have zero (j : I) : (G.central j).val = F.above a i.val := by
    refine (t G.zero j).trans ?_
    change T.lift 0 (Neck.mid 0 _) = _
    have mid (t : ℝ) : Neck.mid 0 t = 0 := by ext <;> simp [Neck.mid,circleMap]
    rw [mid,T.center]
  have val (j : I) : l.f (l.zero,j) = i.val := by
    have z : (l.central j : fiber (F.proj a) 0) = ⟨i.val,e⟩ := by
      apply (view).injective
      apply Subtype.ext
      exact (eq l.zero j).trans (zero j)
    exact congrArg Subtype.val z
  have clear : l.Clear P := fun j => (val j).symm ▸ i.prop.2
  exact ⟨G,l,ok,zero,F.frozen_meridian a origin cc (fun _ => rfl) T e
    (fun v i => (eq v i).trans (t _ i)),⟨le,eq⟩,clear,
    fun j => Subtype.ext ((val j).trans (val 0).symm)⟩

variable {Y : Type} [TopologicalSpace Y] (g : Y ≃ₜ punct (F.proj a) P)

include origin in
theorem open_trace {w : Y} (γ : Path w w) (G : LP) (f : C(I × I,Y))
    (start : ∀ t, F.above a (g (f (0,t))).val = (G.central t).val)
    (stop : ∀ t, f (1,t) = γ t) (edge : ∀ t, f (t,0) = f (t,1)) :
    ∃ l : LiftedLoop (F.proj a), F.FrozenEnd a G l ∧
      ∃ c : l.Clear P, ∀ z : cohom ℚ (punct (F.proj a) P) 1,
        loopValue (l.core c) z = loopValue (γ.map g.continuous) z := by
  obtain ⟨l,le,eq⟩ := F.frozen a G origin
  have h (t : I) : (g (f (0,t))).val = l.f (l.zero,t) := by
    have k : (⟨(g (f (0,t))).val,(g (f (0,t))).prop.1⟩ : fiber (F.proj a) 0) = l.central t := by
      apply (view).injective
      apply Subtype.ext
      exact (start t).trans (eq l.zero t).symm
    exact congrArg Subtype.val k
  have c : l.Clear P := fun t => h t ▸ (g (f (0,t))).prop.2
  exact ⟨l,⟨le,eq⟩,c,loop_strip _ _ ((⟨g,g.continuous⟩ : C(Y,punct (F.proj a) P)).comp f)
    (fun t => Subtype.ext (h t)) (fun t => congrArg g (stop t))
    (fun t => congrArg g (edge t))⟩

end JSP1045.Prym.WholeCover
#print axioms JSP1045.Prym.WholeCover.retained_circle
#print axioms JSP1045.Prym.WholeCover.open_trace
end


/-! The two families of rational equations in the very same coordinates
that measure the lifted loops in the new family. -/
noncomputable section
set_option maxHeartbeats 330000
namespace JSP1045.Prym.WholeCover
open AlgebraicGeometry CategoryTheory Scheme Function Set Filter _root_.Topology Matrix
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems Betti
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Near Near.Vary
open scoped unitInterval
variable {K J : Hall} {X : SchFT K.A} {L : X.X.Line} {s h : X.X.Raw}
    {W : BranchSystem L s h X.π} {u : Pass J K} {C : FreeBase (hallChart J) W.ι}
    (F : WholeCover W u C) {q : ℂ × I → (Sp C.Y.A).pt ℂ}
    {b : (Sp (MvPolynomial C.ι J.E)).pt ℂ} {y : C.forget.An b} (a : SectionAt (W := W) y)
    (origin : ∀ᶠ t in 𝓝 (0:ℂ), q (t,0) = (a.j t).val)
    (mot : Motion (Near.time C) q y.val)
    (K' : LoopKit F.totalTime F.curve.π.pt q F.totalFlip (F.centralNodesSet q))
    {U V : Set (F.curve.X.pt ℂ)} (ou : IsOpen U) (ov : IsOpen V)
    (all : F.centralNodesSet q ⊆ U ∪ V)

variable {P : Set (F.disk a)}
open Central
local notation "LP" => Vary.Loop F.totalTime F.curve.π.pt q
local notation "view" => F.frozenView a origin (p := F.totalTime) (fun _ => rfl)
open Near.Corners Near.Corners.Comparison
variable {T : Scheme.{0}} {Y : SFT T} {L' : Y.X.Line} {s' : Y.X.Raw}
    (D : DoubleCover L' (s'^2)) (ha : L'.Reg s') (t : T.pt ℂ)
    (g : (total D ha).pt t ≃ₜ punct (F.proj a) P)
    (deck : ∀ z, (g ((switch D ha).an t z)).val = F.exchange a (g z).val)
    {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (θ : (n → ℚ) ≃ₗ[ℚ] (Cell.pair (glue D ha)).HB t ℚ 1)
    (read : Vary.Loop F.totalTime F.curve.π.pt q → (m → ℚ) → Prop)
    {S : Set ℂ}
    (A : Corners (F.proj a) (F.exchange a) P (F.singular a))
    (mark : ∀ ε : ℝ, A.Comparison S (ε^2) →
      ((m → ℚ) ≃ₗ[ℚ] minusSpace (F.exchange a) (F.exchange_proj a) (ε^2)) → Prop)
    (pairing : ∀ G : Vary.Loop F.totalTime F.curve.π.pt q,
      ∀ l : LiftedLoop (F.proj a), F.FrozenEnd a G l →
        ∃ r : m → ℚ, read G r ∧ Measured (F.exchange_proj a) A mark r l)
    [PathConnectedSpace (Y.pt t)] [Nonempty ((nodes (X := Y) D ha).pt t)]
    [T2Space (F.disk a)] (nod : Nodal (F.proj a) (F.singular a))
    (sw : ∀ x ∈ F.singular a, SwapChart (F.proj a) (F.exchange a) x)
    (inv : Involutive (F.exchange a)) (hv : S ∈ 𝓝 (0:ℂ))
    (rel : (m → ℚ) → (n → ℚ) → Prop)
    (avail : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ J φ, mark ε J φ ∧
      ∀ v w, rel v w ↔ J.Rel (φ v).val (moved D ha t g (θ w)))
local notation "ret" => (F.singular a \ P : Set (F.disk a))
local notation "idx" => TestIndex D ha t

def OpenTrace (i : idx) (G : LP) :=
  ∃ f : C(I × I,(total D ha).pt t),
    (∀ z, F.above a (g (f (0,z))).val = (G.central z).val) ∧
    (∀ z, f (1,z) = across D ha t i.2.2 z) ∧ ∀ z, f (z,0) = f (z,1)

include origin mot ou pairing nod sw inv hv deck avail in
theorem open_criterion (cover : ∀ i : ret, F.above a i.val ∈ U)
    (lifts : ∀ i : idx, ∃ G : LP, G.Located K' U U ∧ F.OpenTrace a D ha t g i G) :
    ∃ (a₀ : ret → m → ℚ) (r : idx → m → ℚ) (β : idx → n → ℚ),
      (∀ v w, rel v w ↔ (∀ i, a₀ i ⬝ᵥ v = 0) ∧ ∀ i, r i ⬝ᵥ v = β i ⬝ᵥ w) ∧
      (∀ i, ∃ G : LP, G.Located K' U U ∧ read G (a₀ i) ∧
        ∀ z, (G.central z).val = F.above a i.val) ∧
      (∀ i, ∃ G : LP, G.Located K' U U ∧ read G (r i) ∧ F.OpenTrace a D ha t g i G) ∧
      ∀ i w, β i ⬝ᵥ w = 2 * relValue ((glue D ha).an t) i.2.2 (pairB t ℚ 1 (glue D ha) (θ w)) := by
  have rings (i : ret) :
      ∃ (v : m → ℚ) (G : LP) (l : LiftedLoop (F.proj a)),
        G.Located K' U U ∧ read G v ∧ (∀ z, (G.central z).val = F.above a i.val) ∧
        Meridian i.val l ∧ Measured (F.exchange_proj a) A mark v l ∧
        ∃ h : l.Clear P, ∀ z, l.core h z = l.core h 0 := by
    obtain ⟨G,l,k,h,mer,tie,clear⟩ := F.retained_circle a origin mot K' ou i (cover i)
    obtain ⟨v,r,s⟩ := pairing G l tie
    exact ⟨v,G,l,k,r,h,mer,s,clear⟩
  have acrosses (i : idx) :
      ∃ (v : m → ℚ) (G : LP) (l : LiftedLoop (F.proj a)),
        G.Located K' U U ∧ read G v ∧ F.OpenTrace a D ha t g i G ∧
        Measured (F.exchange_proj a) A mark v l ∧
        ∃ h : l.Clear P, ∀ w : partH (F.proj a) P,
          loopValue (l.core h) w = loopValue ((across D ha t i.2.2).map g.continuous) w := by
    obtain ⟨G,k,f,h,h',e⟩ := lifts i
    obtain ⟨l,tie,eval⟩ := F.open_trace a origin g (across D ha t i.2.2) G f h h' e
    obtain ⟨v,r,s⟩ := pairing G l tie
    exact ⟨v,G,l,k,r,⟨f,h,h',e⟩,s,eval⟩
  choose a₀ G l loc m₀ z₀ mer cm cl using rings
  choose r H u ok m₁ tr cr cu using acrosses
  let L (i : idx) := (testForm D ha t i).comp θ.toLinearMap
  let β (i : idx) := fun j => L i (Pi.basisFun ℚ n j)
  have eq (i : idx) (w : n → ℚ) : β i ⬝ᵥ w = testForm D ha t i (θ w) :=
    AntiMarking.row_dot_eval _ (L i) (fun _ => rfl) w
  refine ⟨a₀,r,β,?_,fun i => ⟨G i,loc i,m₀ i,z₀ i⟩,fun i => ⟨H i,ok i,m₁ i,tr i⟩,?_⟩
  · intro v w
    simp only [eq]
    exact punctured_iff A inv (F.exchange_proj a) D ha t g deck θ nod sw hv rel mark avail a₀
      (fun i => ⟨l i,mer i,cm i,cl i⟩) r (fun i => ⟨u i,cr i,cu i⟩) v w
  intro i w
  exact (eq i w).trans (across_value D ha t i.2.2 (θ w))

end JSP1045.Prym.WholeCover
#print axioms JSP1045.Prym.WholeCover.open_criterion
end
