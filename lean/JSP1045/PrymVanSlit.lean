/-
SPDX-License-Identifier: Apache-2.0
Adapts two lemma suites by OpenAI and contributors,
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/MumfordTate/M/MonoPuncture.lean
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/MumfordTate/M/MonoSlit.lean
Changes for JSP1045: transfer the slit argument to a pencil with only
H¹-surjectivity on the total space, specialize the liveness alternative
to the case of a family of curves.
-/
import JSP1045.PrymVanKernel
import OAI.NumberTheory.Transcendence.MumfordTate.M.MonoSlit

noncomputable section
namespace JSP1045.Prym.Vanishing.PencilH1
open OAI.NumberTheory.Transcendence MumfordTate.M
open Set Function Filter Topology Betti Pencil Milnor Curves Plane VanPacket Slit
open scoped unitInterval

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    {F : VanPacket X (B × ℂ)} {s : B} {N : Set (F.PB s)} {a b : F.good}
    {U V : Set ℂ} {n : ℤ}

variable (p : PencilH1 F s N)

abbrev holes (_ : PencilH1 F s N) : Set ℂ := F.pr s '' N

lemma finite : p.holes.Finite :=
  p.cofinite.subset (by rintro _ ⟨z,hz,rfl⟩; exact p.toIsPencil.bad z hz)

lemma avoid (ha : F.Over s U a) : F.Over s (U \ p.holes) a :=
  ⟨ha.eq,ha.mem,by
    rintro ⟨z,hz,e⟩
    apply p.bad _ hz
    change line s (F.pr s z) ∈ _
    rw [e,ha.base_eq]
    exact a.2⟩

def Wins (n : ℤ) (U : Set ℂ) : Prop :=
  ∀ a, ∀ ha : F.Over s U a, Surjective ((p.avoid ha).eval n)

lemma wins (u : Region U) (ha : F.Over s U a)
    (surj : Surjective ((p.avoid ha).eval n)) :
    p.Wins n U := by
  intro b hb y
  obtain ⟨l,hl⟩ := p.path u ha hb
  obtain ⟨y,rfl⟩ := (F.bijective_pullH_route ℚ n l).2 y
  obtain ⟨x,rfl⟩ := surj y
  exact ⟨x, ((p.avoid ha).horizontal (p.avoid hb) l (fun i => p.avoid (hl i)) x).symm⟩

lemma eval_bijective (u : Region U) (dis : Disjoint U p.holes) (ha : F.Over s U a)
    (n : ℤ) : Bijective (ha.eval n) :=
  p.clean_abs dis ha (.convex u.convex _) n

lemma joins (n : ℤ) : Joins (p.Wins n) p.holes := by
  intro U V u v r dis hu hv
  rcases U.eq_empty_or_nonempty with rfl|nu
  · rwa [empty_union]
  rcases V.eq_empty_or_nonempty with rfl|nv
  · rwa [union_empty]
  obtain ⟨a,ha⟩ := p.exists_over (u.inter v) (u.crossing v r nu nv)
  have h := ha.mono inter_subset_left
  apply p.wins r (h.mono subset_union_left)
  intro z
  obtain ⟨x,ex⟩ := hu a h z
  obtain ⟨y,ey⟩ := hv a (ha.mono inter_subset_right) z
  let S := (U \ p.holes) ∩ (V \ p.holes)
  have eq : S = U ∩ V :=
    Subset.antisymm (fun _ hm => ⟨hm.1.1,hm.2.1⟩) fun _ hm =>
      ⟨⟨hm.1,disjoint_left.mp dis hm⟩,hm.2,disjoint_left.mp dis hm⟩
  have hs : F.Over s S a := eq.symm ▸ ha
  have sub : U \ p.holes ⊆ (U ∪ V) \ p.holes :=
    sdiff_subset_sdiff_left subset_union_left
  obtain ⟨w,hw⟩ := F.glue s (u.isOpen.sdiff p.finite.isClosed)
    (v.isOpen.sdiff p.finite.isClosed)
    sub (sdiff_subset_sdiff_left subset_union_right) (union_sdiff_distrib ..).subset
    (x := x) (y := y)
    ((p.eval_bijective (eq.symm ▸ u.inter v) (eq.symm ▸ dis) hs n).1 (by
      rw [hs.eval_restr,hs.eval_restr,ex,ey]))
  exact ⟨w, by rw [← (p.avoid h).eval_restr sub,hw,ex]⟩

lemma wins_univ (n : ℤ)
    (near : ∀ z ∈ p.holes, ∃ D ∈ 𝓝 z, p.Wins n D) :
    p.Wins n univ := by
  refine Plane.cut _ _ p.finite ?_ ?_ (p.joins n) .univ
  · intro U u dis a ha
    have e : U \ p.holes = U := sdiff_eq_left.mpr dis
    exact (p.eval_bijective (by rwa [e]) (by rwa [e]) (p.avoid ha) n).2
  · intro z hz
    obtain ⟨D,d,h⟩ := near z hz
    refine ⟨D,d,fun U sub _ _ a ha x => ?_⟩
    obtain ⟨y,rfl⟩ := h a (ha.mono sub) x
    exact ⟨_, (p.avoid ha).eval_restr (sdiff_subset_sdiff_left sub) y⟩

variable {z : ℂ} {D : Set ℂ}
    (r : Region D) (dis : Disjoint (D \ {z}) p.holes)
    {ε : ℝ} (m : Meridian F.good (line s z) ε)
    (hm : ∀ i, F.Over s (D \ {z}) (m.circle i))

include r dis hm

lemma slit_surjective (ha : F.Over s (D \ {z}) m.base)
    (triv : ∀ x, pullH ℚ (F.route m.circle) n x = x) :
    Surjective (ha.eval n) := by
  -- Prepare arc surjectivity at the poles.
  have hn (i) : F.Over s (north z D) (m.circle (top i)) := by
    refine ⟨rfl,north_mem (hm (top i)).mem ?_⟩
    change z.im ≤ (z + spin ε _).im
    simpa [spin_top] using mul_nonneg (phase_im i) m.pos.le
  have hs (i) : F.Over s (south z D) (m.circle (bot i)) := by
    refine ⟨rfl,south_mem (hm (bot i)).mem ?_⟩
    change (z + spin ε _).im ≤ z.im
    simpa [spin_bot] using mul_nonneg (phase_im i) m.pos.le
  have dn := dis.mono_left (north_sub z D)
  have ds := dis.mono_left (south_sub z D)
  have bn := p.clean_abs dn (hn mid)
    (collapses z D r (reg_upper z).convex _ (by
      change (z + spin ε _).re = _
      simp [spin_top,phase_mid])) n
  have bs := p.clean_abs ds (hs mid)
    (collapses z D r (reg_lower z).convex _ (by
      change (z + spin ε _).re = _
      simp [spin_bot,phase_mid])) n
  have ae : F.Over s (east z D) m.base :=
    ⟨rfl,ha.mem.1,show z.re < (z + ε).re by simpa using m.pos⟩
  have aw : F.Over s (west z D) (m.circle mid) :=
    ⟨rfl,(hm mid).mem.1,show (z + spin ε mid).re < z.re by simpa [spin_mid] using m.pos⟩
  -- Lift over each slit region.
  intro c
  obtain ⟨v,v0,v1⟩ := probe_ends m.circle c
  rw [triv] at v1
  obtain ⟨x,hx⟩ := arc _ v top hn ⟨mid,bn.2⟩
  obtain ⟨y,hy⟩ := arc _ v bot hs ⟨mid,bs.2⟩
  have an := (ae.mono (east_sub z D)).mono inter_subset_left
  have en : an.eval n x = c := (hx 0 zero_top _ m.circle.source an).trans v0
  have compat : F.restr s (show both z D ⊆ _ from inter_subset_left) n x =
      F.restr s inter_subset_right n y := by
    have re := reg_east z D r
    have rw' := reg_west z D r
    apply F.joint_inj s re.isOpen rw'.isOpen (east_sub z D) (west_sub z D)
      (both_cover z D) (both_dis z D)
    · apply (p.eval_bijective re
        (dn.mono_left ((east_sub z D).trans inter_subset_left)) ae n).1
      simp only [Over.eval_restr,en,hy 1 one_bot _ m.circle.target,v1]
    · apply (p.eval_bijective rw'
        (dn.mono_left ((west_sub z D).trans inter_subset_left)) aw n).1
      simp only [Over.eval_restr,hx mid mid_top _ rfl,hy mid mid_bot _ rfl]
  obtain ⟨w,hw⟩ := F.glue s (open_wedge z D r (reg_upper z).isOpen)
    (open_wedge z D r (reg_lower z).isOpen)
    (north_sub z D) (south_sub z D) cover compat
  exact ⟨w, by rw [← an.eval_restr (north_sub z D),hw,en]⟩

omit r dis hm

lemma puncture (n : ℤ)
    (triv : ∀ z ∈ p.holes, ∀ ε, ∀ m : Meridian F.good (line s z) ε,
      ∀ x, pullH ℚ (F.route m.circle) n x = x) :
    p.Wins n univ := by
  apply p.wins_univ
  intro z hz
  obtain ⟨t,ht,eq⟩ := hz
  obtain ⟨r,pos,sub⟩ := Metric.isOpen_iff.mp
    (p.finite.sdiff (t := {z})).isClosed.isOpen_compl z (fun h => h.2 rfl)
  let D := Metric.ball z r
  have reg : Region D := ⟨convex_ball z r,Metric.isOpen_ball⟩
  have nh : D ∈ 𝓝 z := Metric.ball_mem_nhds z pos
  have dis : Disjoint (D \ {z}) p.holes :=
    disjoint_left.mpr fun w h k => sub h.1 ⟨k,h.2⟩
  refine ⟨D,nh,?_⟩
  have mem : z ∈ p.holes := ⟨t,ht,eq⟩
  obtain ⟨ε,-,m,hm⟩ := eq ▸ p.circle ht (U := D) (by rwa [eq]) pos
  have ha : F.Over s D m.base := m.circle.source ▸ hm 0
  have sh : D \ p.holes ⊆ D \ {z} := sdiff_subset_sdiff_right (singleton_subset_iff.mpr mem)
  apply p.wins reg ha
  intro c
  obtain ⟨x,rfl⟩ := p.slit_surjective reg dis m
    (fun i => (p.avoid (hm i)).mono sh) ((p.avoid ha).mono sh) (triv z mem ε m) c
  exact ⟨_,(p.avoid ha).eval_restr sh x⟩

/-- If trivial relative action implies trivial absolute action,
then either we have PL liveness or else every fiber class extends
to the pencil with nodal fibers deleted. -/
lemma alternative (n : ℤ)
    (detect : ∀ a, ∀ q : Path a a, (∀ x, F.tr ℚ 2 (.mk q) x = x) →
      ∀ y, pullH ℚ (F.route q) n y = y) :
    p.Live ∨ p.Wins n univ := by
  refine or_iff_not_imp_left.mpr fun h => p.puncture n ?_
  unfold Live at h
  push Not at h
  obtain ⟨z,hz,ε,m,hm⟩ := h
  rintro _ ⟨y,hy,rfl⟩ δ l
  apply detect
  obtain ⟨k,r,pos,near⟩ := p.links y z hy hz
  obtain ⟨g,e⟩ := l.conjugate m k r pos near
  intro x
  change F.tr ℚ 2 l.loop x = x
  apply (F.tr ℚ 2 g).injective
  rw [← tr_trans_apply,← e,tr_trans_apply,hm]

end JSP1045.Prym.Vanishing.PencilH1
#print axioms JSP1045.Prym.Vanishing.PencilH1.alternative
