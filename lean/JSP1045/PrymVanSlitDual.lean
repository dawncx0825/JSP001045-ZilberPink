import JSP1045.PrymVanDual
import Mathlib.Topology.Subpath

/-! The dual of a quotient has no local obstruction to extension over
a puncture exactly when its test is fixed by the meridian there. -/
noncomputable section
namespace JSP1045.Prym.Vanishing.PencilH1
open OAI.NumberTheory.Transcendence MumfordTate.M
open Set Function Filter Topology Betti Pencil Milnor Curves Plane VanPacket Slit
open Path.Homotopic.Quotient
open scoped unitInterval

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    {F : VanPacket X (B × ℂ)} {s : B} {N : Set (F.PB s)} {a b c : F.good}
    {U V W : Set ℂ} {φ : kernel F c → ℚ}

lemma paths_collapse (ha : F.Over s U a)
    (cl : Support.ExhaustiblyCollapses (⟨_,ha.mem⟩ : U))
    (ok : U ⊆ line s ⁻¹' F.good)
    (x y : F.good) (hx : F.Over s U x) (hy : F.Over s U y) :
    ∃ q : Path x y, ∀ i, F.Over s U (q i) := by
  let u : U := ⟨_,hx.mem⟩
  let v : U := ⟨_,hy.mem⟩
  obtain ⟨T,t,sub,-,h⟩ := cl {u,v} (isCompact_singleton.insert u)
  have := h.contractibleSpace
  let r := PathConnectedSpace.somePath (⟨u,sub (by simp)⟩ : T) ⟨v,sub (by simp)⟩
  let z (i) := (r i).val
  refine ⟨⟨⟨fun i => ⟨line s (z i).val,ok (z i).prop⟩,by unfold z;fun_prop⟩,?_,?_⟩,
    fun i => ⟨rfl,(z i).prop⟩⟩
  · apply Subtype.ext
    change line s (r 0).val.val = _
    rw [r.source]
    exact hx.base_eq
  · apply Subtype.ext
    change line s (r 1).val.val = _
    rw [r.target]
    exact hy.base_eq

variable (p : PencilH1 F s N)
include p

lemma reads_collapse (ha : F.Over s U a)
    (cl : Support.ExhaustiblyCollapses (⟨_,ha.mem⟩ : U))
    (ok : U ⊆ line s ⁻¹' F.good) : Reads F s φ U := by
  have d : Disjoint U p.holes := by
    refine disjoint_left.mpr ?_
    rintro z hz ⟨t,ht,rfl⟩
    exact p.bad _ ht (ok hz)
  have path := paths_collapse ha cl ok
  refine reads_clean ?_ path
  intro y hy
  obtain ⟨q,hq⟩ := path a y ha hy
  have e : (fun x => pullH ℚ (F.route q) 1 (ha.eval 1 x)) = hy.eval 1 :=
    funext (ha.horizontal hy q hq)
  rw [← e]
  exact (F.bijective_pullH_route ℚ 1 q).comp (p.clean_abs d ha cl 1)

variable {z : ℂ} {D : Set ℂ} {ε : ℝ} (m : Meridian F.good (line s z) ε)

omit p in
lemma semicircles (hm : ∀ i, F.Over s (D \ {z}) (m.circle i)) :
    ∃ (q : Path m.base (m.circle mid)) (r : Path (m.circle mid) m.base),
      (∀ i, F.Over s (north z D) (q i)) ∧ (∀ i, F.Over s (south z D) (r i)) ∧
      (Path.Homotopic.Quotient.mk q).trans (Path.Homotopic.Quotient.mk r) = m.loop := by
  refine ⟨(m.circle.subpath 0 mid).cast m.circle.source.symm rfl,
    (m.circle.subpath mid 1).cast rfl m.circle.target.symm,?_,?_,?_⟩
  · intro i
    have e : Set.Icc.convexComb (0 : I) mid i = top i := by
      ext; simp [Set.Icc.convexComb,top,mid]; ring
    change F.Over s _ (m.circle (Set.Icc.convexComb 0 mid i))
    rw [e]
    refine ⟨rfl,north_mem (hm (top i)).mem ?_⟩
    change z.im ≤ (z + spin ε _).im
    simpa [spin_top] using mul_nonneg (phase_im i) m.pos.le
  · intro i
    have e : Set.Icc.convexComb mid (1 : I) i = bot i := by
      ext; simp [Set.Icc.convexComb,bot,mid]; ring
    change F.Over s _ (m.circle (Set.Icc.convexComb mid 1 i))
    rw [e]
    refine ⟨rfl,south_mem (hm (bot i)).mem ?_⟩
    change (z + spin ε _).im ≤ z.im
    simpa [spin_bot] using mul_nonneg (phase_im i) m.pos.le
  · rw [← mk_trans,← Path.cast_trans,mk_cast,mk_trans,
      Path.Homotopic.mk_subpath_trans_mk_subpath,Path.subpath_zero_one,mk_cast,Path.Homotopic.Quotient.cast_cast, Path.Homotopic.Quotient.cast_rfl_rfl]
    rfl

lemma reads_slit (bad : line s z ∉ F.good) (r : Region D) (ok : D \ {z} ⊆ line s ⁻¹' F.good)
    (hm : ∀ i, F.Over s (D \ {z}) (m.circle i))
    (triv : ∀ g : πpath m.base c, ∀ x,
      φ (action g (action m.loop x)) = φ (action g x)) :
    Reads F s φ D := by
  have hn (i) : F.Over s (north z D) (m.circle (top i)) := by
    refine ⟨rfl,north_mem (hm (top i)).mem ?_⟩
    change z.im ≤ (z + spin ε _).im
    simpa [spin_top] using mul_nonneg (phase_im i) m.pos.le
  have hs (i) : F.Over s (south z D) (m.circle (bot i)) := by
    refine ⟨rfl,south_mem (hm (bot i)).mem ?_⟩
    change (z + spin ε _).im ≤ z.im
    simpa [spin_bot] using mul_nonneg (phase_im i) m.pos.le
  have ha : F.Over s (D \ {z}) m.base := m.circle.source ▸ hm 0
  have ae : F.Over s (east z D) m.base :=
    ⟨rfl,ha.mem.1,show z.re < (z + ε).re by simpa using m.pos⟩
  have aw : F.Over s (west z D) (m.circle mid) :=
    ⟨rfl,(hm mid).mem.1,show (z + spin ε mid).re < z.re by simpa [spin_mid] using m.pos⟩
  refine reads_of_paths (fun _ => p.path r (ha.mono sdiff_subset)) ?_
  intro g
  have hn' := p.reads_collapse (φ := φ) (hn mid)
    (collapses z D r (reg_upper z).convex _ (by
      change (z + spin ε _).re = _
      simp [spin_top,phase_mid])) ((north_sub z D).trans ok)
  have hs' := p.reads_collapse (φ := φ) (hs mid)
    (collapses z D r (reg_lower z).convex _ (by
      change (z + spin ε _).re = _
      simp [spin_bot,phase_mid])) ((south_sub z D).trans ok)
  have hb := ae.mono (east_sub z D)
  obtain ⟨L,f,e⟩ := hn' m.base (hb.mono inter_subset_left) g
  obtain ⟨M,t,i⟩ := hs' m.base (hb.mono inter_subset_right) g
  have w : L (m.circle mid) = M (m.circle mid) := by
    obtain ⟨q,k,hq,hk,eq⟩ := semicircles m hm
    ext x
    obtain ⟨y,rfl⟩ := (action (F := F) (.mk q)).surjective x
    rw [f q hq,← t k hk,e,i,← action_trans (.mk q) (.mk k),eq,triv]
  have eq (b) (h : F.Over s (both z D) b) : L b = M b := by
    rcases both_cover z D h.mem with l|l
    · obtain ⟨q,hq⟩ := p.path (reg_east z D r) ae ⟨h.eq,l⟩
      exact f.along t q (fun j => (hq j).mono (east_sub z D)) ((funext e).trans (funext i).symm)
    · obtain ⟨q,hq⟩ := p.path (reg_west z D r) aw ⟨h.eq,l⟩
      exact f.along t q (fun j => (hq j).mono (west_sub z D)) w
  obtain ⟨R,u,h⟩ := f.glue (open_wedge z D r (reg_upper z).isOpen)
    (open_wedge z D r (reg_lower z).isOpen) t eq
  refine ⟨R,?_,fun x => (congrFun (h _ (hb.mono inter_subset_left)) x).trans (e x)⟩
  intro a b q hq
  refine u q (fun j => ⟨(hq j).eq,cover ⟨(hq j).mem,?_⟩⟩)
  intro k
  have e : line s z = (q j).val := (show (q j).val.2 = z from k) ▸ (hq j).base_eq
  exact bad (e.symm ▸ (q j).prop)

end JSP1045.Prym.Vanishing.PencilH1
#print axioms JSP1045.Prym.Vanishing.PencilH1.reads_slit
