import JSP1045.PrymVanDeck

/-! Build the turn at infinity from the square-root rescaling isomorphisms
between the reciprocal pencils, including the change of sign at the end. -/
noncomputable section
namespace JSP1045.Prym.Vanishing
open OAI.NumberTheory.Transcendence MumfordTate.M
open Set Function Filter Topology Betti Pencil Milnor Curves Plane VanPacket Module
open scoped unitInterval

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    {F : VanPacket X (B × ℂ)} {s : B} {N : Set (F.PB s)} {a : F.good}
    {Y P : Type} [TopologicalSpace Y] [TopologicalSpace P] {G : VanPacket Y P}
    {D : Deck F}

def scaleSource (G : VanPacket Y P) (α : C(ℂ,P)) :=
  {z : ℂ × Y | z.1 ≠ 0 ∧ G.f z.2 = α ((z.1^2)⁻¹)}

/-- The geometric identity d₀ + u² d₁ = u² (d₁ + u⁻² d₀).
Only continuity on the incidence set is needed. -/
structure Rescale (D : Deck F) (G : VanPacket Y P) (s : B) where
  α : C(ℂ,P)
  good : α ⁻¹' G.good ∈ 𝓝 0
  scale : ℂ → Y → X
  cont : ContinuousOn (Function.uncurry scale) (scaleSource G α)
  bij (u : ℂ) (h : u ≠ 0) :
    BijOn (scale u) (G.f ⁻¹' {α ((u^2)⁻¹)}) (F.f ⁻¹' {line s (u^2)})
  sign (u : ℂ) (h : u ≠ 0) (y) : G.f y = α ((u^2)⁻¹) →
    scale (-u) y = D.map (scale u y)

def amplitude (r : ℝ) (t : I) : ℂ := phase t * Real.sqrt r

lemma amplitude_sq {r : ℝ} (hr : 0 < r) (t) : amplitude r t ^ 2 = spin r t := by
  simp only [amplitude,spin,mul_pow,← Complex.ofReal_pow,Real.sq_sqrt hr.le]

lemma amplitude_ne {r : ℝ} (hr : 0 < r) (t) : amplitude r t ≠ 0 := by
  refine mul_ne_zero (norm_ne_zero_iff.mp (by simp)) ?_
  exact_mod_cast (Real.sqrt_pos.mpr hr).ne'

namespace Rescale
variable (R : Rescale D G s)
include R

lemma good_disk : ∀ᶠ r : ℝ in atTop, ∀ z : Disk, R.α (z.val / r) ∈ G.good := by
  obtain ⟨ε,hε,sub⟩ := Metric.mem_nhds_iff.mp R.good
  filter_upwards [eventually_gt_atTop 0,eventually_gt_atTop (1/ε)] with r hr h z
  apply sub
  rw [Metric.mem_ball,dist_zero_right,norm_div,Complex.norm_real,Real.norm_of_nonneg hr.le]
  have hz := z.prop
  rw [Metric.mem_closedBall,dist_zero_right] at hz
  exact (div_lt_iff₀ hr).mpr (hz.trans_lt (by
    rw [mul_comm];exact (div_lt_iff₀ hε).mp h))

set_option maxHeartbeats 450000 in
lemma turn {r : ℝ} (hr : 0 < r) (safe : ∀ z : Disk, R.α (z.val / r) ∈ G.good)
    (h : line s (r:ℂ) ∈ F.good) :
    ∃ t : Turn F G s r ⟨_,h⟩, t.deck = D.fiber _ := by
  let d : C(Disk,G.good) :=
    ⟨fun z => ⟨R.α (z.val / r),safe z⟩,by fun_prop⟩
  let c := d.comp opposite
  let a : F.good := ⟨_,h⟩
  let v := d (opposite 0)
  have val (t : I) : (c t).val = R.α ((amplitude r t ^ 2)⁻¹) := by
    rw [amplitude_sq hr,spin,mul_inv,← div_eq_mul_inv]
    rfl
  have eq0 : F.f ⁻¹' {line s (amplitude r 0 ^ 2)} = F.Y a := by
    rw [amplitude_sq hr,spin_zero];rfl
  have bij : BijOn (R.scale (amplitude r 0)) (G.Y v) (F.Y a) := by
    have q := R.bij _ (amplitude_ne hr 0)
    rw [eq0,← val] at q
    exact q
  let z : G.probe c → ℂ × Y := fun w => (amplitude r w.val.2,w.val.1)
  have cz : Continuous z := by unfold z amplitude;fun_prop
  have mz : MapsTo z univ (scaleSource G R.α) :=
    fun w _ => ⟨amplitude_ne hr _, (show G.f w.val.1 = (c w.val.2).val from w.prop).trans (val _)⟩
  let b : C(G.probe c,X) := ⟨_,continuousOn_univ.mp (R.cont.comp cz.continuousOn mz)⟩
  let i := G.atFiber c 0 (show c 0 = v from rfl)
  let w : C(G.Y v,F.Y a) := ⟨fun y => ⟨_,bij.mapsTo y.prop⟩,
    (b.continuous.comp i.continuous).subtype_mk _⟩
  have hi : IsHomeomorph w := by
    have := F.sep
    have : CompactSpace (G.Y v) := isCompact_iff_compactSpace.mp
      (G.proper.isCompact_preimage isCompact_singleton)
    refine isHomeomorph_iff_continuous_bijective.mpr ⟨w.continuous,?_⟩
    exact ⟨fun x y h => Subtype.ext (bij.injOn x.prop y.prop (congrArg Subtype.val h)),
      fun y => by obtain ⟨z,hz,e⟩ := bij.surjOn y.prop;exact ⟨⟨z,hz⟩,Subtype.ext e⟩⟩
  refine ⟨⟨d,b,?_,w,hi,D.fiber _,fun _ => rfl,?_⟩,rfl⟩
  · intro y
    have k : G.f y.val.1 = R.α ((amplitude r y.val.2 ^ 2)⁻¹) := (mz (mem_univ y)).2
    rw [← amplitude_sq hr]
    exact (R.bij _ (amplitude_ne hr _)).mapsTo k
  · intro y
    change R.scale (amplitude r 1) y.val = D.map (R.scale (amplitude r 0) y.val)
    rw [show amplitude r 1 = -amplitude r 0 by simp [amplitude]]
    exact R.sign _ (amplitude_ne hr _) _ ((show G.f y.val = v.val from y.prop).trans (val _))

theorem live (p : PencilH1 F s N) (hd : D.Ambient) (a : F.good) [Nontrivial (kernel F a)] :
    p.Live := by
  refine p.live_of_turn (G := G) hd.detect ?_
  filter_upwards [eventually_gt_atTop 0,R.good_disk] with r hr safe h
  let b : F.good := ⟨_,h⟩
  have : Nontrivial (kernel F b) := (action (F := F) (.mk (p.joined.joined a b).some)).injective.nontrivial
  obtain ⟨t,ht⟩ := R.turn hr safe h
  exact ⟨t,by rw [ht];exact hd.moved b⟩

end Rescale
end JSP1045.Prym.Vanishing
#print axioms JSP1045.Prym.Vanishing.Rescale.live
