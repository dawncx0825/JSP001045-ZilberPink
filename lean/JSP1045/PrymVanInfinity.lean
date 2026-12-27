import JSP1045.PrymVanTurn

/-! Liveness from the circle at infinity in a pencil of double covers.
The normalized pencil runs in a contractible disk at a simple section.
The square root used to restore the unnormalized equation changes sign
between the endpoints, forcing the deck action on the first cohomology. -/
noncomputable section
namespace JSP1045.Prym.Vanishing
open OAI.NumberTheory.Transcendence MumfordTate.M
open Set Function Filter Topology Betti Pencil Milnor Curves Plane VanPacket Module
open scoped unitInterval

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
    {F : VanPacket X (B × ℂ)} {s : B} {N : Set (F.PB s)} {a : F.good}
    {Y P : Type} [TopologicalSpace Y] [TopologicalSpace P] {G : VanPacket Y P}

abbrev Disk := Metric.closedBall (0 : ℂ) 1

def opposite : C(I,Disk) where
  toFun t := ⟨(phase t ^ 2)⁻¹,by simp [Metric.mem_closedBall]⟩
  continuous_toFun := (Continuous.inv₀ (phase.continuous.pow 2)
    (fun i => pow_ne_zero _ (norm_ne_zero_iff.mp (by simp)))).subtype_mk (fun t => by simp [Disk,Metric.mem_closedBall])

lemma opposite_eq : opposite 0 = opposite 1 := Subtype.ext (by simp [opposite])

structure Turn (F : VanPacket X (B × ℂ)) (G : VanPacket Y P)
    (s : B) (r : ℝ) (a : F.good) where
  disk : C(Disk,G.good)
  scale : C(G.probe (disk.comp opposite),X)
  base_eq (z) : F.f (scale z) = line s (spin r z.val.2)
  start : C(G.Y (disk (opposite 0)),F.Y a)
  equiv : IsHomeomorph start
  deck : C(F.Y a,F.Y a)
  initial (y) : scale (G.atFiber (disk.comp opposite) 0 rfl y) = (start y).val
  final (y) : scale (G.atFiber (disk.comp opposite) 1 (congrArg disk opposite_eq.symm) y) =
    (deck (start y)).val

namespace PencilH1

variable (p : PencilH1 F s N)
include p

lemma no_turn (win : p.Wins 1 univ) {r : ℝ} (ha : F.Over s univ a)
    (turn : Turn F G s r a) (safe : ∀ t, spin r t ∉ p.holes)
    (x : cohom ℚ (F.Y a) 1) : pullH ℚ turn.deck 1 x = x := by
  let T := F.Z s (univ \ p.holes)
  have sub (z) : turn.scale z ∈ T := by
    change (F.f _).1 = _ ∧ (F.f _).2 ∈ _
    rw [turn.base_eq]
    exact ⟨rfl,trivial,safe _⟩
  let f : C(G.probe (turn.disk.comp opposite),T) := ⟨fun z => ⟨turn.scale z,sub z⟩,by fun_prop⟩
  let i : C(F.Y a,T) := Support.inc (p.avoid ha).subset
  obtain ⟨y,rfl⟩ := win a ha x
  apply (pullH_bijective ℚ _ turn.equiv 1).1
  have h := disk_turn turn.disk opposite opposite_eq (Collapses.convex (convex_closedBall ..) _)
    rfl (congrArg turn.disk opposite_eq.symm) f
    (i.comp turn.start) (i.comp (turn.deck.comp turn.start))
    (fun z => Subtype.ext (turn.initial z)) (fun z => Subtype.ext (turn.final z)) y
  rw [pullH_comp_apply,pullH_comp_apply,pullH_comp_apply] at h
  exact h.symm

lemma at_infinity :
    ∀ᶠ r : ℝ in atTop, line s (r:ℂ) ∈ F.good ∧ ∀ t, spin r t ∉ p.holes := by
  obtain ⟨K,hK⟩ := (p.cofinite.image norm).bddAbove
  filter_upwards [eventually_gt_atTop K,eventually_gt_atTop 0] with r hk hr
  constructor
  · by_contra h
    have := hK (mem_image_of_mem norm (show (r:ℂ) ∈ (line s ⁻¹' F.good)ᶜ from h))
    rw [Complex.norm_real,Real.norm_of_nonneg hr.le] at this
    exact hk.not_ge this
  · rintro t ⟨z,hz,e⟩
    have h : spin r t ∈ (line s ⁻¹' F.good)ᶜ := e ▸ p.bad z hz
    have := hK (mem_image_of_mem norm h)
    rw [norm_spin hr] at this
    exact hk.not_ge this

theorem live_of_turn
    (detect : ∀ a, ∀ q : Path a a, (∀ x, F.tr ℚ 2 (.mk q) x = x) →
      ∀ y, pullH ℚ (F.route q) 1 y = y)
    (rot : ∀ᶠ r : ℝ in atTop, ∀ h : line s (r:ℂ) ∈ F.good,
      ∃ (turn : Turn F G s r ⟨_,h⟩) (x : cohom ℚ (F.Y ⟨_,h⟩) 1),
        pullH ℚ turn.deck 1 x ≠ x) : p.Live := by
  rcases p.alternative 1 detect with live|win
  · exact live
  obtain ⟨r,⟨h,safe⟩,rot⟩ := (p.at_infinity.and rot).exists
  obtain ⟨t,x,hx⟩ := rot h
  exact (hx (p.no_turn win ⟨rfl,trivial⟩ t safe x)).elim

end PencilH1
end JSP1045.Prym.Vanishing
#print axioms JSP1045.Prym.Vanishing.PencilH1.live_of_turn
