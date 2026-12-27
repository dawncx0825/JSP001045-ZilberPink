import JSP1045.PinkPurePlane
import JSP1045.PinkPureWall
import JSP1045.PinkPureRescale
import JSP1045.PinkPolarPlane

/-! Keep both sorts of coordinates on a single product of discs. Only
those on the left are periodic, and the linear slice uses the right side. -/
noncomputable section
namespace JSP1045.PinkBridge.PolarPlane
open OAI.AlgebraicGeometry.ZilberPink Pink PointedDomain PurePeriod
open OAI.NumberTheory.Transcendence Groups Analytic Set Filter Topology
open FlagLinePower Disk

variable {m : PointedDomain} {ι α : Type} [Fintype ι] [Fintype α]
  [DecidableEq ι] [DecidableEq α] {ε : ℝ}

def active (ι α : Type) [Fintype ι] [Fintype α] : Finset (ι ⊕ α) :=
  Finset.univ.filter (fun i : ι ⊕ α => i.isLeft = true)

@[simp] lemma active_inl (i : ι) : Sum.inl i ∈ active ι α := by simp [active]
@[simp] lemma active_inr (j : α) : Sum.inr j ∉ active ι α := by simp [active]

lemma zone_area : zone (active ι α) (min ε (1/2)) ⊆ area ι α ε := by
  intro z hz
  refine ⟨fun i => ?_,?_⟩
  · have h := hz (.inl i)
    rw [ite_eq_left (active_inl i)] at h
    exact lt_of_le_of_lt (neg_le_neg (min_le_left ..)) h
  refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg
    (show 0 ≤ (3 : ℝ)/2 by norm_num)).mpr ?_) (by norm_num)
  intro i
  have h := hz (.inr i)
  rw [ite_eq_right (active_inr i)] at h
  exact h.le.trans (by linarith [min_le_right ε ((1:ℝ)/2)])

lemma shift_slide (a : ι ⊕ α → ℝ) :
    Disk.shift (active ι α) a = slide α (a ∘ Sum.inl) := by
  funext j
  cases j <;> simp [Disk.shift,active,slide]

def sideMap (ι α : Type) [Fintype ι] [Fintype α] : (α → ℂ) →L[ℂ] (ι ⊕ α → ℂ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun w => Sum.elim (0 : ι → ℂ) w
    map_add' := by intro x y; funext j; cases j <;> simp
    map_smul' := by intro r x; funext j; cases j <;> simp
  }

lemma active_strip (u : ι ⊕ α → ℂ)
    (a : ∀ i, (u (.inl i)).re = 0 ∧ 0 ≤ (u (.inl i)).im)
    (b : ‖u ∘ Sum.inr‖ ≤ 1) : u ∈ strip (active ι α) := by
  refine ⟨?_,?_⟩
  · rintro (i|j)
    · simpa [active] using (a i).2
    · simpa [active] using (norm_le_pi_norm (u ∘ Sum.inr) j).trans b
  · rintro (i|j) h
    · exact (a i).1
    · simp [active] at h

set_option maxHeartbeats 420000 in
theorem join_plane (l : m.PureDomainData) (L : FlagLine l.directStage) (K : m.Level)
    (e : 0 < ε) {G : (ι ⊕ α → ℂ) → m.moves} {d : (ι → ℝ) → m.moves}
    (h : Passes l G d ε)
    (rational : ∀ a : ι → ℚ, d (fun i => a i) ∈ m.rats)
    (enlarge : ∀ A : ℝ, ∃ (δ : m.moves) (r : ℝ), δ ∈ m.rats ∧ A < r ∧
        ∀ a, δ * d a * δ⁻¹ = d (r • a))
    (step : ∀ i, d (Pi.single i 1) ∈ m.deck K ∧ d (Pi.single i 1) ≠ 1)
    (period : ∀ J : m.Level, ∃ D : ℕ, 0 < D ∧
        ∀ a : ι → ℤ, d ((D:ℝ) • (fun i => (a i : ℝ))) ∈ m.deck J) :
    ∃ P : CuspPlane L K, ∀ u : ι ⊕ α → ℂ,
      (∀ i, (u (.inl i)).re = 0 ∧ 0 ≤ (u (.inl i)).im) → ‖u ∘ Sum.inr‖ ≤ 1 →
      ∃ z ∈ strip P.b, P.p z = point G u := by
  choose v nz act sc using fun n => h.frame (high L n)
  let b := active ι α
  let t := min ε (1/2)
  have tp : 0 < t := lt_min e (by norm_num)
  have sub : zone b t ⊆ area ι α ε := zone_area
  let P : CuspPlane L K := {
    κ := ι ⊕ α
    α := α
    b := b
    ε := t
    pos := tp
    R := sideMap ι α
    ro := by
      intro w i hi
      cases i with
      | inl i => rfl
      | inr j => simp [b,active] at hi
    p := point G
    cont := fun z hz => (h.hol z (sub hz)).continuousAt.continuousWithinAt
    iso := fun z hz => h.iso z (sub (core_zone b tp hz))
    d := fun a => d (a ∘ Sum.inl)
    rational := fun a => rational (a ∘ Sum.inl)
    enlarge := by
      intro A
      obtain ⟨δ,r,hr,hA,f⟩ := enlarge A
      exact ⟨δ,r,hr,hA,fun a => f (a ∘ Sum.inl)⟩
    step := by
      rintro (i|j) hi
      · have eq : (Pi.single (.inl i) (1 : ℝ) : ι ⊕ α → ℝ) ∘ Sum.inl = Pi.single i 1 := by
          funext j; by_cases hj : j = i <;> simp [Pi.single_apply,hj]
        rw [eq]
        exact step i
      · simp [b,active] at hi
    period := by
      intro J
      obtain ⟨D,hD,q⟩ := period J
      exact ⟨D,hD,fun a => q (a ∘ Sum.inl)⟩
    move := by
      intro z hz a
      rw [shift_slide]
      exact h.move z (sub hz) _
    v := v
    nz := fun n z hz => nz n z (sub hz)
    action := by
      intro n z hz a
      rw [shift_slide]
      exact act n z (sub hz) _
    scalar := by
      intro n u
      obtain ⟨f,p,g⟩ := sc n u
      exact ⟨f,fun z hz => p z (sub hz),g.mono (principal_mono.mpr sub)⟩
  }
  exact ⟨P,fun u a b => ⟨u,active_strip u a b,rfl⟩⟩

end JSP1045.PinkBridge.PolarPlane
#print axioms JSP1045.PinkBridge.PolarPlane.join_plane
