import JSP1045.MarkMotion

/-! Add one rational mark to a homology Hodge structure.  The exact sequence
splits in the chosen rational coordinates.  Its Hodge filtration depends on
the logarithm of the point and need not split over the rationals. -/

noncomputable section
namespace JSP1045

open OAI.NumberTheory.Transcendence.Groups
open OAI.AlgebraicGeometry.ZilberPink.Period Matrix Module

variable {n : Type} {V : Type} [AddCommGroup V] [Module ℂ V]

/-- A two-step decreasing filtration with prescribed middle term. -/
def twoStepF (K : Submodule ℂ V) (p : ℤ) : Submodule ℂ V :=
  if p < 0 then ⊤ else if p = 0 then K else ⊥

theorem twoStepF_anti (K : Submodule ℂ V) : Antitone (twoStepF K) := by
  intro i j hij
  unfold twoStepF
  split_ifs <;> first | exact le_top | exact bot_le | exact le_rfl | omega

/-- The pure Hodge structure in bidegree `(a,a)`, of arbitrary dimension. -/
theorem opposed_single_type (V : Type) [AddCommGroup V] [Module ℂ V] (a : ℤ) :
    IsOpposed (fun i : ℤ => if i < a+a then ⊥ else (⊤ : Submodule ℂ V))
      (fun p : ℤ => if p ≤ a then ⊤ else ⊥)
      (fun q : ℤ => if q ≤ a then ⊤ else ⊥) := by
  have h : Antitone (fun p : ℤ => if p ≤ a then (⊤ : Submodule ℂ V) else ⊥) := by
    intro i j hij
    dsimp only
    split_ifs <;> first | exact le_top | exact bot_le | omega
  refine ⟨?_, h, h, ⟨a+a-1, ite_eq_left (by omega)⟩, ⟨a+a, ite_eq_right (by omega)⟩,
    ⟨a+1, ite_eq_right (by omega)⟩, ⟨a, ite_eq_left le_rfl⟩,
    ⟨a+1, ite_eq_right (by omega)⟩, ⟨a, ite_eq_left le_rfl⟩, ?_, ?_⟩
  · intro i j hij
    dsimp only
    split_ifs <;> first | exact le_top | exact bot_le | omega
  · intro i p q he
    split_ifs <;> simp
    omega
  · intro i p q he
    split_ifs <;> simp
    omega

/-- Homology and period map of a fixed group in a Betti frame. -/
structure HomologyPeriods (n : Type) [Fintype n] [DecidableEq n]
    (V : Type) [AddCommGroup V] [Module ℂ V] where
  base : MHS n
  period : (n → ℂ) →ₗ[ℂ] V
  surj : Function.Surjective period
  weight : base.W (-1) = ⊤
  low : base.F (-1) = ⊤
  high : base.F 1 = ⊥
  middle : base.F 0 = period.ker

namespace HomologyPeriods

/-- The extra coordinate `none` records the coefficient of the mark. -/
def pr : (Option n → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj none

def incl : (n → ℂ) →ₗ[ℂ] (Option n → ℂ) where
  toFun x := fun i => i.elim 0 x
  map_add' := by intro x y; funext i; cases i <;> simp
  map_smul' := by intro z x; funext i; cases i <;> simp

theorem incl_injective : Function.Injective (incl (n := n)) :=
  fun _ _ h => funext fun i => congrFun h (some i)

theorem exact_incl : (incl (n := n)).range = pr.ker := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    exact LinearMap.mem_ker.mpr rfl
  · intro v hv
    refine ⟨fun i => v (some i), ?_⟩
    funext i
    cases i
    · exact (LinearMap.mem_ker.mp hv).symm
    · rfl

theorem star_incl (x : n → ℂ) : star (incl x) = incl (star x) := by
  funext i
  cases i
  · exact star_zero _
  · rfl

theorem twist_incl (σ : GalC) (x : n → ℂ) : twist σ (incl x) = incl (twist σ x) := by
  funext i
  cases i
  · exact map_zero σ
  · rfl

variable [Fintype n] [DecidableEq n] (P : HomologyPeriods n V)

/-- The unshifted period ignores the coefficient of the mark. -/
def projPeriod : (Option n → ℂ) →ₗ[ℂ] V :=
  P.period.comp (LinearMap.funLeft ℂ ℂ some)

def W (w : ℤ) : Submodule ℂ (Option n → ℂ) :=
  if w < 0 then (P.base.W w).map incl else ⊤

def F (u : V) : ℤ → Submodule ℂ (Option n → ℂ) :=
  twoStepF (markedTheta P.projPeriod pr u).ker

theorem W_neg_one : P.W (-1) = pr.ker := by
  simp only [W, ite_eq_left (show (-1 : ℤ) < 0 by decide), P.weight,
    Submodule.map_top, exact_incl]

theorem W_mono : Monotone P.W := by
  intro i j hij
  unfold W
  split_ifs <;> first | exact le_top | exact Submodule.map_mono (P.base.opposed.monoW hij) | omega

theorem W_defined (w : ℤ) : DefinedOver ℚ (SetLike.coe (P.W w)) := by
  unfold W
  split
  · rintro σ hσ _ ⟨x,hx,rfl⟩
    exact ⟨_, P.base.defined_W w σ hσ hx, (twist_incl σ x).symm⟩
  · exact definedOver_sub_top

theorem W_restrict : (fun w => (P.W w).comap incl) = P.base.W := by
  funext w
  unfold W
  split
  · exact Submodule.comap_map_eq_of_injective incl_injective _
  · rw [Submodule.comap_top]
    exact (top_unique (P.weight.ge.trans (P.base.opposed.monoW (by omega)))).symm

theorem F_restrict (u : V) : (fun p => (P.F u p).comap incl) = P.base.F := by
  funext p
  unfold F twoStepF
  split_ifs with h he
  · rw [Submodule.comap_top]
    exact (top_unique (P.low.ge.trans (P.base.opposed.antiF (by omega)))).symm
  · subst p
    rw [P.middle]
    ext x
    change P.period x - (0 : ℂ) • u = 0 ↔ P.period x = 0
    simp
  · rw [Submodule.comap_bot, LinearMap.ker_eq_bot.mpr incl_injective]
    exact (bot_unique ((P.base.opposed.antiF (by omega)).trans P.high.le)).symm

theorem F_restrict_conj (u : V) :
    (fun p => (conjSub (P.F u p)).comap incl) = fun p => conjSub (P.base.F p) := by
  rw [← P.F_restrict u]
  funext p
  ext x
  rw [Submodule.mem_comap, mem_conjSub, star_incl, mem_conjSub, Submodule.mem_comap]

theorem W_quotient : (fun w => (P.W w).map pr) =
    fun w => if w < 0 then ⊥ else ⊤ := by
  funext w
  unfold W
  split
  · apply bot_unique
    rw [Submodule.map_le_iff_le_comap, Submodule.comap_bot, ← exact_incl, ← Submodule.map_top]
    exact Submodule.map_mono le_top
  · exact top_unique fun z _ => ⟨fun _ => z, trivial, rfl⟩

/-- Every scalar lifts to the Hodge filtration at level zero. -/
theorem exists_lift (u : V) (z : ℂ) : ∃ e ∈ P.F u 0, pr e = z := by
  obtain ⟨x,hx⟩ := P.surj (z • u)
  refine ⟨fun i => i.elim z x, ?_, rfl⟩
  change P.period x - z • u = 0
  exact sub_eq_zero.mpr hx

theorem F_quotient (u : V) : (fun p => (P.F u p).map pr) =
    fun p => if p ≤ 0 then ⊤ else ⊥ := by
  funext p
  split
  · apply top_unique
    intro z _
    obtain ⟨x,hx,he⟩ := P.exists_lift u z
    exact ⟨x, twoStepF_anti _ (by assumption) hx, he⟩
  · have h : P.F u p = ⊥ := by
      unfold F twoStepF
      split_ifs <;> first | rfl | omega
    rw [h, Submodule.map_bot]

theorem F_quotient_conj (u : V) : (fun p => (conjSub (P.F u p)).map pr) =
    fun p => if p ≤ 0 then ⊤ else ⊥ := by
  funext p
  split
  · apply top_unique
    intro z _
    obtain ⟨x,hx,he⟩ := P.exists_lift u (star z)
    refine ⟨star x, ?_, ?_⟩
    · change star (star x) ∈ P.F u p
      rw [star_star]
      exact twoStepF_anti _ (by assumption) hx
    · change star (pr x) = z
      rw [he, star_star]
  · have h : P.F u p = ⊥ := by
      unfold F twoStepF
      split_ifs <;> first | rfl | omega
    rw [h, OrderIso.map_bot, Submodule.map_bot]

theorem opposed (u : V) : IsOpposed P.W (P.F u) (fun p => conjSub (P.F u p)) := by
  have hF : Antitone (P.F u) := twoStepF_anti _
  refine isOpposed_extension_cut exact_incl P.W_mono hF
    (fun _ _ h => conjSub.monotone (hF h)) ?_ ?_ ?_
  · rw [P.W_restrict, P.F_restrict, P.F_restrict_conj]
    exact P.base.opposed
  · rw [P.W_quotient, P.F_quotient, P.F_quotient_conj]
    simpa using opposed_single_type ℂ 0
  · intro i
    rw [← P.W_neg_one]
    exact (le_total (-1) i).imp (fun h => P.W_mono h) (fun h => P.W_mono h)

/-- The weight-zero extension defined by the logarithm `u`. -/
def markedMHS (u : V) : MHS (Option n) where
  W := P.W
  F := P.F u
  defined_W := P.W_defined
  opposed := P.opposed u

@[simp] theorem markedMHS_W_neg_one (u : V) :
    (P.markedMHS u).W (-1) = pr.ker := P.W_neg_one

@[simp] theorem markedMHS_F_low (u : V) :
    (P.markedMHS u).F (-1) = ⊤ := by simp [markedMHS, F, twoStepF]

@[simp] theorem markedMHS_F_high (u : V) :
    (P.markedMHS u).F 1 = ⊥ := by simp [markedMHS, F, twoStepF]

@[simp] theorem markedMHS_F_zero (u : V) :
    (P.markedMHS u).F 0 = (markedTheta P.projPeriod pr u).ker := by
  simp [markedMHS, F, twoStepF]

/-- For this family the rank estimate only needs the common group and
the rational coset at the starting point. -/
theorem span_add_mtRank_le {Y : Type*} {u : Y → V} {w : Y}
    {N : Subgroup (GL (Option n) ℂ)} {H : Submodule ℂ V}
    {K : Submodule ℂ (Option n → ℂ)} {e : Option n → ℂ}
    (h : ∀ y, (P.markedMHS (u y)).mt ≤ N)
    (he : e ∈ (P.markedMHS (u w)).F 0) (hp : pr e = 1)
    (hK : K ≤ H.comap (markedTheta P.projPeriod pr (u w)))
    (hq : DefinedOver ℚ {v | v - e ∈ K})
    (ht : ∀ t v, v - e ∈ K → ((P.markedMHS (u w)).action t).val *ᵥ v - e ∈ K) :
    finrank ℂ (Submodule.span ℂ (Set.range fun y => H.mkQ (u y - u w))) +
      mtRank (P.markedMHS (u w)) ≤ orbitRank (tangent N) (P.markedMHS (u w)).F :=
  mark_span_add_mtRank_le (M := fun y => P.markedMHS (u y)) (w := w) (u := u)
    h (fun y => P.markedMHS_F_low (u y)) (fun y => P.markedMHS_F_high (u y))
    (fun y => (P.markedMHS_F_zero (u y)).le) (fun y => (P.markedMHS_W_neg_one (u y)).le)
    he hp hK hq ht

end HomologyPeriods
end JSP1045

#print axioms JSP1045.HomologyPeriods.markedMHS
#print axioms JSP1045.HomologyPeriods.span_add_mtRank_le
