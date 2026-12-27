import JSP1045.PinkPureComplete

/-! Semiproperness in the presence of boundary forms. Only pointwise
availability of a denominator and a finite list of compensating sections
is needed. Neither the list nor its length has to be fixed in advance. -/

noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink PurePeriod AG
open OAI.NumberTheory.Transcendence Analytic Filter Topology Set
open _root_.AlgebraicGeometry.PSpace (InChart normVec)
open FormList

variable {s : PureDomain} {L : FlagLine s} {Γ : Subgroup s.G}

/-- On the complement of the zeros of a boundary section, some finitely
many ratios become unbounded on escaping sequences. -/
def Boundary (b : L.formSpace Γ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (z : I → L.formSpace Γ), ∀ M : ℝ, ∃ C : Set s.D,
    IsCompact C ∧ ∀ x, b.val x ≠ 0 → (∀ i, ‖ratio ((z i).val x) (b.val x)‖ ≤ M) →
      ∃ g ∈ Γ, g • x ∈ C

namespace FormSystem
variable (F : FormSystem L Γ)

def good : Set (CP F.J) := ⋃ j : {i // Boundary (F.f i)}, patch j.val

theorem good_open : ZO F.good := zo_iUnion fun j => zo_inChart _

theorem nz_of_inChart {x : s.D} (h : ∃ j, (F.f j).val x ≠ 0)
    {j : F.J} (n : InChart (F.map x) j) : (F.f j).val x ≠ 0 := by
  obtain ⟨i,hi⟩ := h
  have hv := (norm_project F.f hi).1.rep
  have nn := isUnit_iff_ne_zero.mp (hv.inChart_iff.mp n)
  rw [(norm_project F.f hi).2] at nn
  exact (ratio_smul (L.form (F.f j)) (L.form (F.f i)) hi) ▸
    smul_ne_zero nn hi

def boundedBy (U : Set s.D) : Set (CP F.J) :=
  {p | ∀ x, F.map x = p → ∃ g ∈ Γ, g • x ∈ U}

variable {F} (h : F.Complete) (nz : ∀ x, ∃ j, (F.f j).val x ≠ 0)
include h nz

theorem Complete.local_bound {p : CP F.J} (hp : p ∈ F.good) :
    ∃ C : Set s.D, IsCompact C ∧ F.boundedBy C ∈ 𝓝 p := by
  obtain ⟨⟨j,I,fi,z,hz⟩,hj⟩ := mem_iUnion.mp hp
  change InChart p j at hj
  choose a ha e using fun i => h.chart (z i) j
  let f (p : CP F.J) (i) := a i p
  have ct : ContinuousAt f p := continuousAt_pi.mpr fun i => (ha i _ hj).continuousAt
  obtain ⟨C,k,c⟩ := hz (‖f p‖ + 1)
  refine ⟨C,k,?_⟩
  filter_upwards [ct.norm.eventually (gt_mem_nhds (show ‖f p‖ < ‖f p‖ + 1 by linarith)),
    (zo_inChart j).isOpen.mem_nhds hj] with y hy hiy
  intro x eq
  subst y
  have n := F.nz_of_inChart (nz x) (j := j) hiy
  refine c x n fun i => ?_
  rw [ratio_eq n (e i _ n)]
  exact (norm_le_pi_norm (f (F.map x)) i).trans (le_of_lt hy)

theorem Complete.compact {C : Set (CP F.J)} (k : IsCompact C) (hc : C ⊆ F.good) :
    ∃ U : Set s.D, IsCompact U ∧ ∀ x, F.map x ∈ C → ∃ g ∈ Γ, g • x ∈ U := by
  let V (B : {B : Set s.D // IsCompact B}) := interior (F.boundedBy B.val)
  have sub : C ⊆ ⋃ B, V B := by
    intro p hp
    obtain ⟨B,b,e⟩ := h.local_bound nz (hc hp)
    exact mem_iUnion.mpr ⟨⟨B,b⟩,mem_interior_iff_mem_nhds.mpr e⟩
  obtain ⟨T,ht⟩ := k.elim_finite_subcover V (fun _ => isOpen_interior) sub
  refine ⟨⋃ B ∈ T, B.val,T.isCompact_biUnion fun B _ => B.property,fun x hx => ?_⟩
  obtain ⟨B,hB,m⟩ := mem_iUnion₂.mp (ht hx)
  obtain ⟨g,hg,u⟩ := (show F.map x ∈ F.boundedBy B.val from interior_subset m) x rfl
  exact ⟨g,hg,mem_iUnion₂.mpr ⟨B,hB,u⟩⟩

end FormSystem
end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.FormSystem.Complete.compact
