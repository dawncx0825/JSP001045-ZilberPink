import JSP1045.PinkPureAmplify

/-! Finite systems working simultaneously on compact sets, including
near orbit-equivalent pairs. -/

noncomputable section
namespace JSP1045.PinkBridge.FormList
open OAI.AlgebraicGeometry.ZilberPink Pink PurePeriod
open OAI.NumberTheory.Transcendence Analytic Filter Topology Set
open FlagLinePower

private theorem uniform {X : Type} [TopologicalSpace X] {C : Set X} (k : IsCompact C)
    (A : ℕ → Type) (P : ∀ n, A n → X → Prop)
    (step : ∀ n u, ∃ v, ∀ x, P n u x → P (n+1) v x)
    (exists_near : ∀ x ∈ C, ∃ n u, ∀ᶠ y in 𝓝 x, P n u y) :
    ∀ᶠ n in atTop, ∃ t : Finset (A n), ∀ x ∈ C, ∃ u ∈ t, P n u x := by
  let W (n : ℕ) (u : A n) := interior {x | P n u x}
  let U (n : ℕ) := ⋃ u, W n u
  have hu : C ⊆ ⋃ n, U n := by
    intro x hx
    obtain ⟨n,u,h⟩ := exists_near x hx
    exact mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨u,mem_interior_iff_mem_nhds.mpr h⟩⟩
  have m : Monotone U := by
    apply monotone_nat_of_le_succ
    intro n
    apply iUnion_subset
    intro u
    obtain ⟨v,h⟩ := step n u
    exact (interior_mono (show {x | P n u x} ⊆ {x | P (n+1) v x} from fun x => h x)).trans
      (subset_iUnion (W (n+1)) v)
  obtain ⟨n,hn⟩ := k.elim_directed_cover U (fun _ => isOpen_iUnion fun _ => isOpen_interior)
    hu m.directed_le
  filter_upwards [eventually_ge_atTop n] with d hd
  obtain ⟨t,ht⟩ := k.elim_finite_subcover (W d) (fun _ => isOpen_interior) (hn.trans (m hd))
  refine ⟨t,fun x hx => ?_⟩
  obtain ⟨u,h,u'⟩ := mem_iUnion₂.mp (ht hx)
  exact ⟨u,h,interior_subset u'⟩

variable {s : PureDomain} [CManifold s.D] {L : FlagLine s} {Γ : Subgroup s.G}
variable (p : Peak L) (w : SummableAction Γ)
include p w

theorem compact_jets {C : Set s.D} (k : IsCompact C) :
    ∀ᶠ n in atTop, ∃ t : Finset (Family (high L n) Γ L.m),
      ∀ x ∈ C, ∃ u ∈ t, u.Jet x := by
  apply uniform k (fun n => Family (high L n) Γ L.m) (fun _ => Family.Jet)
    (fun _ u => ⟨u.up,fun _ h => u.jet_up h⟩)
  intro x _
  obtain ⟨n,h⟩ := (peak_immersion p w x).exists
  obtain ⟨u,hu⟩ := family_of_tangent h
  exact ⟨n,u,u.jet_open hu⟩

private theorem off_pair (x y : s.D) (off : ∀ g ∈ Γ, g • x ≠ y) :
    ∀ᶠ n in atTop, (high L n).Sep Γ x y := by
  obtain ⟨n,h⟩ := p.sep w x y off
  filter_upwards [eventually_ge_atTop n] with d hd
  induction d,hd using Nat.le_induction with
  | base => exact h
  | succ d _ ih => exact (double _).sep ih

theorem compact_pairs {C : Set (s.D × s.D)} (k : IsCompact C) :
    ∀ᶠ n in atTop, ∃ t : Finset (Family (high L n) Γ L.m),
      ∀ z ∈ C, ∃ u ∈ t, u.Distinguishes z := by
  apply uniform k (fun n => Family (high L n) Γ L.m) (fun _ => Family.Distinguishes)
    (fun _ u => ⟨u.up,fun _ h => u.distinguishes_up h⟩)
  rintro ⟨x,y⟩ _
  by_cases g : ∃ g ∈ Γ, g • x = y
  · obtain ⟨g,hg,e⟩ := g
    obtain ⟨n,h⟩ := (peak_immersion p w x).exists
    obtain ⟨u,hu⟩ := family_of_tangent h
    exact ⟨n,u,u.near_orbit hu hg e⟩
  push Not at g
  obtain ⟨n,a,b⟩ := ((off_pair p w x y g).and (off_pair p w y x (fun t ht e =>
    g t⁻¹ (inv_mem ht) (inv_smul_eq_iff.mpr e.symm)))).exists
  have : Nonempty L.m := ⟨(Function.ne_iff.mp L.baseGenerator_ne).choose⟩
  exact ⟨n,family_off a b⟩

theorem compact_tests {C : Set s.D} (k : IsCompact C) :
    ∀ᶠ n in atTop, ∃ t : Finset (Family (high L n) Γ L.m),
      (∀ x ∈ C, ∃ u ∈ t, u.Jet x) ∧
      ∀ x ∈ C, ∀ y ∈ C, ∃ u ∈ t, u.Distinguishes (x,y) := by
  classical
  filter_upwards [compact_jets p w k,compact_pairs p w (k.prod k)] with n hn hp
  obtain ⟨t,ht⟩ := hn
  obtain ⟨e,he⟩ := hp
  refine ⟨t ∪ e,fun x hx => ?_,fun x hx y hy => ?_⟩
  · obtain ⟨u,h,j⟩ := ht x hx
    exact ⟨u,Finset.mem_union_left _ h,j⟩
  · obtain ⟨u,h,j⟩ := he (x,y) ⟨hx,hy⟩
    exact ⟨u,Finset.mem_union_right _ h,j⟩

end JSP1045.PinkBridge.FormList
#print axioms JSP1045.PinkBridge.FormList.compact_tests
