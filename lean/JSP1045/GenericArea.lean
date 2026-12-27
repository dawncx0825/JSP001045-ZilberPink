import JSP1045.RelativeRigidity
import OAI.AlgebraicGeometry.ZilberPink.AG.QSch

/-! It suffices to construct the fibre chart at points generic over the
algebraic numbers.  No genericity in the analytic topology is assumed. -/
noncomputable section
namespace JSP1045
open Set Module Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
open OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.Direct
open OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

def GenericPoint {X : Type} [Var X] [QForm X] (Z : Set X) (z : X) : Prop :=
  z ∈ Z ∧ ∀ T : Set X, ZC T → Defined T → z ∈ T → Z ⊆ T

theorem generic_area {X : Type} [Var X] [QForm X] {Z A : Set X}
    (hi : ZI Z) (cz : ZC Z) (sub : A ⊆ Z) (op : ∀ y ∈ A, A ∈ 𝓝[Z] y) :
    ∀ᶠ y in residual A, GenericPoint Z y.val := by
  let L := {T : Set X | ZC T ∧ Defined T ∧ ¬ Z ⊆ T}
  have count : L.Countable := by
    apply (countable_defined_zk (X := X)).mono
    intro T h
    exact ⟨h.1.zk,h.2.1⟩
  have := count.to_subtype
  have avoid : ∀ᶠ y in residual A, ∀ T : L, y.val ∉ T.val := by
    apply eventually_countable_forall.mpr
    intro T
    apply residual_of_dense_open (T.prop.1.isClosed.preimage continuous_subtype_val).isOpen_compl
    intro y
    apply mem_closure_iff_frequently.mpr
    change ∃ᶠ z in 𝓝 y, z.val ∉ T.val
    apply (frequently_nhds_subtype_iff A y (fun z => z ∉ T.val)).mpr
    intro h
    have mem : T.val ∈ 𝓝[Z] y.val := by
      have h' : ∀ᶠ z in 𝓝[A] y.val, z ∈ T.val := h.mono fun _ hz => not_not.mp hz
      exact (show ∀ᶠ z in 𝓝[Z] y.val, z ∈ A from op y y.prop).mp
        (eventually_nhdsWithin_iff.mp h' |>.filter_mono nhdsWithin_le_nhds)
    exact T.prop.2.2 ((subset_zcl_of_germ hi cz.zk (sub y.prop) mem).trans T.prop.1.zcl_eq.subset)
  filter_upwards [avoid] with y hy
  refine ⟨sub y.prop,fun T c d m => ?_⟩
  by_contra hn
  exact hy ⟨T,c,d,hn⟩ m

theorem generic_rigidity {q : Question} {B : Type}
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    (b : q.Space →L[ℂ] B) (good : q.X.Good)
    (chart : ∀ z, GenericPoint q.Z z → z ∈ q.sector → Nonempty (FibreChart q b z)) :
    q.Rigid := by
  apply relative_rigidity (b := b) good
  intro x σ h eq
  have sub : q.Zq σ x ⊆ q.Z := fun _ hy => eq.subset (area_hull hy)
  have op : ∀ y ∈ q.Zq σ x, q.Zq σ x ∈ 𝓝[q.Z] y := by
    intro y hy
    rw [← eq,← area_hull_eq hy,σ.nhdsWithin_hull (h.repoint hy).mem]
    exact h.germ_of_mem good hy
  filter_upwards [generic_area (eq ▸ σ.zi_hull h.mem) (eq ▸ σ.zc_hull h.mem) sub op]
    with y hy using chart y.val hy (area_sector y.prop)

end JSP1045
