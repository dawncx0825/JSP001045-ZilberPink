import JSP1045.PrymNormalizeExact
import JSP1045.PrymNearNatural

/-! On a compact center with no punctures the cut relation is exactly
the graph of the injection of invariant cycles. -/
noncomputable section
set_option maxHeartbeats 350000
namespace JSP1045.Prym.Near.Corners
open Set Function
open OAI.NumberTheory.Transcendence Betti
variable {M : Type} [TopologicalSpace M] {p : C(M,ℂ)} {d : C(M,M)}
    {P N : Set M} {V : Set ℂ} {ε : ℝ} (C : Corners p d P N)

lemma uncut (empty : P = ∅) (t : ℂ) : Injective (C.cut t) := by
  have : IsEmpty P := ⟨fun i => Set.notMem_empty _ (empty.le i.prop)⟩
  have all (x : M) : x ∈ C.A := fun h => by
    obtain ⟨i,_⟩ := mem_iUnion.mp h
    exact isEmptyElim i
  let f : C(fiber p t,fiber C.clock t) := ⟨fun u => ⟨⟨u.val,all _⟩,u.prop⟩,
    (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  apply LeftInverse.injective (g := pullH ℚ f 1)
  intro x
  let i := onLevel (p := C.clock) (q := p) (U := {t}) (subVal C.A) (fun _ => rfl)
  change pullH ℚ f 1 (pullH ℚ i 1 x) = x
  rw [← pullH_comp_apply,show i.comp f = ContinuousMap.id _ from rfl,pullH_id,LinearMap.id_apply]

def unpunctured (p : C(M,ℂ)) (empty : P = ∅) : punct p P ≃ₜ fiber p 0 :=
  Homeomorph.setCongr (by ext x; simp [punct,empty])

end JSP1045.Prym.Near.Corners

namespace JSP1045.Prym.Central
open AlgebraicGeometry CategoryTheory Function Set
open OAI.NumberTheory.Transcendence Betti Cell
open Near Near.Corners Near.Corners.Comparison

variable {T : Scheme.{0}} {X : SFT T} {L : X.X.Line} {a : X.X.Raw}
    (D : DoubleCover L (a^2)) (ha : L.Reg a) (s : T.pt ℂ)
    {M : Type} [TopologicalSpace M] [T2Space M] {p : C(M,ℂ)} {d : C(M,M)}
    {P N : Set M} {V : Set ℂ} {ε : ℝ} {C : Corners p d P N}
    (g : (total D ha).pt s ≃ₜ punct p P) (empty : P = ∅)
    (e : ∀ x, p (d x) = p x)
    (deck : ∀ z, (g ((switch D ha).an s z)).val = d (g z).val)

include empty deck in
theorem compact_rel (B : C.Comparison V ε) (ex : B.S.range = B.delta.ker) :
    ∃ i : (pair (glue D ha)).HB s ℚ 1 →ₗ[ℚ] minusSpace d e ε,
      Function.Injective i ∧ i.range = (B.logMinus e).ker ∧
      ∀ v w, B.Rel (v : minusSpace d e ε).val (moved D ha s g w) ↔ i w = v := by
  let k := g.trans (unpunctured p empty)
  have h (z) : k ((switch D ha).an s z) = onLevel (U := {(0:ℂ)}) d e (k z) :=
    Subtype.ext (deck z)
  obtain ⟨inj,eq⟩ := specialize_equiv D ha s k e h B ex
  refine ⟨specializeMinus D ha s k e h B,inj,eq,fun v w => ?_⟩
  have t : moved D ha s g w = puncture p P (moved D ha s k w) := by
    unfold moved puncture
    rw [LinearMap.comp_apply,LinearMap.comp_apply,← pullH_comp_apply]
    rfl
  rw [t,Near.Corners.Comparison.Rel,B.embed_puncture,(C.uncut empty _).eq_iff]
  exact ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩

end JSP1045.Prym.Central
#print axioms JSP1045.Prym.Central.compact_rel
