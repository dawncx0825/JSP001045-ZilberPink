import JSP1045.MarkHallPoint
import JSP1045.MarkGroupClosed
import OAI.AlgebraicGeometry.ZilberPink.AG.Avoidance
import OAI.AlgebraicGeometry.ZilberPink.AG.SchemeCountable
import OAI.NumberTheory.Transcendence.GeometricPeriods.PeriodBase.Bases
import OAI.NumberTheory.Transcendence.Geo.Point.Residue

/-! A smooth affine open over the generic coefficient point, chosen with
an injective anchor that lies over the prescribed irreducible locus. -/
noncomputable section
namespace JSP1045.BettiFrame.Family

open AlgebraicGeometry CategoryTheory Set Function
open OAI.NumberTheory.Transcendence
open PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
open TopologicalSpace
attribute [local instance high] zar

lemma support_generic {A : Type} [CommRing A] {p : A →+* ℂ} (hp : Injective p)
    (z : Sp A) : (Sp.pt p).support ⤳ z := by
  apply (PrimeSpectrum.le_iff_specializes _ _).mp
  change (Sp.pt p).support.asIdeal ≤ z.asIdeal
  rw [Sp.support_asIdeal_field, Sp.toRingHom_pt, (RingHom.injective_iff_ker_eq_bot p).mp hp]
  exact bot_le

lemma generic_of_countable {T : Type} [Var T] {X : Type} [TopologicalSpace X]
    [NoetherianSpace X] [SecondCountableTopology X] {Z : Set T} (h : ZI Z) (hc : ZC Z)
    (g : T → X) (hg : Continuous g) :
    ∃ x ∈ Z, ∀ y ∈ Z, g x ⤳ g y := by
  let U := {V : Set X | IsOpen V ∧ (g '' Z ∩ V).Nonempty}
  have hu : U.Countable := (countable_isOpen X).mono fun _ s => s.1
  have := hu.to_subtype
  have ne (v : U) : ¬ Z ⊆ (g ⁻¹' v.val)ᶜ := by
    obtain ⟨_,⟨y,hy,rfl⟩,hv⟩ := v.prop.2
    exact fun sub => sub hy hv
  obtain ⟨x,hx,gen⟩ := h.exists_avoid hc.zk
    (fun v : U => show ZC ((g ⁻¹' v.val)ᶜ) from (v.prop.1.preimage hg).isClosed_compl) ne
  refine ⟨x,hx,fun y hy => specializes_iff_forall_open.mpr fun v hv h' => ?_⟩
  exact not_not.mp (gen ⟨v,hv,_,⟨y,hy,rfl⟩,h'⟩)

variable {H : Hall} {G : AGp (Sp ℂ)} {B : AGp (Sp H.A)} {d : G.SemiData}

theorem hall_dense (a : AGp.Cart (Sp.map H.a.toRingHom) G B)
    {Z : Set (Points d)} (h : ZI Z) (hc : ZC Z) :
    ∃ (J : Hall) (f : PeriodBounds.MarkedSystems.Hom J H) (i : Sp J.A ⟶ B.alg.X)
      (x : Points d), IsImmersion i ∧ Injective J.a.toRingHom ∧ f.pt J.a = H.a ∧
      i ≫ B.alg.π = Sp.map f.ψ ∧ x ∈ Z ∧
      i.pt (Sp.pt J.a.toRingHom) = a.alg.hom.pt (points (Points d) x).val ∧
      closure (range i) = closure ((fun y : Points d => a.alg.hom (supp y)) '' Z) := by
  have := GeometricPeriods.hall_countable H
  have := Algebra.FiniteType.isNoetherianRing H.E H.A
  have := LocallyOfFiniteType.isLocallyNoetherian B.alg.π
  have : IsNoetherian B.alg.X := .mk
  have : SecondCountableTopology B.alg.X := second_scheme B.alg.π
  let g : Points d → B.alg.X := fun x => a.alg.hom (supp x)
  have hg : Continuous g := a.alg.hom.continuous.comp supp_isEmbedding.continuous
  obtain ⟨x,hx,gen⟩ := generic_of_countable h hc g hg
  let p := a.alg.hom.pt (points (Points d) x).val
  have e : B.alg.π.pt p = Sp.pt H.a.toRingHom := by
    change B.alg.π.pt (a.alg.hom.pt (points (Points d) x).val) = _
    rw [← Scheme.pt.pt_comp,a.alg.over,Scheme.pt.pt_comp]
    rw [show G.alg.π.pt (points (Points d) x).val = Sp.pt (.id ℂ) from
      (points (Points d) x).prop,Sp.map_pt,Sp.toRingHom_pt,RingHom.id_comp]
  obtain ⟨J,f,i,imm,inj,ef,ei,ex⟩ := hall_point (H := H) B.alg.π p e
  refine ⟨J,f,i,x,imm,inj,ef,ei,hx,ex,?_⟩
  have eq : i (Sp.pt J.a.toRingHom).support = g x := by
    rw [← Scheme.pt.support_pt,ex]
    rfl
  change closure (range i) = closure (g '' Z)
  have sx : {g x} ⊆ range i := singleton_subset_iff.mpr ⟨_,eq⟩
  have ss : {g x} ⊆ g '' Z := singleton_subset_iff.mpr (mem_image_of_mem g hx)
  refine Subset.antisymm (closure_minimal ?_ isClosed_closure) (closure_minimal ?_ isClosed_closure)
  · rintro _ ⟨z,rfl⟩
    apply closure_mono ss
    rw [← eq]
    exact specializes_iff_mem_closure.mp ((support_generic inj z).map i.continuous)
  · rintro _ ⟨y,hy,rfl⟩
    exact closure_mono sx (specializes_iff_mem_closure.mp (gen y hy))

end JSP1045.BettiFrame.Family
#print axioms JSP1045.BettiFrame.Family.hall_dense
