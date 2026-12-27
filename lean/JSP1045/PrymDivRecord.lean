import JSP1045.PrymFilAnchors
import JSP1045.PrymFilPoint
import JSP1045.PrymDivMasks

/-! Fix a marked point over the coefficient field and use a single
function on the open affine window. Its values at all zeros are
rational and distinguish two of the original marked sections. -/
noncomputable section
set_option maxHeartbeats 210000
namespace JSP1045.Prym.NodeOrbit.Family
open AlgebraicGeometry CategoryTheory Scheme SFT Function Set TopologicalSpace
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems
open Graph Central
variable {K V : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} (F : Family (K := K) M)
    (e : Pass V F.a.J)
    {k : Type} [Field k] {φ : V.A →+* k}
    {P : SNC k} (a : Cart (Sp.map (φ.comp e.ψ)) P.bar F.Z.bar)

theorem marked_support (d : I → (Sp V.A ⟶ F.Z.U.X))
    (hd : ∀ i, d i ≫ F.Z.U.π = Sp.map e.ψ) (hm : ∀ i, (d i).rawMap F.sectionU = 0)
    (inj : Function.Injective (fun i => Sp.map V.a.toRingHom ≫ d i ≫ F.Z.j.hom))
    (τ : k →+* ℂ) (ext : τ.comp φ = V.a.toRingHom) :
    ∃ p : I → P.bar.ratPt, Function.Injective (fun i => (p i).val.support) ∧
      (∀ i, a.hom (p i).val.support ∈ range F.Z.j.hom) ∧
      (∀ i, ¬ IsUnit (a.hom.rawMap F.m.s (p i).val.support)) ∧
      ∀ (σ : k →+* ℂ) i, (a.hom.pt ((p i).val.map σ)).hom =
        Sp.map (σ.comp φ) ≫ d i ≫ F.Z.j.hom := by
  let q (i : I) : F.Z.bar.pt (Sp.pt (φ.comp e.ψ)) :=
    ⟨(d i ≫ F.Z.j.hom).pt (Sp.pt φ), by
      rw [← pt.pt_comp,Category.assoc,F.Z.j.over,hd,Sp.map_pt,Sp.toRingHom_pt]⟩
  let p (i : I) : P.bar.ratPt := a.ratEquiv.symm (q i)
  have val (i) : a.hom.pt (p i).val = (d i ≫ F.Z.j.hom).pt (Sp.pt φ) :=
    congrArg Subtype.val (a.ratEquiv.apply_symm_apply (q i))
  have eq (σ : k →+* ℂ) (i : I) : (a.hom.pt ((p i).val.map σ)).hom =
      Sp.map (σ.comp φ) ≫ d i ≫ F.Z.j.hom := by
    have h := congrArg pt.hom (val i)
    change (p i).val.hom ≫ a.hom = Sp.map φ ≫ d i ≫ F.Z.j.hom at h
    change (Sp.map σ ≫ (p i).val.hom) ≫ a.hom = _
    rw [Category.assoc,h,Sp.map_comp,Category.assoc]
  refine ⟨p,?_,?_,?_,eq⟩
  · intro i j h
    have hp : p i = p j := P.bar.support_injective h
    apply inj
    simp only [← ext,← eq,hp]
  · intro i
    exact ⟨(d i) (Sp.pt φ).support,(congrArg pt.support (val i)).symm⟩
  intro i unit
  have hz : (p i).val.eval (a.hom.rawMap F.m.s) = 0 := by
    rw [← pt.eval_pt,val,pt.pt_comp,pt.eval_pt,pt.eval_pt,show (d i).rawMap (F.Z.j.hom.rawMap F.m.s) = 0 from hm i,map_zero]
  exact (unit.map (p i).val.evalOs).ne_zero hz

open scoped Classical

theorem marked_function [Nontrivial I]
    (u : Cart (Sp.map (φ.comp e.ψ)) P.U F.Z.U) (sq : u.Comm a P.j F.Z.j)
    (pe : e.Pointed) (hz : ∀ i, e.ψ (F.a.coord i) = 0)
    (inj : Function.Injective K.a.toRingHom) (iz : Function.Injective z)
    (τ : k →+* ℂ) (ext : τ.comp φ = V.a.toRingHom)
    {L : P.bar.X.Line} {B : P.bar.X.IdealSheafData}
    (hs : SimpleSection P.bar L (a.hom.rawMap F.m.s) B)
    (dim : ∀ x, P.U.π.rdim x = 1)
    (aff : IsAffineOpen P.j.hom.opensRange) (E : F.Split) :
    ∃ (Z : P.bar.X.Raw) (x : P.bar.X),
      P.bar.X.𝒪.RegOn (range P.j.hom) Z ∧ x ∈ range P.j.hom ∧
      (∀ y : P.bar.X.pt ℂ, y.support ∈ range P.j.hom →
        ¬ IsUnit (a.hom.rawMap F.m.s y.support) →
        y.eval Z = if y.support = x then 1 else 0) ∧
      ∀ (σ : k →+* ℂ) (s : V.Pt), σ.comp φ = s.toRingHom →
        ∃ x₁ x₂ : (nodes (X := F.Z.U) E F.regular).pt (F.targetMap e s),
          ∀ y₁ y₂ : P.bar.X.pt ℂ, P.bar.π.pt y₁ = Sp.pt σ → P.bar.π.pt y₂ = Sp.pt σ →
          a.hom.pt y₁ = (F.Z.j.an _ ((glue E F.regular).an _ x₁)).val →
          a.hom.pt y₂ = (F.Z.j.an _ ((glue E F.regular).an _ x₂)).val →
          y₁.support = x ∧ y₂.support ≠ x := by
  obtain ⟨d,hd,hm,di⟩ := F.original_points e pe hz inj iz
  obtain ⟨p,mono,rng,zr,eq⟩ := F.marked_support e a d hd hm di τ ext
  obtain ⟨i,j,ne⟩ := exists_pair_ne I
  let x := (p i).val.support
  have hx : x ∈ range P.j.hom := by
    rw [SnPair.range_pullback sq.pb]
    exact rng i
  obtain ⟨g,hg,k₀⟩ := interpolate P dim hs aff hx
    (Classical.byContradiction fun h => zr i ((hs.unit _).mpr h))
  refine ⟨g,x,hg,hx,?_,?_⟩
  · intro y hy ys
    have m := k₀ _ hy (Classical.byContradiction fun h => ys ((hs.unit _).mpr h))
    have zero : ∀ r ∈ IsLocalRing.maximalIdeal (P.bar.X.Os y.support), y.evalOs r = 0 :=
      fun r h => by
        by_contra n
        exact h ((isUnit_map_iff y.evalOs _).mp (isUnit_iff_ne_zero.mpr n))
    change (if y.support = x then g y.support - 1 else g y.support) ∈ _ at m
    split_ifs at m ⊢ with H
    · have t := zero _ m
      rw [map_sub,map_one,sub_eq_zero] at t
      exact t
    · exact zero _ m
  intro σ s hσ
  obtain ⟨l,hl⟩ := F.named_nodes e E d hd hm s
  have h (u : I) (y : P.bar.X.pt ℂ) (hw : P.bar.π.pt y = Sp.pt σ)
      (r : a.hom.pt y = (F.Z.j.an _ ((glue E F.regular).an _ (l u))).val) :
      y.support = (p u).val.support := by
    have ay : a.hom.pt y = a.hom.pt ((p u).val.map σ) := by
      apply pt.ext
      rw [r,eq,hσ,hl]
    have by' : P.bar.π.pt ((p u).val.map σ) = Sp.pt σ := by
      change (P.bar.π.pt (p u).val).map σ = _
      rw [(p u).property, Sp.pt_map, RingHom.comp_id]
    rw [a.pb.pt_ext ay (hw.trans by'.symm),pt.support_map]
  refine ⟨l i,l j,fun y₁ y₂ h₁ h₂ g₁ g₂ => ⟨h i y₁ h₁ g₁,?_⟩⟩
  exact fun h₃ => ne (mono (h₃.symm.trans (h j y₂ h₂ g₂)))

end JSP1045.Prym.NodeOrbit.Family
#print axioms JSP1045.Prym.NodeOrbit.Family.marked_function

