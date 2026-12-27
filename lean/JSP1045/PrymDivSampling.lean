import JSP1045.PrymDivRecord
import JSP1045.PrymDivPatterns
import JSP1045.PrymDivField

/-! Select all interpolation classes on the coefficient curve. The
same finite collection serves every embedding into ℂ. -/
noncomputable section
set_option maxHeartbeats 305000
namespace JSP1045.Prym.NodeOrbit.Family
open AlgebraicGeometry CategoryTheory Scheme SFT Function Set TopologicalSpace
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems
open Graph Central
variable {K V : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} (F : Family (K := K) M)
    (e : Pass V F.a.J)
    {k : Type} [Field k] {φ : V.A →+* k}
    {P : SNC k} (a : SnPair.Cart (Sp.map (φ.comp e.ψ)) P F.Z)
    (D : F.CompleteSplit) (E : F.Split)
set_option quotPrecheck false
local notation "s₀" => a.bar.hom.rawMap F.m.s

structure Anchors (n : ℕ) where
  W : P.bar.X.Opens
  cover : leftOpen P ⊔ W = ⊤
  cov : (range P.j.hom)ᶜ ⊆ W
  unit : ∀ x ∈ (leftOpen P ⊓ W : P.bar.X.Opens), IsUnit (s₀ x)
  boundary : ∀ x ∉ range P.j.hom, ¬ IsUnit (s₀ x)
  hu : IsAffineOpen (leftOpen P)
  hv : IsAffineOpen W
  huv : IsAffineOpen (leftOpen P ⊓ W)
  G : Type
  [fin : Fintype G]
  g : G → P.bar.X.Raw
  rg : ∀ i, P.bar.X.𝒪.RegOn W (g i)
  f : P.bar.X.Raw
  rf : P.bar.X.𝒪.RegOn (leftOpen P) f
  values (σ : k →+* ℂ) (s : V.Pt) (hs : σ.comp φ = s.toRingHom)
    (hb : (Sp.map (φ.comp e.ψ)).pt (Sp.pt σ) = F.targetMap e s)
    [Finite ((nodes (X := F.Z.bar) D F.m.transverse.sr).pt (F.targetMap e s))]
    (card : Nat.card ((nodes (X := F.Z.bar) D F.m.transverse.sr).pt (F.targetMap e s)) ≤ n) :
    let t := F.targetMap e s
    let N₁ := (nodes (X := F.Z.bar) D F.m.transverse.sr).pt t
    let N₂ := (nodes (X := F.Z.U) E F.regular).pt t
    let z₁ := (glue D F.m.transverse.sr).an t
    let z₂ := (F.Z.j.an t).comp ((glue E F.regular).an t)
    (∃ β : G → N₁ → ℂ,
      (∀ χ : N₁ → ℚ, (∀ z w, z₁ z = z₂ w → χ z = 0) →
         algebraMap ℚ ℂ ∘ χ ∈ Submodule.span ℂ (range β)) ∧
      ∀ i, PotentialsAt D a.bar hb (nodePair P (rg i) (leftOpen P)) (β i)) ∧
    (∃ (χ : N₁ → ℚ) (x₁ x₂ : N₂),
      (∀ z w, z₁ z = z₂ x₁ → z₁ w = z₂ x₂ → χ w ≠ χ z) ∧
      PotentialsAt D a.bar hb (anchorPair P rf W) (algebraMap ℚ ℂ ∘ χ))

attribute [instance] Anchors.fin

theorem anchors [Nontrivial I] [IsAffine P.U.X]
    (pe : e.Pointed) (hz : ∀ i, e.ψ (F.a.coord i) = 0)
    (inj : Function.Injective K.a.toRingHom) (iz : Function.Injective z)
    (τ : k →+* ℂ) (ext : τ.comp φ = V.a.toRingHom)
    (dim : ∀ x, P.U.π.rdim x = 1)
    {j : F.openTotal E ⟶ F.fullTotal D} [IsOpenImmersion j.hom]
    (hov : Over D F.m.transverse.sr F.Z.j.hom E j.hom)
    (n : ℕ) : Nonempty (F.Anchors e a D E n) := by
  obtain ⟨B,W,hs,bd,u,cov,top,hu,hv,hw⟩ :=
    field_cover a dim F.m.transverse F.m.boundary
  obtain ⟨f,x,rf,hx,ev,mark⟩ := F.marked_function e a.bar a.U a.comm pe hz inj iz τ ext hs dim hu E
  obtain ⟨G,fg,g,r,generates⟩ := window_samples P.bar W hv n
  have rg : ∀ i, P.bar.X.𝒪.RegOn W (g i) := fun i => P.bar.X.regOn_𝒪.mpr (r i)
  letI : Fintype G := fg
  refine ⟨⟨W,top,cov,u,bd,hu,hv,hw,G,g,rg,f,rf,?_⟩⟩
  intro σ s eσ hb fin card
  exact ⟨deleted_data D E a.bar hb u hov a.U a.comm n card cov g rg generates,
    marked_data D E a.bar hb u rf x hx ev (mark σ s eσ)⟩

end JSP1045.Prym.NodeOrbit.Family
#print axioms JSP1045.Prym.NodeOrbit.Family.anchors

