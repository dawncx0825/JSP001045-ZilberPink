import JSP1045.HallCover

/-! A marked family on a smooth affine variety over a number field.
Only a single parameter fibre is prescribed. Its conjugate charts will
be obtained automatically after any allowed change of coordinates. -/
noncomputable section
namespace JSP1045.HallTile
open AlgebraicGeometry CategoryTheory Set Matrix Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open Cell Geo MumfordTate SFT
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
open OAI.AlgebraicGeometry.ZilberPink.Period
open OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
open BettiFrame.Family
variable {G : AGp (Sp ℂ)} {d : G.SemiData} {Y : Set (Points d)} {Z : Set (Points d)}
  {H J K : Hall} {P : SNC H.A} {y : Option (Fin 1) → (SFT.base (Sp H.A) ⟶ P.U)}

structure Model (d : G.SemiData) (Y : Set (Points d)) (Z : Set (Points d))
    (P : SNC H.A) (y : Option (Fin 1) → (SFT.base (Sp H.A) ⟶ P.U)) where
  I : FI
  C : FI
  L : FI
  b : I → H.A
  t : I → ℂ
  coeff : C → H.A
  a : C → ℂ
  eqn : L → H.A
  generic : GenericPoint univ t
  branches : ((fun s : H.Pt => fun k => s (coeff k)) ''
      {s | ∀ k, s (b k) = t k}).Finite
  S : Set H.Pt
  fibre : ∀ s, s ∈ S ↔ (fun k => s (coeff k)) = a
  fixed : ∀ s ∈ S, ∀ k, s (b k) = t k
  c : ZC S
  j : H.Pt → Points d
  chart : letI : Fact (ZLC S) := ⟨c.zlc⟩; FiniteChart S j
  cov : ∀ r : H.A, r ≠ 0 →
    ∃ O, ZO O ∧ (Z ∩ O).Nonempty ∧ Z ∩ O ⊆ j '' (S ∩ {z | z r ≠ 0})
  eq : ∀ s ∈ S, j s ∈ Y ↔ ∀ k, s (eqn k) = 0
  tag : ∀ σ : QGal, (qconj σ '' S ∩ S).Nonempty →
      ∃ e : Transport d d, e.e '' Y = Y ∧ ∀ z ∈ S, e.e (j z) = j (qconj σ z)
  model : ∀ s ∈ S, PresentsAt d P y s (j s)

namespace Model
variable (p : Model d Y Z P y)

theorem stable (σ : QGal) (h : (qconj σ '' p.S ∩ p.S).Nonempty) :
    qconj σ '' p.S ⊆ p.S := by
  obtain ⟨_,⟨z,hz,rfl⟩,hz'⟩ := h
  rintro _ ⟨w,hw,rfl⟩
  apply (p.fibre _).mpr
  funext k
  refine Eq.trans ?_ (congrFun ((p.fibre _).mp hz') k)
  rw [qconj_hall,qconj_hall]
  exact congrArg σ ((congrFun ((p.fibre _).mp hw) k).trans
    (congrFun ((p.fibre _).mp hz) k).symm)

lemma pull_tag (f : Pass J H) (σ : QGal)
    (h : (qconj σ '' (f.toHom.pt ⁻¹' p.S) ∩ (f.toHom.pt ⁻¹' p.S)).Nonempty) :
    qconj σ '' (f.toHom.pt ⁻¹' p.S) ⊆ (f.toHom.pt ⁻¹' p.S) ∧
      ∃ e : Transport d d, e.e '' Y = Y ∧ ∀ z ∈ f.toHom.pt ⁻¹' p.S,
        e.e ((p.j ∘ f.toHom.pt) z) = (p.j ∘ f.toHom.pt) (qconj σ z) := by
  obtain ⟨_,⟨z,hz,rfl⟩,hz'⟩ := h
  have c := (qmorph_hall_hom f.toHom).qconj_apply σ
  have a : (qconj σ '' p.S ∩ p.S).Nonempty := ⟨_,⟨_,hz,c z⟩,hz'⟩
  obtain ⟨e,he,eq⟩ := p.tag σ a
  refine ⟨?_,e,he,fun z hz => ?_⟩
  · rintro _ ⟨w,hw,rfl⟩
    exact p.stable σ a ⟨_,hw,c w⟩
  · exact (eq _ hz).trans (congrArg p.j (c z))

theorem generators (f : Pass J H) :
    ∃ (i : FI) (ρ : one i → J.A) (ι : p.I → i) (κ : p.C → i) (l : p.L → i),
      Algebra.adjoin J.E (range ρ) = ⊤ ∧
      (∀ k, ρ (0,ι k) = f.ψ (p.b k)) ∧
      (∀ k, ρ (0,κ k) = f.ψ (p.coeff k)) ∧
      (∀ k, ρ (0,l k) = f.ψ (p.eqn k)) := by
  classical
  obtain ⟨s,hs⟩ := Algebra.FiniteType.out (R := J.E) (A := J.A)
  let i := FI.of (p.I ⊕ p.C ⊕ p.L ⊕ ↥s)
  let ρ : one i → J.A := fun z => Sum.elim (f.ψ ∘ p.b)
    (Sum.elim (f.ψ ∘ p.coeff) (Sum.elim (f.ψ ∘ p.eqn) Subtype.val)) z.2
  refine ⟨i,ρ,Sum.inl,fun k => .inr (.inl k),fun k => .inr (.inr (.inl k)),
    ?_,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  apply top_unique
  rw [← hs]
  apply Algebra.adjoin_mono
  exact fun t ht => ⟨(0,.inr (.inr (.inr ⟨t,ht⟩))),rfl⟩
end Model
end JSP1045.HallTile
