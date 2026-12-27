import JSP1045.MarkedConjugate

/-! The period comparison need only be supplied on the fixed complex fibre.
The transfer to every other fibre uses base change of the marked sections. -/
noncomputable section
namespace JSP1045.Presentation
open AlgebraicGeometry CategoryTheory Matrix Module Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open Cell Geo MumfordTate SFT
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
open OAI.AlgebraicGeometry.ZilberPink.Period
open BettiFrame.Family
variable {G : AGp (Sp ℂ)} {d : G.SemiData} {Y O : Set (Points d)}
    (p : Presentation d Y O)

structure ComparisonData where
  H : Hall
  P : SNC H.A
  y : Option (Fin 1) → (SFT.base (Sp H.A) ⟶ P.U)
  f : Pass p.X.H H
  model : ∀ z ∈ p.F, ∃ t : p.X.H.Pt, p.X.coords t = p.T.fst z ∧
    PresentsAt d P y (f.toHom.pt t) (p.j z)
  compat : ∀ (t : p.X.H.Mark) {G' : AGp (Sp ℂ)} (d' : G'.SemiData)
    (x : G'.ratPt) (v : LieG G'),
    Presents d' P y (f.lift t) x → expG d' v = x →
    ∃ A : Matrix (Option (BettiFrame.Index G')) p.X.n ℂ,
      Function.Surjective A.mulVecLin ∧
      (p.X.V.fiber t).IsHom ((BettiFrame.data d').homology.markedMHS v) A

theorem compare (C : p.ComparisonData) (σ : QGal) : p.AtConjugate σ := by
  intro k x hx h
  obtain ⟨t,ht,hp⟩ := C.model x hx
  let s := p.X.lift k (p.T.fst (qconj σ x))
  have loc : p.X.H.loc s = qconj σ t := by
    apply (hall_coord_imm p.X.H p.X.coord p.good.adjoin).imm.injective
    change p.X.place s = p.X.coords (qconj σ t)
    have eq : QMorph p.X.coords := qmorph_hall_coord p.X.H p.X.coord
    rw [p.good.section_lift k _ h,← eq.qconj_apply,ht,p.T.qmorph_fst.qconj_apply]
  let d' := d.baseChange (Sp.map σ.toAlgHom.toRingHom)
  let c := G.cart (Sp.map σ.toAlgHom.toRingHom)
  have h' : Presents d' C.P C.y (C.f.lift s) (twistAdd d d' σ c (p.j x)) := by
    change PresentsAt d' C.P C.y (C.H.loc (C.f.lift s)) _
    rw [C.f.loc_lift,loc,← (qmorph_hall_hom C.f.toHom).qconj_apply]
    exact conjugate_present d d' σ c C.P C.y hp
  exact fun v e => C.compat s d' _ v h' e

end JSP1045.Presentation
