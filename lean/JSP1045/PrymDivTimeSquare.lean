import JSP1045.PrymDivTimeEdge

/-! Extend the clock map over the entire edge as a map of smooth
pairs with the same normal parameter. -/
noncomputable section
namespace JSP1045.Prym.Cusp
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Tangent Transport Coefficients LegendreFamily

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {H U : Hall} {e : Edge H.A U.A}

theorem time_square (p : Hom U (line E).H) (t : p.ψ ((line E).X ()) = e.loc e.t)
    (h : E ≤ H.E) (σ : E →+* e.A) (b : e.base.comp σ = Plain.fieldHom H h)
    (o : e.loc.comp σ = Plain.fieldHom U p.le) :
    ∃ (F : e.Square (standard E).edge) (g : Hom H (standard E).D),
      F.e = 1 ∧ F.face = g.ψ ∧ F.openMap.comp (toLine E).ψ = p.ψ := by
  let B := standard E
  have hu : IsUnit (B.poly.eval₂ σ (fun _ => e.t)) := by
    change IsUnit ((MvPolynomial.eval₂Hom σ (fun _ => e.t))
      (MvPolynomial.X none ^ 2 - 1 : MvPolynomial (Option Empty) E))
    rw [map_sub,map_pow,map_one,MvPolynomial.eval₂Hom_X']
    exact time_unit p t
  let v := B.lift σ (fun _ => e.t) hu
  have vt : v B.edge.t = e.t := Plain.lift_X ..
  have hg : B.face.Defined H h Empty.elim := by
    have k : B.face.poly = -1 := by simp [B,standard,BoundaryPair.face,splice]
    change IsUnit ((MvPolynomial.eval₂Hom (Plain.fieldHom H h) Empty.elim) B.face.poly)
    rw [k,map_neg,map_one]
    exact isUnit_one.neg
  let g := B.face.liftHom H h Empty.elim hg
  have fac : g.ψ.comp B.edge.base = e.base.comp v := by
    apply B.ext_ring
    · intro z
      change g.ψ (B.base.ψ (algebraMap E B.A z)) = e.base (v (algebraMap E B.A z))
      rw [B.base.comm,g.comm,show v (algebraMap E B.A z) = σ z from B.lift_base ..]
      exact (DFunLike.congr_fun b z).symm
    · rintro (_|i)
      · change g.ψ (B.base.ψ (B.X none)) = e.base (v (B.X none))
        rw [B.base_X]
        change g.ψ 0 = e.base (v B.edge.t)
        rw [map_zero,vt,e.zero]
      exact i.elim
  let F := e.square (F := B.edge) v g.ψ 1 (by simpa using vt) fac
  have loc (z) : F.openMap (B.loc.ψ z) = e.loc (v z) :=
    DFunLike.congr_fun F.onOpen z
  refine ⟨F,g,rfl,rfl,?_⟩
  apply (line E).ext_ring
  · intro z
    rw [RingHom.comp_apply,(toLine E).comm,p.comm]
    change F.openMap (algebraMap E B.open.A z) = _
    have k : B.loc.ψ (algebraMap E B.A z) = algebraMap E B.open.A z := B.loc.comm _
    rw [← k,loc,show v (algebraMap E B.A z) = σ z from B.lift_base ..]
    exact DFunLike.congr_fun o z
  · rintro ⟨⟩
    rw [RingHom.comp_apply,toLine_X,t]
    change F.openMap (B.open.X none) = _
    rw [← B.loc_X,loc]
    exact congrArg e.loc vt

end JSP1045.Prym.Cusp
#print axioms JSP1045.Prym.Cusp.time_square
