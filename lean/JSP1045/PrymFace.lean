import JSP1045.PrymPool
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Deformation.Interior
noncomputable section
namespace JSP1045.Prym.FreeBase
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink AG Jacobi Transport Analytic

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {S : AffineChart E} {α : Type} [Finite α] (B : FreeBase S α)

def branch (c h : α → S.A) (i : α) : B.Y.A :=
  B.x.ψ (c i) - B.t * B.x.ψ (h i) - B.t ^ 2 * B.k i

theorem exterior (c h : α → S.A) :
    OpenImm (fun p : B.star.U.Pt =>
      let y := B.star.loc.pt p
      ((B.x.pt y,y B.t), y ∘ B.branch c h)) := by
  have : _root_.AlgebraicGeometry.Smooth (model ((S.Pt × ℂ) × (α → ℂ))).π :=
    smooth_prod (smooth_prod inferInstance smooth_complex) (smooth_pi fun _ => smooth_complex)
  apply Charted.interior (Y := B.Y) B.chart _ B.star B.dim
    (fun y => ((B.x.pt y,y B.t), y ∘ B.branch c h))
  · intro X v f m
    exact ((into_hall S.H (fun _ => m _)).prodMk (m _)).prodMk
      (morph_pi_iff.mpr fun _ => m _)
  · intro p tp q tq eq
    apply B.independent tp tq
    obtain ⟨d,v⟩ := Prod.mk.inj eq
    refine Prod.ext d ?_
    obtain ⟨x,t⟩ := Prod.mk.inj d
    have e (j : S.A) : p (B.x.ψ j) = q (B.x.ψ j) := DFunLike.congr_fun x j
    funext i
    have u := congrFun v i
    simp only [Function.comp_apply,branch,map_sub,map_mul,map_pow,e,t] at u
    exact mul_left_cancel₀ (pow_ne_zero 2 (show q B.t ≠ 0 from tq)) (sub_right_inj.mp u)

/-- Preserve the entire central face while discarding bad interior parameters. -/
theorem restrict (d : B.Y.A) (face : ∀ (j : Hom S.H B.Y.H), j.ψ B.t = 0 → IsUnit (j.ψ d)) :
    ∃ (C : FreeBase S α) (l : Hom C.Y.H B.Y.H), l.Inlet d ∧ C.x = B.x.comp l ∧
      C.t = l.ψ B.t ∧ C.k = l.ψ ∘ B.k := by
  obtain ⟨j,_,t,_⟩ := B.reach 1 one_ne_zero
  have ne : d ≠ 0 := fun hd => (face j t).ne_zero (hd ▸ map_zero j.ψ)
  obtain ⟨a⟩ := AffineChart.away (X := B.Y) ne
  let y := a.loc.ψ ∘ B.ξ
  let t' := a.loc.ψ B.t
  have chart : Charted E (splice y t') := by
    convert B.chart.map (AffineChart.algHom a.loc) a.etale using 2
    funext i; cases i <;> rfl
  have tn : t' ≠ 0 := by
    obtain ⟨p,hp⟩ := (chart.dense none).nonempty
    exact fun h => hp ((congrArg p h).trans (map_zero p))
  obtain ⟨v⟩ := AffineChart.away (X := a.U) tn
  refine ⟨⟨⟨a.U,B.x.comp a.loc,_,y,t',chart,?_,v⟩,a.loc.ψ ∘ B.k,?_,B.dim⟩,
    a.loc,a.inlet,rfl,rfl,rfl⟩
  · intro f hf
    obtain ⟨u,x,z,n⟩ := B.reach f hf
    obtain ⟨g,hg⟩ := a.factor u (face u z)
    subst u
    refine ⟨g,x,z,?_⟩
    have m := MvPolynomial.comp_aeval_apply B.ξ (AffineChart.algHom a.loc) f
    change g.ψ (MvPolynomial.aeval (fun i => (AffineChart.algHom a.loc) (B.ξ i)) f) ≠ 0
    rw [← m]
    exact n
  · intro p hp q hq eq
    exact a.inj (B.independent (x₁ := a.loc.pt p) (x₂ := a.loc.pt q) hp hq eq)

end JSP1045.Prym.FreeBase
#print axioms JSP1045.Prym.FreeBase.exterior
#print axioms JSP1045.Prym.FreeBase.restrict
