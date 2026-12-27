import JSP1045.MarkWeightCoordinates
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Cohomology

/-! Recover Hodge and weight coordinates of the node panel after
transporting its marking back along an algebraic cartesian square. -/
noncomputable section
set_option maxHeartbeats 340000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Function Module Matrix
open OAI.NumberTheory.Transcendence Cell Groups PeriodBounds.GeometricFamilies
open BettiFrame.Family
local notation "η" => algebraMap ℚ ℂ
variable {A B : Type} [CommRing A] [CommRing B] {n : Type} [Fintype n] [DecidableEq n]
    {M : MHS n}

theorem descend [CohomologyFiberLaws]
    {Y : Cell (SchFT B)} {X : Cell (SchFT A)} {σ : A →+* B}
    {t : (Sp B).pt ℂ} {s : (Sp A).pt ℂ} {f : Cell.Along Y X (Sp.map σ)}
    (h : f.IsCart) (e : (Sp.map σ).pt t = s)
    (b : Basis n ℚ (Y.HB t ℚ 1)) (m : FitsMHS _ b M) :
    FitsMHS s (b.map (h.pullBEquiv ℚ 1 e).symm) M := by
  obtain ⟨W,hw,_⟩ := CohomologyFiberLaws.mhs (b.map (h.pullBEquiv ℚ 1 e).symm)
  have a : FitsMHS _ b W := hw.pull h e (fun j => by
    rw [Basis.map_apply]
    exact (h.pullBEquiv ℚ 1 e).apply_symm_apply _)
  rw [(CohomologyFiberLaws.mhs b).unique m a]
  exact @hw

theorem ordinary_weight [Geo.Mixed]
    (P : SNC A) {D : SchFT A} [Smooth D.π] [IsProjective D.π] (j : D ⟶ P.U)
    (t : A →+* ℂ) (b : Basis n ℚ ((pair j).HB (Sp.pt t) ℚ 1)) (m : FitsMHS _ b M)
    (v : n → ℚ) :
    let w := forgetB (Sp.pt t) ℚ 1 j (b.equivFun.symm v)
    (w = 0 → η ∘ v ∈ M.W 0) ∧
    (w ∈ (pullB (Sp.pt t) ℚ 1 (singleMap P.j)).range → η ∘ v ∈ M.W 1) := by
  let f := pullB (Sp.pt t) ℚ 1 (inCone (singleMap j))
  let g := pullB (Sp.pt t) ℚ 1 (singleMap P.j)
  let c := Module.finBasis ℚ ((single P.U).HB (Sp.pt t) ℚ 1)
  let d := Module.finBasis ℚ ((single P.bar).HB (Sp.pt t) ℚ 1)
  let U := c.toMatrix (f ∘ b)
  let V := c.toMatrix (g ∘ d)
  have u : Expresses U (f ∘ b) c := Expresses.basis _ _
  have a : Expresses V (g ∘ d) c := Expresses.basis _ _
  have first : f (b.equivFun.symm v) = c.equivFun.symm (U *ᵥ v) := by
    rw [Basis.equivFun_symm_apply,Basis.equivFun_symm_apply,map_sum]
    simp_rw [map_smul]
    exact u.mulVec v
  have second (x) : g (d.equivFun.symm x) = c.equivFun.symm (V *ᵥ x) := by
    rw [Basis.equivFun_symm_apply,Basis.equivFun_symm_apply,map_sum]
    simp_rw [map_smul]
    exact a.mulVec x
  constructor
  · intro h
    have zero : U *ᵥ v = 0 := c.equivFun.symm.injective
      (first.symm.trans (h.trans (map_zero _).symm))
    rw [weight_coordinates P j t u a m]
    have q : U.map η *ᵥ (η ∘ v) = 0 := by
      rw [← funext ((η).map_mulVec U v),zero]
      funext i
      exact map_zero _
    exact ⟨fun w => by omega,fun _ => q,fun w => by omega⟩
  · rintro ⟨z,hz⟩
    obtain ⟨x,rfl⟩ := d.equivFun.symm.surjective z
    have q := c.equivFun.symm.injective ((second x).symm.trans (hz.trans first))
    rw [weight_coordinates P j t u a m]
    refine ⟨fun w => by omega,fun w => by omega,fun _ => ⟨η ∘ x,?_⟩⟩
    rw [← funext ((η).map_mulVec V x),← funext ((η).map_mulVec U v),q]

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.ordinary_weight
#print axioms JSP1045.Prym.Graph.descend
