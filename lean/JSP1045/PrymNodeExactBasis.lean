import JSP1045.PrymNodeExpansion

/-! Exact forms have no logarithmic residue, even at a deleted
point. Injectivity of the map to logarithmic differentials suffices
to work with the usual de Rham differential on the compact curve. -/
noncomputable section
set_option maxHeartbeats 255000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Scheme Filter Topology
open OAI.NumberTheory.Transcendence LogFam LogSch
variable {K : Type} [Field K] {P : SNC K} {x : P.bar.X}
    {ι : Type} {L : P.bar.X.Line}
    {v w s a d F : P.bar.X.Raw} {b : ι → P.bar.X.Raw}
    {A H : (omega P.bar).Raw} {B : ι → (omega P.bar).Raw}

theorem Expansion.exact_basis [DivisorFacts] (p : Expansion P v A H B s a d b x)
    (e : poleMap P x (A x) = w x • (P.family.diff.stalk x).dx (F x))
    (hv : (L⁻¹).RegAt x v) (hw : L.RegAt x w) (hf : P.bar.X.RegAt x F) :
    ∃ r : P.bar.X.Raw, P.bar.X.RegAt x r ∧ ∀ᶠ z in 𝓝 x,
      a z = v z * w z * r z ∧
        ((od P.bar).stalk z).dx (F z) = r z • ((od P.bar).stalk z).dx (s z) := by
  let m : (omega P.bar).Raw := fun z => ((od P.bar).stalk z).dx (F z)
  have h : (omega P.bar).RegAt x m := (od P.bar).map_dx.regAt (P.bar.X.regAt_𝒪.mpr hf)
  obtain ⟨r,hr,eq⟩ := with_parameter (X := P.bar) h p.param p.chart
  have ay : A x = w x • m x := by
    apply (pole_clear P x 0 (fun _ => Submodule.zero_mem _)).1
    have scalar (t : P.bar.X.Os x) (z : omega P.bar x) :
        poleMap P x (t • z) = t • poleMap P x z := by
      erw [map_smulₛₗ]
      exact congrArg (· • poleMap P x z) (DFunLike.congr_fun (Hom.id_mapOs x) t)
    rw [scalar,e]
    exact congrArg (w x • ·) (pole_dx P x (F x)).symm
  have hvw : P.bar.X.RegAt x (v*w) := by
    apply LineBundle.RegAt.scheme
    simpa using hv.mul hw
  have coeff : a x = (v*w*r) x := by
    apply coord_unique (X := P.bar) p.chart
    have ha := p.basis.self_of_nhds.1
    unfold InBasis at ha
    rw [← ha,ay,eq.self_of_nhds,Pi.mul_apply,Pi.mul_apply,mul_smul,mul_smul]
  exact ⟨r,hr,(p.leading.eventuallyEq (hvw.mul hr) coeff).and eq⟩

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.Expansion.exact_basis
