import JSP1045.PrymReturnPath
import OAI.NumberTheory.Transcendence.Curves.Patching
import OAI.NumberTheory.Transcendence.Arith.Relative
import OAI.NumberTheory.Transcendence.Deep.Lisse.EtFieldPath

/-! A complex field embedding acting trivially on one arithmetic
geometric fiber fixes all algebraic numbers. Hence its arithmetic
loop at any point of a smooth connected hall lies in the closure
of analytic loops. -/
noncomputable section
set_option maxHeartbeats 150000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Function Set
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems Curves.Paths Site.FPath
attribute [local instance] etaleAnFacts qbAlg

variable {H J : Hall} {σ : ℂ →+* ℂ} {x : H.Pt} {y : J.Pt}
    {hx : ∀ a, σ (x a) = x a}

lemma trivial_fixes (e : H.via σ hx = 1) :
    σ.comp (algebraMap qbar ℂ) = algebraMap qbar ℂ := by
  let u := Sp.map (algebraMap ℚ H.A)
  let z := (H.port x).push u
  let a := (H.carrier σ hx).push u
  have t : a.path = .refl _ := by
    rw [show a.path = _ from (EtEmbedding.sendPath_path (H.carrier σ hx) u).symm]
    change (EtSite.map u).sendPath (H.via σ hx) = _
    rw [e]
    exact Geom.sendPath_refl ..
  let b := OverPoint.ofRing (algebraMap ℚ qbar)
  let p : EtEmbedding b z := EtEmbedding.rat (algebraMap qbar ℂ)
  have eq : a.comp p = p := by
    apply EtEmbedding.path_injective
    rw [EtEmbedding.comp_path,t,trans_refl]
  exact congrArg EtEmbedding.hom eq

private lemma at_algebraic (J : Hall) (h : σ.comp (algebraMap qbar ℂ) = algebraMap qbar ℂ) :
    ∃ (z : J.Pt) (hz : ∀ a, σ (z a) = z a), J.via σ hz = 1 := by
  obtain ⟨m,_⟩ := Ideal.exists_maximal J.A
  obtain ⟨v,_⟩ := Sol.exists_over_maximal (algebraMap J.E qbar) m
  let z : J.Pt := v.map (algebraMap qbar ℂ)
  have hz : ∀ a, σ (z a) = z a := fun a => DFunLike.congr_fun h (v a)
  let b := OverPoint.ofRing v.toRingHom
  let p : EtEmbedding b (J.port z) := EtEmbedding.ofRing (algebraMap qbar ℂ) (by
    unfold b
    rw [OverPoint.rv_ofRing]
    exact (geometricPoint_residueMap (x := z)).symm)
  have e : (J.carrier σ hz).comp p = p := by
    ext a
    exact DFunLike.congr_fun h a
  refine ⟨z,hz,?_⟩
  have w := EtEmbedding.comp_path p (J.carrier σ hz)
  rw [e] at w
  exact trans_left_injective p.path (w.symm.trans (trans_refl _).symm)

theorem trivial_closure (e : H.via σ hx = 1) (hy : ∀ a, σ (y a) = y a) :
    J.via σ hy ∈ closure (range (J.sail (x := y) (y := y))) := by
  obtain ⟨z,hz,eq⟩ := at_algebraic J (trivial_fixes e)
  let p := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath y z)
  have t := returnPath_mem_closure p (J.carrier σ hy) (J.carrier σ hz) rfl
  change (((J.sail p).trans (J.via σ hz).symm).trans (J.sail p).symm).trans
    (J.via σ hy) ∈ _ at t
  change J.via σ hz = .refl _ at eq
  have e₀ : (Site.FPath.refl _ : J.Route z z).symm = .refl _ := rfl
  rw [eq,e₀,trans_refl,trans_symm,refl_trans] at t
  exact t

end JSP1045.Prym
#print axioms JSP1045.Prym.trivial_closure
