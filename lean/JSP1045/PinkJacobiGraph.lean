import JSP1045.PinkJacobiLocal
import JSP1045.PinkJacobiBound
import JSP1045.PinkJacobiLift

noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink AG Pink Pink.PointedDomain
open OAI.NumberTheory.Transcendence Groups Matrix QGrp Hodge Analytic
open Exponential.Siegel ThetaSpace Filter Set Topology
open scoped Plot Matrix.Norms.Elementwise MixedTate.Jets

namespace PolarOrigin
variable {m n : PointedDomain} (O : PolarOrigin m) {p : Middle m} {A : PolarFamily p}
    (D : ∀ i, DarbouxChart (A.form i)) [BasisBounds.{0}] (G : Grid (D none).g)
    (B : Branch n) (q : m.Hom n)

def graph (x : m.dom) := (B.f (q.onDom x), O.fibre D G x)

theorem graph_imm (hq : q.φ.RQ) (x : m.dom) : HolImmersionAt (O.graph D G B q) x := by
  let f := O.graph D G B q
  have hf : HolAt f x := ((B.imm _).holAt.comp (q.hol x)).prodMk (O.hol_fibre D G x)
  have r := Reads.identity f x
  have u : Reads f x q.onDom := Reads.recover (b' := B.f) (r.comp regAt_fst)
    (B.imm _) q.cont.continuousAt
  have j : Reads f x (O.jacobi D G) := (r.comp regAt_snd).comp regAt_subtype_val
  have t (i) := (D i).reads_tau hq u
  exact O.immersion_of_reads D hq hf u ((O.read_point D G none (t none) j).comp regAt_snd)
    (fun a b => O.read_center D G (a,b) hf.continuousAt t j)

theorem graph_level :
    ∃ K : m.Level, ∀ g ∈ m.Gamma K, ∀ x, O.graph D G B q (m.act g x) = O.graph D G B q x := by
  have w : q.φ.af ⁻¹' (B.level.val : Set n.P.af) ∈ 𝓝 1 :=
    q.φ.continuous_af.continuousAt.preimage_mem_nhds (B.level.property.2.mem_nhds
      (by rw [QGrp.Hom.af_one]; exact B.level.val.one_mem))
  obtain ⟨K,-,s,k⟩ := O.fibre_level D G w
  refine ⟨K,fun g hg x => Prod.ext ?_ (k g hg x)⟩
  obtain ⟨a,b,c⟩ := (mem_Gamma g).mp hg
  have z : q.φ.af (m.P.diag ⟨g,b⟩) ∈ B.level.val := s c
  rw [q.φ.af_diag] at z
  have h := (mem_Gamma (K := B.level) _).mpr ⟨q.moves a,(q.φ.pts ℚ ⟨_,b⟩).property,z⟩
  change B.f (q.onDom (m.act g x)) = _
  rw [q.act a,B.inv _ h]
  rfl

end PolarOrigin
end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.PolarOrigin.graph_imm
#print axioms JSP1045.PinkBridge.PolarOrigin.graph_level
