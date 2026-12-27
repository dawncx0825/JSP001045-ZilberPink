import JSP1045.PrymGenericRead
import JSP1045.PrymDivNodalMonodromy
import JSP1045.PrymModelOpen

/-! The Betti comparison and the de Rham lattice are obtained using the
same generic point. In particular the residual determinant is nonzero there. -/
noncomputable section
set_option maxHeartbeats 360000
namespace JSP1045.Prym
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients
open Lattice.Chart

namespace Lattice.Chart
theorem Probe.model_at {S : Hall} {n : Type} [DecidableEq n] [Fintype n]
    {b : CurveInduction S} {σ : b.Y.A →+* ℂ} {p : ℂ → b.Y.Pt} {V : Coeff (H b) n}
    (d : Probe b σ p) (ht : ∀ x, σ x = 0 → b.t ∣ x)
    (good : V.Good) (uni : Unipotent (b := b) V p) : ∃ M : Model b V, M.σ = σ := by
  obtain ⟨a,T,r,m⟩ := d.meridian V
  have v := d.line r m.cont
  obtain ⟨G,hg,o⟩ := orbit v good (d.simple_star r) m (uni a T r m)
  obtain ⟨k,U,c⟩ := clear V
  obtain ⟨L⟩ := logarithmic (d.along_axis r) ht V.grade hg o
    (euler v) (equation v good c)
  exact ⟨⟨σ,d.axis.zero,ht,k,U,c,L⟩,rfl⟩
end Lattice.Chart

namespace MarkedSmoothing
open AlgebraicGeometry CategoryTheory SFT Function WholeCover Near
variable {K : Hall} {X : SNC K.A} {I : Type} [Finite I] {z : I → (base (Sp K.A) ⟶ X.U)}
    {N : ℕ} (Z : MarkedSmoothing X z N) {n : Type} [DecidableEq n] [Fintype n]

structure Chosen (E : Z.Split) (V : Coeff Z.C.star.U.H n) where
  F : WholeCover Z.W Z.u Z.C
  b : (Sp (MvPolynomial Z.C.ι Z.J.E)).pt ℂ
  y : Z.C.forget.An b
  a : SectionAt (W := Z.W) y
  hy : Based y
  ker : ∀ x, y.val.toRingHom x = 0 ↔ Z.C.t ∣ x
  probe : Probe Z.C.toCurveInduction y.val.toRingHom (a.path hy)
  read : Reads (F.proj a) (F.exchange a) (F.singular a) (Z.invol F a) (F.exchange_proj a)
    (Z.rel E y)
  target : Realizes (F.proj a) (F.exchange a) (F.singular a) (F.exchange_proj a) (Z.original y)
  model : Model Z.C.toCurveInduction V
  same : model.σ = y.val.toRingHom
  chart : LogChange Z.C V model

theorem choose_probe (inj : Injective K.a.toRingHom) (iz : Injective z)
    (dim : ∀ x, X.U.π.rdim x = 1) (ft : Z.C.Fitted) (E : Z.Split)
    (V : Coeff Z.C.star.U.H n) (g : V.Good)
    (m : MinusAction Z.C.star.U.H Z.cov.curve Z.cov.flip V.toArithmeticSystem) :
    Nonempty (Z.Chosen E V) := by
  let : Betti.StiffGeometry := @Betti.StiffGeometry.assemblyStep
    Betti.AnalyticMoves.assemblyStep Betti.StiffTopology.assemblyStep
  obtain ⟨F,b,y,a,hy,ker,p,r,t⟩ := Z.generic_read inj iz dim ft.1 E
  have u := F.unipotent a (Z.bar_dim dim) (V := V) m hy
  obtain ⟨M,e⟩ := p.model_at (fun x => (ker x).mp) g u
  exact ⟨⟨F,b,y,a,hy,ker,p,r,t,M,e,Classical.choice (clear_model ft.2 M)⟩⟩

end MarkedSmoothing
end JSP1045.Prym
#print axioms JSP1045.Prym.MarkedSmoothing.choose_probe
