import JSP1045.PrymFaceForget
import JSP1045.PrymDivSectionProbe

/-! One and the same generic analytic probe yields the Betti subquotient
and the algebraic input to the logarithmic lattice construction. -/
noncomputable section
set_option maxHeartbeats 340000
namespace JSP1045.Prym
open Set Filter Topology Function

namespace Near
variable {X : Type} [TopologicalSpace X] [T2Space X] {p : C(X,ℂ)} {d : C(X,X)}
    {N : Set X} {iv : Involutive d} {e : ∀ x, p (d x) = p x}
    {M U : Type} [AddCommGroup M] [Module ℚ M] [AddCommGroup U] [Module ℚ U]

def Realizes (p : C(X,ℂ)) (d : C(X,X)) (N : Set X) (e : ∀ x, p (d x) = p x)
    (U : Type) [AddCommGroup U] [Module ℚ U] : Prop :=
  ∃ (D : Set X) (C : Corners p d D N), ∃ V ∈ 𝓝 (0 : ℂ),
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ L : C.Comparison V ε,
      Injective (L.includeBoundary e) ∧
      ∃ q : Boundary (L.variation e) →ₗ[ℚ] U, Surjective q

theorem Reads.forget (h : Reads p d N iv e M) (hf : ∃ f : M →ₗ[ℚ] U, Surjective f) :
    Realizes p d N e U := by
  obtain ⟨D,C,j,_,_,V,v,w⟩ := h
  obtain ⟨f,s⟩ := hf
  refine ⟨D,C,V,v,?_⟩
  filter_upwards [w] with ε h
  obtain ⟨L,i,q,t,_⟩ := h
  exact ⟨L,i,f.comp q,s.comp t⟩
end Near

namespace MarkedSmoothing
open AlgebraicGeometry CategoryTheory SFT
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open WholeCover Lattice.Chart Near

variable {K : Hall} {X : SNC K.A} {I : Type} [Finite I] {z : I → (base (Sp K.A) ⟶ X.U)}
    {N : ℕ} (Z : MarkedSmoothing X z N)

theorem generic_read (inj : Injective K.a.toRingHom) (iz : Injective z)
    (dim : ∀ x, X.U.π.rdim x = 1) (prime : Z.C.PrimeTime) (E : Z.Split) :
    ∃ (F : WholeCover Z.W Z.u Z.C) (b : (Sp (MvPolynomial Z.C.ι Z.J.E)).pt ℂ)
      (y : Z.C.forget.An b) (a : SectionAt (W := Z.W) y) (hy : Based y),
      (∀ x, y.val.toRingHom x = 0 ↔ Z.C.t ∣ x) ∧
      Probe Z.C.toCurveInduction y.val.toRingHom (a.path hy) ∧
      Reads (F.proj a) (F.exchange a) (F.singular a) (Z.invol F a) (F.exchange_proj a)
        (Z.rel E y) ∧
      Realizes (F.proj a) (F.exchange a) (F.singular a) (F.exchange_proj a) (Z.original y) := by
  let F := Classical.choice (whole_cover Z.W Z.u Z.C Z.m.transverse)
  refine ⟨F,?_⟩
  obtain ⟨b,y,a,hy,ker,pr⟩ := generic_probe (W := Z.W) Z.C prime
  have h := Z.actual_read F a dim E
  exact ⟨b,y,a,hy,ker,pr,h,h.forget (Z.face_forget inj iz dim E ker)⟩

end MarkedSmoothing
end JSP1045.Prym
#print axioms JSP1045.Prym.MarkedSmoothing.generic_read
