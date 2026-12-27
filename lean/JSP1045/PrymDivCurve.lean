import OAI.NumberTheory.Transcendence.Geo.Deligne.Faithful
import OAI.NumberTheory.Transcendence.Geo.Smooth.Closed
import OAI.NumberTheory.Transcendence.Geo.Scheme.FlatRank
import OAI.NumberTheory.Transcendence.Geo.Point.Section
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! In a smooth compactified curve, all components of the normal
crossing divisor are finite étale. -/
noncomputable section
set_option maxHeartbeats 30000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Set
open OAI.NumberTheory.Transcendence

variable {k : Type} [Field k] {X : SchFT k} {ι : Type}
    {D : ι → X.X.IdealSheafData}

lemma compact_rdim (P : SNC k) (h : ∀ x, P.U.π.rdim x = 1) (x : P.bar.X) :
    P.bar.π.rdim x = 1 := by
  have : IsDominant P.j.hom := inferInstance
  obtain ⟨y,hy⟩ := P.j.hom.denseRange.exists_mem_open
    (P.bar.π.isLocallyConstant_rdim {P.bar.π.rdim x}) ⟨x,rfl⟩
  have he := h y
  rw [← P.j.over,Scheme.Hom.rdim_comp,Scheme.Hom.rdim_of_etale,zero_add] at he
  exact (show P.bar.π.rdim (P.j.hom y) = P.bar.π.rdim x from hy).symm.trans he

lemma label_etale (h : X.π.SNC D) (hd : ∀ x, X.π.rdim x = 1) (i : ι) :
    Etale ((D i).subschemeι ≫ X.π) := by
  have sm := (h.stratum_one i (D i).ker_subschemeι).smooth
  apply Scheme.Hom.etale_iff_forall_etaleAt.mpr
  intro x
  apply (Scheme.Hom.smoothAt _ x).etaleAt
  have he := (h.sncAt ((D i).subschemeι x)).rdim_stratum_range (i := (D i).subschemeι)
    (e := fun _ : Unit => i) (Function.injective_of_subsingleton _) (by simp)
  simpa [hd] using he.symm

lemma label_finite [IsProper X.π] (h : X.π.SNC D) (hd : ∀ x, X.π.rdim x = 1) (i : ι) :
    IsFinite ((D i).subschemeι ≫ X.π) := by
  have := label_etale (X := X) h hd i
  let f := (D i).subschemeι ≫ X.π
  have : LocallyQuasiFinite f := by
    constructor
    intro U hU V hV hVU
    let := (f.appLE U V hVU).hom.toAlgebra
    have := (Etale.etale_appLE (f := f) hU hV hVU).toAlgebra
    exact inferInstanceAs (Algebra.QuasiFinite Γ(Sp k, U) Γ((D i).subscheme, V))
  exact IsFinite.of_isProper_of_locallyQuasiFinite f

lemma support_finite [IsProper X.π] (h : X.π.SNC D) (hd : ∀ x, X.π.rdim x = 1) (i : ι) :
    (↑(D i).support : Set X.X).Finite := by
  have := label_finite (X := X) h hd i
  have := Scheme.Hom.finite_of_isFinite_field ((D i).subschemeι ≫ X.π)
  rw [← (D i).range_subschemeι]
  exact finite_range _

lemma boundary_finite (P : SNC k) (h : ∀ x, P.U.π.rdim x = 1) :
    (range P.j.hom)ᶜ.Finite := by
  apply (Set.finite_iUnion (support_finite (X := P.bar) P.snc (compact_rdim P h))).subset
  intro x hx
  exact Set.mem_iUnion.mpr (not_forall_not.mp (mt (P.range x).mpr hx))

end JSP1045.Prym
#print axioms JSP1045.Prym.boundary_finite
