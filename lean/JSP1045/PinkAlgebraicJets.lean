import JSP1045.PinkFiniteFibres
import JSP1045.PinkAnalyticJets
import OAI.AlgebraicGeometry.ZilberPink.AG.Normal
import OAI.AlgebraicGeometry.ZilberPink.AG.Birational
import OAI.NumberTheory.Transcendence.Geo.An.StalkFlat
import OAI.NumberTheory.Transcendence.Geo.An.InvariantCover
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.FieldTheory.NormalizedTrace
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

/-! Reflection of local ideals along a finite surjection to a normal target.
For an affine neighbourhood we lift its evaluation at the generic point
of the local ring into the algebraic closure of the local fraction field.
Normalized trace then takes integral elements back to the local ring. -/
noncomputable section
namespace JSP1045.PinkBridge
open Set Topology Filter CategoryTheory _root_.AlgebraicGeometry
open OAI.AlgebraicGeometry.ZilberPink AG
open OAI.NumberTheory.Transcendence

private lemma trace_in_ring {R K L : Type} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Field K] [CharZero K] [Field L]
    [Algebra R K] [IsFractionRing R K] [Algebra K L] [Algebra.IsIntegral K L]
    [Algebra R L] [IsScalarTower R K L] (q : ℚ →+* R) {x : L}
    (h : _root_.IsIntegral R x) :
    ∃ r : R, algebraMap R K r = Algebra.normalizedTrace K L x := by
  rw [Algebra.normalizedTrace_minpoly, minpoly.isIntegrallyClosed_eq_field_fractions' K h,
      Polynomial.nextCoeff_map (IsFractionRing.injective R K), smul_eq_mul]
  generalize ((minpoly R x).map (algebraMap R K)).natDegree = n
  refine ⟨q (n : ℚ)⁻¹ * -(minpoly R x).nextCoeff,?_⟩
  rw [map_mul, map_neg, ← RingHom.comp_apply, map_inv₀, map_natCast]

private lemma contract_at {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
    [IsDomain R] [IsIntegrallyClosed R] (q : ℚ →+* R)
    (f : A →+* B) (hf : f.IsIntegral) (inj : Function.Injective f)
    (j : A →+* R) (I : Ideal A) (a : A) (ha : f a ∈ I.map f) :
    j a ∈ I.map j := by
  let K := FractionRing R
  let L := AlgebraicClosure K
  let i := algebraMap R K
  have : CharZero K := charZero_of_injective_ringHom (i.comp q).injective
  obtain ⟨v,hv⟩ := lift_algClosed_of_integral hf ((algebraMap R L).comp j)
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp inj]; exact bot_le)
  let T := Algebra.normalizedTrace K L
  have ev (x) : v (f x) = algebraMap K L (i (j x)) := DFunLike.congr_fun hv x
  have split (b : B) : ∃ r : R, i r = T (v b) := by
    apply trace_in_ring q
    change (algebraMap R L).IsIntegralElem (v b)
    apply RingHom.IsIntegralElem.of_comp (f := j)
    rw [← hv]
    exact (hf b).map _
  have aux (b : B) (hb : b ∈ I.map f) : ∀ z : B, ∃ r ∈ I.map j, i r = T (v (b * z)) := by
    change b ∈ Submodule.span B (f '' (I : Set A)) at hb
    induction hb using Submodule.span_induction with
    | mem b h =>
      obtain ⟨x,hx,rfl⟩ := h
      intro z
      obtain ⟨r,hr⟩ := split z
      refine ⟨j x * r, Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hx),?_⟩
      rw [map_mul, map_mul, ev, hr]
      rw [← Algebra.smul_def (i (j x)) (v z), map_smul, smul_eq_mul]
    | zero =>
      intro z
      exact ⟨0,zero_mem _,by simp⟩
    | add b c _ _ hb hc =>
      intro z
      obtain ⟨r,hr,er⟩ := hb z
      obtain ⟨s,hs,es⟩ := hc z
      exact ⟨r+s,add_mem hr hs,by rw [add_mul,map_add,map_add,map_add,er,es]⟩
    | smul d b _ hb =>
      intro z
      rw [smul_eq_mul, mul_comm d b, mul_assoc]
      exact hb (d*z)
  obtain ⟨r,hr,er⟩ := aux _ ha 1
  rw [mul_one,ev] at er
  have h : r = j a := IsFractionRing.injective R K
    (er.trans (Algebra.normalizedTrace_algebraMap_apply_eq_self K L _))
  exact h ▸ hr


open Scheme.IdealSheafData in
private lemma contract_fibre {X Y : Scheme.{0}} [_root_.AlgebraicGeometry.IsReduced Y] [QuasiSeparatedSpace Y]
    (f : X ⟶ Y) [IsFinite f] [IsDominant f] (y : Y)
    [IsDomain (Y.Os y)] [IsIntegrallyClosed (Y.Os y)] (q : ℚ →+* Y.Os y)
    (I : Ideal (Y.Os y)) (b : Y.Os y)
    (h : ∀ x (e : f x = y), f.mapOs' x y e b ∈ I.map (f.mapOs' x y e)) :
    b ∈ I := by
  have : IsSchemeTheoreticallyDominant f := .of_isDominant _
  obtain ⟨J,rfl⟩ := exists_stalk_qs y I
  obtain ⟨s,hs,rfl⟩ := Y.exists_regAt b
  have ne : {x | f.rawMap s x ∈ (J.comap f).stalk x} ∈ 𝓝ˢ (f ⁻¹' {y}) := by
    apply mem_nhdsSet_iff_forall.mpr
    intro x e
    change f x = y at e
    have reg := hs
    rw [← e] at reg
    apply (J.comap f).eventually_mem_stalk (reg.map f x)
    rw [f.rawMap_apply' s x y e,J.stalk_comap' f x y e]
    exact h x e
  obtain ⟨V,hV,h⟩ := f.isClosedMap.comap_nhds_le ne
  obtain ⟨U,hy,hU⟩ := exists_affine_nhds ((show ∀ᶠ z in 𝓝 y, z ∈ V from hV).and hs.eventually)
  have reg : Y.RegOn U s := fun z hz => (hU z hz).2
  obtain ⟨t,ht⟩ := reg.exists_section
  let W : X.affineOpens := ⟨f ⁻¹ᵁ U, U.property.preimage f⟩
  have mem : f.app U t ∈ (J.comap f).ideal W := by
    rw [← sections_stalk,mem_sections]
    intro x hx
    change X.germOs (f ⁻¹ᵁ U) x hx (f.app U t) ∈ (J.comap f).stalk x
    rw [← f.mapOs_germOs U x hx,ht _ hx]
    exact @h x (hU _ hx).1
  rw [J.ideal_comap f U W le_rfl] at mem
  have mem' : (f.app U).hom t ∈ (J.ideal U).map (f.app U).hom := by
    simpa [Scheme.Hom.appLE,W] using mem
  rw [← ht y hy, ← J.map_germOs_ideal U y hy]
  exact contract_at q (f.app U).hom (f.finite_app _ U.property).to_isIntegral
    (f.app_injective U) _ _ t mem'


variable {X Y : Type} [Var X] [Var Y] {q : X → Y}

/-- Ideal membership in the stalk downstairs can be tested at the full fibre. -/
theorem algebraic_fibre (hq : Morph q) (hf : IsFinite hq.arrow.hom)
    (sur : Function.Surjective q) (hn : NormalVar Y) (y : Y)
    (I : Ideal ((model Y).X.Os (supp y))) (b : (model Y).X.Os (supp y))
    (h : ∀ x : X, ∀ e : q x = y, hq.arrow.hom.mapOs' (supp x) (supp y)
      ((hq.hom_supp x).trans (congrArg supp e)) b ∈
      I.map (hq.arrow.hom.mapOs' (supp x) (supp y)
        ((hq.hom_supp x).trans (congrArg supp e)))) : b ∈ I := by
  have : IsDominant hq.arrow.hom := hq.isDominant_iff.mpr (by rw [sur.range_eq,zc_univ.zcl_eq])
  obtain ⟨_,_⟩ := hn (supp y)
  let u := ((model Y).π.pt ((model Y).X.ptOs (supp y))).toRingHom
  refine contract_fibre hq.arrow.hom (supp y) (u.comp (algebraMap ℚ ℂ)) I b ?_
  intro x e
  obtain ⟨z,rfl⟩ := fibre_supp hq hf y x e
  exact h z (supp_injective ((hq.hom_supp z).symm.trans e))

/-- Injectivity of the analytic stalk map, including ramified fibres. -/
theorem anHolOs_injective_of_finite (hq : ProperMorph q) (sur : Function.Surjective q)
    (fin : ∀ y, (q ⁻¹' {y}).Finite) (hn : NormalVar Y)
    (y : Y) (sm : ∀ x, q x = y → SmoothPt x) :
    Function.Injective ((model Y).π.anHolOs (points Y y)) :=
  anHolOs_injective hq.morph y sm fun _ => algebraic_fibre hq.morph
    (finite_arrow hq fin) sur hn y _

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.algebraic_fibre
#print axioms JSP1045.PinkBridge.anHolOs_injective_of_finite
