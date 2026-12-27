import JSP1045.PinkPolarLattice
import JSP1045.PinkPolarVertical

/-! Reduction by real periods of the middle and central layers. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink Pink.PointedDomain
open OAI.NumberTheory.Transcendence Groups Matrix QGrp Hodge
open Filter Set Topology
open scoped RealApproximation Matrix.Norms.Operator Pointwise
attribute [local instance 100] LieRing.ofAssociativeRing

private lemma real_box (I : Type) [Fintype I] (c : ℝ) (hc : c ≠ 0) :
    ∃ W : Set (I → ℂ), IsCompact W ∧ ∀ v : I → ℂ, IsRationalPoint ℝ v →
      ∃ z : I → ℤ, v + (c:ℂ) • (Int.cast ∘ z) ∈ W := by
  let u : (I → ℝ) → I → ℂ := fun x i => (c:ℂ) * x i
  have h : Continuous u := continuous_pi fun i =>
    continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply i))
  refine ⟨_,(isCompact_Icc (a := (0 : I → ℝ)) (b := 1)).image h,fun v hv => ?_⟩
  simp only [isRationalPoint_pi_iff,isRationalPoint_iff,Set.mem_range] at hv
  choose a ha using hv
  refine ⟨fun i => -⌊a i / c⌋,fun i => Int.fract (a i / c),
    ⟨fun i => Int.fract_nonneg _,fun i => (Int.fract_lt_one _).le⟩,?_⟩
  funext i
  change (c:ℂ) * ↑(Int.fract (a i / c)) = v i + (c:ℂ) * ↑(-⌊a i/c⌋)
  have e : v i = (a i : ℂ) := (ha i).symm
  rw [e,Int.fract]
  push_cast
  have hcn : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  field_simp [hcn]
  ring

private lemma imag_box (G : QGrp) (R : ℝ) :
    ∃ B : Set G.Mat, IsCompact B ∧ ∀ Y : G.lie, (∀ i j, |(Y.val i j).im| ≤ R) →
      Y.val - (G.re Y).val ∈ B := by
  let f : (G.n → G.n → ℝ) → G.Mat := fun x => Matrix.of fun i j => x i j * Complex.I
  have h : Continuous f := continuous_matrix fun i j =>
    (Complex.continuous_ofReal.comp (continuous_apply_apply i j)).mul continuous_const
  refine ⟨_,(isCompact_Icc (a := fun _ _ => -R) (b := fun _ _ => R)).image h,fun Y b =>
    ⟨fun i j => (Y.val i j).im,⟨fun i j => (abs_le.mp (b i j)).1,
      fun i j => (abs_le.mp (b i j)).2⟩,?_⟩⟩
  ext i j : 1
  rw [re,RealApproximation.re_eq]
  change ((Y.val i j).im : ℂ) * Complex.I =
    Y.val i j - 2⁻¹ * (Y.val i j + starRingEnd ℂ (Y.val i j))
  rw [Complex.add_conj,Complex.ofReal_mul,Complex.ofReal_ofNat]
  have e := Complex.re_add_im (Y.val i j)
  linear_combination e

namespace PolarOrigin
variable {m n : PointedDomain} (O : PolarOrigin m) (p : Middle m) {q : m.Hom n}

theorem middle_box (hq : q.φ.RQ) (K : m.Level) :
    ∃ W : Set p.V, IsCompact W ∧ ∀ x : m.dom, ∃ g ∈ m.Gamma K,
      q.onDom (m.act g x) = q.onDom x ∧ O.middle p (m.act g x) ∈ W := by
  obtain ⟨c,hc,h⟩ := radical_lattice (m := m) K p.lift p.lift_gal p.mem
  obtain ⟨W,k,t⟩ := real_box p.n c hc
  refine ⟨W,k,fun x => ?_⟩
  obtain ⟨z,hz⟩ := t _ (O.middle_real p x)
  have hn := m.Gamma_moves K (h z)
  refine ⟨_,h z,vertical_pure hq x (p.mem _) hn,?_⟩
  rw [O.vertical_middle_shift p x (p.mem _) hn,p.π_lift]
  exact hz

theorem central_box (hq : q.φ.RQ) (K : m.Level) (R : ℝ) :
    ∃ C : Set m.P.Mat, IsCompact C ∧
      ∀ x : m.dom, (∀ i j, |(O.center x i j).im| ≤ R) →
      ∃ g ∈ m.Gamma K, q.onDom (m.act g x) = q.onDom x ∧
        O.middle p (m.act g x) = O.middle p x ∧ O.center (m.act g x) ∈ C := by
  obtain ⟨l⟩ := exists_panel m.D.stain.skin fun σ X => (m.D.stain.gal_skin σ X).mpr
  have w := QSub.skin_mono m.D.drop.le
  obtain ⟨c,hc,h⟩ := radical_lattice (m := m) K l.lift l.lift_gal (fun v => w (l.mem v))
  obtain ⟨W,k,t⟩ := real_box l.n (2*c) (mul_ne_zero two_ne_zero hc)
  obtain ⟨B,b,a⟩ := imag_box m.P R
  let L := m.P.inLie.comp l.lift
  refine ⟨_,b.add (k.image L.continuous_of_finiteDimensional),fun x hx => ?_⟩
  let Y := depth O.θ (O.t x)
  have hy : Y ∈ m.D.stain.skin := O.euler.depth_w (O.gap x)
  have e := m.P.re_clear Y
  change m.P.lieGal cc (m.P.re Y) = m.P.re Y at e
  have ur : IsRationalPoint ℝ (l.π (m.P.re Y)) := by
    apply MixedTate.Jets.real_point.mpr
    rw [← l.π_gal,e]
  obtain ⟨z,hz⟩ := t _ ur
  let X := l.lift ((c:ℂ) • (Int.cast ∘ z))
  have hu : X ∈ m.D.stain.skin := l.mem _
  have hn := m.Gamma_moves K (h z)
  refine ⟨_,h z,vertical_pure hq x (w hu) hn,?_,?_⟩
  · rw [O.vertical_middle_shift p x (w hu) hn,p.π_zero hu,add_zero]
  rw [O.vertical_center_shift x hu hn]
  refine ⟨_,a Y hx,_,⟨_,hz,rfl⟩,?_⟩
  have eq : l.lift (l.π (m.P.re Y) + ((↑(2*c):ℂ) • (Int.cast ∘ z))) =
      m.P.re Y + (X + X) := by
    rw [map_add,l.lift_π (m.D.stain.re_skin hy),Complex.ofReal_mul,Complex.ofReal_ofNat,
      mul_smul,two_smul,map_add]
  change Y.val - (m.P.re Y).val + (l.lift _).val = Y.val + (X.val + X.val)
  rw [eq]
  change _ + ((m.P.re Y).val + (X.val + X.val)) = _
  abel

end PolarOrigin
#print axioms PolarOrigin.middle_box
#print axioms PolarOrigin.central_box
end JSP1045.PinkBridge
