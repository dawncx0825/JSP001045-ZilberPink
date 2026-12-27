import JSP1045.PinkPolarForms

/-! A vertical complex line crossing the real central slice on the imaginary
axis. Every morphism carries it to a central line with imaginary direction. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink Pink.PointedDomain
open OAI.NumberTheory.Transcendence Groups Matrix QGrp Hodge Analytic
open Filter Set Topology
open scoped RealApproximation Matrix.Norms.Operator PointedDomain Plot ComplexConjugate
open scoped OAI.NumberTheory.Transcendence.PeriodRelations.ZetaDeterminant
attribute [local instance 100] LieRing.ofAssociativeRing

namespace PolarOrigin
variable {m n r : PointedDomain} (O : PolarOrigin m) {q : m.Hom n}

def needle (x : m.dom) : m.P.lie :=
  let C := depth O.θ (O.t x)
  (4⁻¹ : ℂ) • (C - m.P.lieCc C)

lemma needle_mem (x : m.dom) : O.needle x ∈ m.D.stain.skin := by
  have u := O.euler.depth_w (O.gap x)
  exact m.D.stain.skin.smul_mem _ (sub_mem u ((m.D.stain.gal_skin cc _).mpr u))

lemma continuous_needle : Continuous O.needle := by
  have c : Continuous (fun x => depth O.θ (O.t x)) :=
    (depth O.θ).continuous_of_finiteDimensional.comp (O.continuous_T.sub continuous_const)
  have cc : Continuous m.P.lieCc := by
    apply continuous_induced_rng.mpr
    change Continuous (fun u => (m.P.lieCc u).val)
    exact continuous_matrix fun i j =>
      Complex.continuous_conj.comp ((continuous_apply_apply i j).comp m.P.incL.continuous)
  exact (c.sub (cc.comp c)).const_smul (4⁻¹ : ℂ)

lemma needle_neg (x : m.dom) : m.P.lieCc (O.needle x) = -O.needle x := by
  dsimp only [needle]
  rw [map_smulₛₗ,map_sub,m.P.lieCc_invol,← smul_neg,neg_sub]
  rw [show (4 : ℂ) = 1 + 1 + 1 + 1 by norm_num]
  simp only [map_inv₀,map_add,map_one]

lemma needle_cell (x : m.dom) (i j) :
    (O.needle x).val i j = (4⁻¹ : ℂ) * (O.center x i j - conj (O.center x i j)) := rfl

lemma continuous_d_needle (f : m.Hom r) :
    Continuous (fun x => f.φ.d (O.needle x)) :=
  f.φ.d.toLinearMap.continuous_of_finiteDimensional.comp O.continuous_needle

lemma d_needle_neg (f : m.Hom r) (x : m.dom) :
    r.P.lieCc (f.φ.d (O.needle x)) = -f.φ.d (O.needle x) := by
  rw [← f.φ.d_cc,O.needle_neg,map_neg]

lemma d_needle_mem (f : m.Hom r) (x : m.dom) :
    f.φ.d (O.needle x) ∈ r.D.stain.skin := by
  have le : f.φ.push m.D.stain ≤ r.D.stain := by
    rw [(m.D.varnish m.pt.val).strict_U (r.D.varnish (f.onDom m.pt).val) f.φ (f.hue m.pt)]
    exact inf_le_right
  apply QSub.skin_mono le
  rw [f.φ.skin_push]
  exact ⟨_,O.needle_mem x,rfl⟩

def spike (x : m.dom) (X : m.P.lie) (z : ℂ) := m.act (m.P.ex ((z-1) • X)) x

lemma spike_one (x : m.dom) (X : m.P.lie) : spike x X 1 = x := by
  rw [spike,sub_self,zero_smul,m.P.ex_zero,act_one]

variable {X : m.P.lie}

lemma spike_move (hX : X ∈ m.D.stain.skin) (z : ℂ) : m.P.ex ((z-1) • X) ∈ m.moves :=
  m.steam.ex (m.D.stain.steamL_skin (m.D.stain.skin.smul_mem _ hX))

lemma spike_hol (x : m.dom) (hX : X ∈ m.D.stain.skin) (z : ℂ) :
    HolAt (spike x X) z := by
  have h (w : ℂ) : HolAt (fun u : ℂ => m.P.ex ((u-1) • X)) w := by
    apply (m.P.hol_ex _).comp
    apply regAt_subtype.mpr
    apply OAI.NumberTheory.Transcendence.PeriodRelations.ZetaDeterminant.regAt_matrix.mpr
    intro i j
    change HolAt (fun u : ℂ => (u-1) * X.val i j) w
    exact (regAt_id.sub regAt_const).mul regAt_const
  refine PointedDomain.hol_in ?_ (h z) x (.of_forall fun w => align_act x (spike_move hX w))
  have := m.continuous_act
  have c : Continuous (fun u => (⟨_,spike_move hX u⟩ : m.moves)) :=
    (continuous_iff_continuousAt.mpr fun u => (h u).continuousAt).subtype_mk _
  exact .of_forall fun u => (c.smul (continuous_const (y := x))).continuousAt

lemma spike_pure (hq : q.φ.RQ) (x : m.dom) (hX : X ∈ m.D.stain.skin) (z : ℂ) :
    q.onDom (spike x X z) = q.onDom x :=
  vertical_pure hq x (QSub.skin_mono m.D.drop.le (m.D.stain.skin.smul_mem _ hX)) (spike_move hX z)

lemma spike_middle (p : Middle m) (x : m.dom) (hX : X ∈ m.D.stain.skin) (z : ℂ) :
    O.middle p (spike x X z) = O.middle p x := by
  have h := m.D.stain.skin.smul_mem (z-1) hX
  rw [spike,O.vertical_middle_shift p _ (QSub.skin_mono m.D.drop.le h)
    (spike_move hX z),p.π_zero h,add_zero]

lemma spike_center (x : m.dom) (hX : X ∈ m.D.stain.skin) (z : ℂ) :
    O.center (spike x X z) = O.center x + ((2:ℂ)*(z-1)) • X.val := by
  rw [spike,O.vertical_center_shift _ (m.D.stain.skin.smul_mem _ hX) (spike_move hX z),
    mul_smul,two_smul]; rfl

lemma spike_map (f : m.Hom r) (x : m.dom) (hX : X ∈ m.D.stain.skin) (z : ℂ) :
    f.onDom (spike x X z) = spike (f.onDom x) (f.φ.d X) z := by
  rw [spike,f.act (spike_move hX z),f.φ.map_ex,map_smul]; rfl

abbrev sink (x : m.dom) := spike x (O.needle x)

theorem sink_real (x : m.dom) (t : ℝ) (i j : m.P.n) :
    (O.center (O.sink x (t * Complex.I)) i j).im = 0 := by
  rw [sink,O.spike_center _ (O.needle_mem x),Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul,O.needle_cell]
  norm_num [Complex.mul_re,Complex.mul_im]
  ring

theorem sink_map (f : m.Hom r) (x : m.dom) (z : ℂ) :
    f.onDom (O.sink x z) = spike (f.onDom x) (f.φ.d (O.needle x)) z :=
  spike_map f x (O.needle_mem x) z

end PolarOrigin
#print axioms PolarOrigin.continuous_d_needle
#print axioms PolarOrigin.d_needle_mem
#print axioms PolarOrigin.d_needle_neg
#print axioms PolarOrigin.spike_hol
#print axioms PolarOrigin.spike_pure
#print axioms PolarOrigin.spike_middle
#print axioms PolarOrigin.spike_center
#print axioms PolarOrigin.sink_real
#print axioms PolarOrigin.sink_map
end JSP1045.PinkBridge
