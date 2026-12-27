import JSP1045.PrymNearStar
import JSP1045.PrymDivSectionProbe

/-! Real rays inside a moving time section, expressed as points in
the original Hall. The same time parameter is used all along the path. -/
noncomputable section
namespace JSP1045.Prym.Near
open AlgebraicGeometry CategoryTheory Scheme Function Set Filter Topology Metric
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems Betti
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open WholeCover
open scoped unitInterval

variable {J : Hall} {α : Type} [Finite α] {C : FreeBase (hallChart J) α}
    (R : Ribbon C.forget.pt (Near.time C))

def Normal (g : I → C.Y.Pt) : Prop := ∀ i, R.j (i,0) = C.Y.H.seat (g i)

variable {R} {g : I → C.Y.Pt} (h : Normal R g)

include h in
lemma Normal.coeff (i : I) (z : ℂ) (r : J.E) :
    (R.j (i,z)).toRingHom (algebraMap J.E C.Y.A r) = algebraMap J.E ℂ r := by
  have e : (Sp.map C.axes).pt (R.j (i,z)) = (Sp.map C.axes).pt (C.Y.H.seat (g i)) :=
    (R.axis (i,z)).trans (((R.axis (i,0)).symm).trans (congrArg C.forget.pt (h i)))
  rw [Sp.map_pt,Sp.map_pt] at e
  have q := congrArg Scheme.pt.toRingHom e
  rw [Sp.toRingHom_pt,Sp.toRingHom_pt] at q
  have k := RingHom.congr_fun q (MvPolynomial.C r)
  rw [RingHom.comp_apply,RingHom.comp_apply,FreeBase.axes,MvPolynomial.eval₂Hom_C] at k
  change _ = (Sp.pt (g i).toRingHom).toRingHom _ at k
  rw [Sp.toRingHom_pt] at k
  exact k.trans ((g i).commutes r)

def Normal.points (h : Normal R g) (z : I × ℂ) : C.Y.Pt :=
  ⟨(R.j z).toRingHom,h.coeff z.1 z.2⟩

include h
lemma Normal.seat_eq (z) : C.Y.H.seat (h.points z) = R.j z := Sp.pt_toRingHom _

lemma Normal.zero (i : I) : h.points (i,0) = g i := by
  apply Sol.ext
  intro a
  change (R.j (i,0)).toRingHom a = _
  rw [h i]
  change (Sp.pt (g i).toRingHom).toRingHom a = _
  rw [Sp.toRingHom_pt]
  rfl

lemma Normal.cont : Continuous h.points := by
  refine Sol.isEmbedding.continuous_iff.mpr (continuous_pi fun r => ?_)
  have c : Continuous (fun x : (Sp C.Y.A).pt ℂ => x.eval (Sp.raw r)) :=
    continuous_iff_continuousAt.mpr fun _ => pt.continuousAt_eval (Sp.regAt_raw _ _)
  exact (c.comp R.j.continuous).congr fun z => Sp.eval_raw _ _

def rayTime (ε : ℝ) (j : I) : ℂ := ((j:ℝ) * ε : ℝ)
omit h in
lemma norm_rayTime {ε : ℝ} (pos : 0 < ε) (j : I) : ‖rayTime ε j‖ ≤ ε := by
  rw [rayTime,Complex.norm_real,Real.norm_of_nonneg (mul_nonneg j.prop.1 pos.le)]
  exact mul_le_of_le_one_left pos.le j.prop.2

lemma Normal.time (i) (z : ℂ) (hz : ‖z‖ < R.δ) : h.points (i,z) C.t = z :=
  (Sp.eval_raw (R.j (i,z)) C.t).symm.trans (R.right (i,z) hz)

end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.Normal.cont
