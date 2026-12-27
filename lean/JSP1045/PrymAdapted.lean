import JSP1045.PanelFlags
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.Pullback
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VFlag
import OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrames

/-! An algebraic de Rham frame adapted to the Hodge filtration on a
principal open. Betti data and all fibers stay unchanged. -/
noncomputable section
namespace JSP1045.Prym.Polar
open Matrix Filter
open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.MarkedSystems
open MumfordTate.Spec
open OAI.AlgebraicGeometry.ZilberPink.Coefficients
open OAI.NumberTheory.Transcendence.IteratedPeriods (standardFiltration)
open scoped _root_.Topology

variable {H K : Hall} {n : Type} [DecidableEq n] [Fintype n]

def adapted (V : Panel 2 H n) (D : GL n H.A) : Panel 2 H n where
  toHodgeSystem := V.toHodgeSystem
  P s := V.P s * GeneralLinearGroup.map (H.eval s) D
  P_eq s t e := by
    have eq : H.eval t = H.eval s := congrArg Sol.toRingHom e.symm
    rw [V.P_eq s t e,eq,mul_assoc]

private def fromAdapted (V : Panel 2 H n) (D : GL n H.A) : (adapted V D).Map V where
  toMap := .id _
  dR := D.val
  comm s := by
    rw [HodgeSystem.Map.id_β, show (1 : Matrix n n ℚ).map (algebraMap ℚ ℂ) = 1 from
      _root_.map_one (algebraMap ℚ ℂ).mapMatrix, Matrix.one_mul]
    rfl

variable {V : Panel 2 H n} {D : GL n H.A} {d : n → ℤ}

private theorem adapted_fits (h : V.Sound) (D : GL n H.A) :
    (adapted V D).Fits (adapted V D).conn := by
  have a := h.conn.mono (fromAdapted V D) D⁻¹.val (Units.inv_mul D)
  rw [a.conn]
  exact a

private theorem sparse (h : V.Griff) (fit : V.Fits V.conn)
    (flag : ∀ s, (V.fiber s).F = push (V.P s).val (standardFiltration d))
    (i j : n) (lt : d i < d j - 1) : V.conn i j = 0 := by
  apply Plot.detect
  intro g
  have derivative : HasDerivAt (fun z => (V.P (g.pt z)).val.col j)
      (((V.P (g.pt 0)).val * V.conn.map g.hit).col j) 0 :=
    hasDerivAt_pi.mpr fun a => fit g a j
  have m := h g (d j) _ _ derivative (Eventually.of_forall fun z => by
    rw [flag, ← mulVec_single_one]
    exact mulVec_mem_push _
      (OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame.single_mem_standardFiltration
        j le_rfl))
  rw [col_mul_eq_mulVec_col, flag, mulVec_mem_push_iff (V.P _).isUnit] at m
  exact m i lt

structure Adapted (V : Panel 2 H n) (D : GL n H.A) (d : n → ℤ) : Prop where
  flag (x) : (V.fiber x).F = push ((adapted V D).P x).val (standardFiltration d)
  fits : (adapted V D).Fits (adapted V D).conn
  griff (i j : n) : d i < d j - 1 → (adapted V D).conn i j = 0
  moderate : Moderate V.P → Moderate (adapted V D).P

theorem Adapted.lohi (a : Adapted V D d) :
    ∃ L : ℕ, (∀ x, (V.fiber x).F (-(L : ℤ)) = ⊤) ∧ ∀ x, (V.fiber x).F ((L : ℤ) + 1) = ⊥ := by
  let L := Finset.univ.sup fun i => (d i).natAbs
  have b (i) : (d i).natAbs ≤ L := Finset.le_sup (f := fun i => (d i).natAbs) (Finset.mem_univ i)
  refine ⟨L, fun x => ?_, fun x => ?_⟩
  · rw [a.flag]
    refine top_unique fun y _ => ?_
    obtain ⟨v,rfl⟩ := mulVec_surjective_iff_isUnit.mpr ((adapted V D).P x).isUnit y
    exact mulVec_mem_push _ (fun i hi => by have := b i; omega)
  · rw [a.flag]
    apply bot_unique
    rintro y ⟨v,hv,rfl⟩
    have e : v = 0 := funext fun i => hv i (by have := b i; omega)
    rw [e,map_zero]
    exact Submodule.zero_mem _

theorem adaptation (h : V.Sound) :
    ∃ r : H.A, r ≠ 0 ∧ ∀ {K : Hall} (f : Pass K H), IsUnit (f.ψ r) →
      ∃ D d, Adapted (V.pull f) D d := by
  obtain ⟨d,A,ne,E⟩ := PanelGauge.exists_local_frame h H.zero
  refine ⟨A.det, fun he => ne (by rw [he,map_zero]), ?_⟩
  intro K f unit
  have inv : IsUnit (A.map f.ψ) := by
    apply (isUnit_iff_isUnit_det _).mpr
    rw [RingHom.map_det] at unit
    exact unit
  let D := inv.unit
  have eq : standardFiltration d = FlagInterpolation.std d := by
    ext
    exact FlagInterpolation.mem_std.symm
  have fl (x) : ((V.pull f).fiber x).F =
      push ((adapted (V.pull f) D).P x).val (standardFiltration d) := by
    rw [eq]
    change (V.fiber (f.lift x)).F = FlagInterpolation.push
      ((V.P (f.lift x)).val * (A.map f.ψ).map (K.eval x)) (FlagInterpolation.std d)
    rw [f.eval_matrix]
    apply E
    rw [f.eval_lift]
    exact (unit.map (K.eval x)).ne_zero
  have fit := adapted_fits (h.pull f) D
  refine ⟨D,d,fl,fit,sparse (V := adapted (V.pull f) D) (h.pull f).griff fit fl,?_⟩
  intro m X _ _ _ x hx hs g hg
  exact (m x hx hs g hg).mul (hg.pair D)

end JSP1045.Prym.Polar
#print axioms JSP1045.Prym.Polar.adaptation
#print axioms JSP1045.Prym.Polar.Adapted.lohi
