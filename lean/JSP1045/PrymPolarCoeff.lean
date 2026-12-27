import JSP1045.PrymPolarReady
import JSP1045.PrymAdapted

/-! Pure coefficients over a principal open of the given base.
Only the de Rham basis changes. All Betti coordinates, arithmetic
transport and Hodge structures remain those of the input panel. -/
noncomputable section
namespace JSP1045.Prym.Polar
open AlgebraicGeometry Matrix Module
open OAI.NumberTheory.Transcendence Cell Groups PeriodBounds.GeometricFamilies
  PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink.Coefficients

variable {H K : Hall} {n l : Type} [DecidableEq n] [Fintype n] [DecidableEq l] [Fintype l]
  {V : Panel 2 H n} {W : Panel 2 H l} {D : GL l H.A} {d : l → ℤ}

def Algebraic.change (a : Algebraic W 1) (D : GL l H.A) : Algebraic (adapted W D) 1 where
  Q := a.Q
  polar := a.polar
  sign := a.sign
  J := ((isUnit_transpose _).mpr D.isUnit).unit * a.J * D
  c := a.c
  pol s := by
    let M := D.val.map (H.eval s)
    change ((W.P s).val * M)ᵀ * a.Q.Q * ((W.P s).val * M) =
      a.c.val • (D.valᵀ * a.J.val * D.val).map (H.eval s)
    rw [transpose_mul,Matrix.map_mul,Matrix.map_mul,transpose_map,
      Matrix.mul_assoc Mᵀ,← Matrix.mul_assoc _ (W.P s).val M,
      Matrix.mul_assoc Mᵀ _ (W.P s).val, a.pol,Matrix.mul_smul,Matrix.smul_mul]

def coefficient (a : Algebraic W 1) (D : GL l H.A) (d : l → ℤ) : Coeff H l where
  toArithmeticSystem := W.toArithmeticSystem
  w := 1
  grade := d
  P := (adapted W D).P
  B := a.Q
  J := (a.change D).J
  c := a.c
  omega := (adapted W D).conn

theorem good (a : Algebraic W 1) (h : Adapted W D d)
    (i : W.Integral) (b : W.BettiIntegral) (m : Moderate W.P) :
    (coefficient a D d).Good where
  P_eq := (adapted W D).P_eq
  anti s := by
    have q := a.polar.anti s
    rw [h.flag] at q
    exact q
  sign := a.sign
  pol := (a.change D).pol
  integral := i
  bettiIntegral := b
  fits := h.fits
  griff := h.griff
  moderate := h.moderate m

structure Realizes (W : Panel 2 H l) (C : Coeff H l) : Prop where
  good : C.Good
  weight : C.w = 1
  arithmetic : C.toArithmeticSystem = W.toArithmeticSystem
  flag (x) : C.flag x = (W.fiber x).F
  frame : ∃ D, C.P = (adapted W D).P

theorem pure_coefficient {X : SchFT H.A} [Smooth X.π] [IsProjective X.π]
    {m : Marking H n (single X) 1} {b : Basis n H.A ((single X).HN 1)}
    (frame : m.DefinesPeriodFrame b V) (j : W.Map V) (mono : j.Mono) (h : W.Sound)
    (i : W.Integral) (betti : W.BettiIntegral) (mod : Moderate W.P) :
    ∃ r : H.A, r ≠ 0 ∧ ∀ {K : Hall} (f : Pass K H), IsUnit (f.ψ r) →
      ∃ C, Realizes (W.pull f) C := by
  obtain ⟨r,ne,p⟩ := ready frame j mono h
  obtain ⟨t,nt,a⟩ := adaptation h
  refine ⟨r*t,mul_ne_zero ne nt,?_⟩
  intro K f unit
  rw [map_mul] at unit
  obtain ⟨D,d,ad⟩ := a f (isUnit_of_mul_isUnit_right unit)
  obtain ⟨L,lo,hi⟩ := ad.lohi
  obtain ⟨q⟩ := p f (isUnit_of_mul_isUnit_left unit) L lo hi
  exact ⟨coefficient q D d,good q ad (i.pull f) (betti.pull f) (mod.pull f),rfl,rfl,
    fun x => (ad.flag x).symm,D,rfl⟩

end JSP1045.Prym.Polar
#print axioms JSP1045.Prym.Polar.pure_coefficient
