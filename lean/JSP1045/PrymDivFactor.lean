/-
SPDX-License-Identifier: Apache-2.0
The arithmetic twist is adapted from OpenAI/math, OpenAI and contributors.
https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/AlgebraicGeometry/ZilberPink/Coefficients/TateTwist.lean
Changes for JSP1045. Use arbitrary continuous integral scalar transport
trivial on all analytic paths. Keep all period and Hodge data unchanged.
-/
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.TateTwist
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Polarizations.BettiTransport

noncomputable section
namespace JSP1045.Prym
open Matrix OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Coefficients
local notation "Loops" => Path.Homotopic.Quotient

structure Factor (H : Hall) where
  tr {x y : H.Pt} : H.Route x y → ℤ_[2]ˣ
  cont (x y : H.Pt) : Continuous (tr (x := x) (y := y))
  trans {x y z : H.Pt} (r : H.Route x y) (q : H.Route y z) :
    tr (r.trans q) = tr q * tr r
  sail {x y : H.Pt} (q : Loops x y) : tr (H.sail q) = 1

namespace Factor
variable {H J : Hall} {n : Type} [DecidableEq n] [Fintype n] (D : Factor H)

lemma dock {x y : H.Pt} (h : x = y) : D.tr (H.dock h) = 1 := by
  subst y
  simpa using D.sail (.refl x)

def pull (f : Hom J H) : Factor J where
  tr r := D.tr (f.send rfl rfl r)
  cont _ _ := (D.cont _ _).comp (f.continuous_send ..)
  trans r q := by rw [f.send_trans _ rfl,D.trans]
  sail q := by rw [f.send_sail,D.sail]

def system (V : ArithmeticSystem 2 H n) : ArithmeticSystem 2 H n where
  tr _ _ r := scalarPadic n (D.tr r) * V.tr _ _ r
  shift := V.shift
  continuous_tr s t := (continuous_scalarPadic.comp (D.cont _ _)).mul (V.continuous_tr s t)
  tr_sail _ _ _ := by rw [V.tr_sail,D.sail,map_one,one_mul]
  tr_dock _ _ _ := by rw [D.dock,map_one,one_mul,V.tr_dock]
  tr_trans s t q r p := by
    have c : scalarPadic n (D.tr r) * V.tr t q p = V.tr t q p * scalarPadic n (D.tr r) := by
      apply Units.ext
      rw [Units.val_mul,Units.val_mul,scalarPadic_val,Matrix.smul_mul,Matrix.mul_smul,
        one_mul,mul_one]
    rw [V.tr_trans s t,D.trans,map_mul,mul_assoc,← mul_assoc _ (V.tr t q p),c,
      mul_assoc,← mul_assoc]

lemma system_val (V : ArithmeticSystem 2 H n) (s t) (r : H.Route (H.loc s) (H.loc t)) :
    ((D.system V).tr s t r).val =
      algebraMap ℤ_[2] ℚ_[2] (D.tr r).val • (V.tr s t r).val := by
  change (scalarPadic n (D.tr r) * V.tr s t r).val = _
  rw [Units.val_mul,scalarPadic_val,Matrix.smul_mul,one_mul]

lemma integral {V : ArithmeticSystem 2 H n} (h : V.Integral) : (D.system V).Integral := by
  intro s t r
  obtain ⟨X,e⟩ := h s t r
  exact ⟨GeneralLinearGroup.scalar n (D.tr r) * X, by rw [map_mul,e]; rfl⟩

lemma betti (V : ArithmeticSystem 2 H n) (s t) (q : Loops (H.loc s) (H.loc t)) :
    (D.system V).betti s t q = V.betti s t q := by
  have inj : Function.Injective (GeneralLinearGroup.map (n := n) (algebraMap ℚ ℚ_[2])) :=
    Units.map_injective (Matrix.map_injective (algebraMap ℚ ℚ_[2]).injective)
  apply inj
  rw [ArithmeticSystem.map_betti,V.map_betti]
  change scalarPadic n (D.tr (H.sail q)) * _ = _
  rw [D.sail,map_one,one_mul]

def panel (V : Panel 2 H n) : Panel 2 H n where
  toArithmeticSystem := D.system V.toArithmeticSystem
  fiber := V.fiber
  weight := V.weight
  morph := V.morph
  P := V.P
  P_eq := V.P_eq

def coeff (V : Coeff H n) : Coeff H n :=
  { V with toArithmeticSystem := D.system V.toArithmeticSystem }

theorem good {V : Coeff H n} (h : V.Good) : (D.coeff V).Good :=
  ⟨h.P_eq,h.anti,h.sign,h.pol,D.integral h.integral,h.bettiIntegral,h.fits,h.griff,h.moderate⟩

end Factor
end JSP1045.Prym
#print axioms JSP1045.Prym.Factor.good
#print axioms JSP1045.Prym.Factor.betti
