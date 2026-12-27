import JSP1045.RationalPaths
import OAI.NumberTheory.Transcendence.Geo.Analytic.PeriodIntegration

/-
SPDX-License-Identifier: Apache-2.0
The path evaluation and rationality argument adapt OpenAI/math
(OpenAI and contributors), MixedTate/Jac/Realization.lean, at
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence
-/

/-! Integration tests on each fiber. The cell may vary arbitrarily.
Representatives of the forms are only needed after pulling back to
the smooth pairs in which the paths are taken. -/
noncomputable section
namespace JSP1045.PanelGrowth

open AlgebraicGeometry CategoryTheory Matrix Module Set Opposite
open OAI.NumberTheory.Transcendence Geo Cell Betti Analytic
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink.Coefficients

local notation "idC" => RingHom.id ℂ
local notation "ptC" => Sp.pt (RingHom.id ℂ)
local notation "Ω" => NΓ ℂ

structure Arc {B : Type} [CommRing B] (X : Cell (SchFT B)) (s : B →+* ℂ) where
  U : SchFT ℂ
  D : SchFT ℂ
  smoothU : Smooth U.π
  smoothD : Smooth D.π
  f : D ⟶ U
  map : Along (pair f) X (Sp.map s)
  x : D.pt ptC
  y : D.pt ptC
  p : Path (f.an ptC x) (f.an ptC y)
  trace : ℝ → U.pt ptC
  smooth : SmoothOn trace (Icc 0 1)
  agrees (t : unitInterval) : trace t = p t

namespace Arc

variable {B : Type} [CommRing B] {X : Cell (SchFT B)} {s : B →+* ℂ}
    (a : Arc X s)

local notation "ev" => hol_pt_comp (RingHom.id_comp s)

def test : Module.Dual ℂ (X.HB (Sp.pt s) ℂ 1) where
  toFun c := relValue (a.f.an ptC) a.p (pairB ptC ℂ 1 a.f (a.map.pullB ℂ 1 ev c))
  map_add' _ _ := by rw [map_add,map_add,map_add]
  map_smul' _ _ := by rw [map_smul,map_smul,relValue_smul]; rfl

theorem rat (b : X.HB (Sp.pt s) ℚ 1) : ∃ r : ℚ, a.test (X.castB (Sp.pt s) 1 ℚ ℂ b) = r := by
  let c := a.map.pullB ℚ 1 ev b
  refine ⟨relValue (a.f.an ptC) a.p (pairB ptC ℚ 1 a.f c), ?_⟩
  have e : a.map.pullB ℂ 1 ev (X.castB (Sp.pt s) 1 ℚ ℂ b) =
      (pair a.f).castB ptC 1 ℚ ℂ c :=
    (a.map.postS_pullB 1 ev (algebraMap ℚ ℂ).toAddMonoidHom b).symm
  change relValue (a.f.an ptC) a.p (pairB ptC ℂ 1 a.f (a.map.pullB ℂ 1 ev _)) = _
  rw [e,show pairB ptC ℂ 1 a.f ((pair a.f).castB ptC 1 ℚ ℂ c) =
    (relPost (a.f.an ptC) (algebraMap ℚ ℂ).toAddMonoidHom).H 1 (pairB ptC ℚ 1 a.f c)
    from pairS_postS (SFT.anFunctor ptC) ℚ a.f (algebraMap ℚ ℂ).toAddMonoidHom c,
    relValue_post]
  rfl

structure Reads (v : X.HN 1) (g : ℝ → ℂ) (z : ℂ) where
  α : ((Ω).obj (op a.U)).E 1
  β : ((Ω).obj (op a.D)).E (1-1)
  cycle : PairFormCycle (i := 1) a.f α β
  represents : (pair a.f).fromN 1 (a.map.pullN 1 v) = pairForm a.f 1 α β
  integrand (t : ℝ) : t ∈ Icc (0:ℝ) 1 →
    Ext.eval (fun _ : Fin 1 => (1 : ℝ)) ((asForm idC α).eval a.trace t) = g t
  correction : (asForm idC β).value a.x - (asForm idC β).value a.y = z

theorem integral [Geo.Comparison] {v : X.HN 1} {g : ℝ → ℂ} {z : ℂ}
    (h : a.Reads v g z) :
    a.test (X.periodN s 1 v) = (∫ t in (0:ℝ)..1, g t) + z := by
  have := a.smoothU
  have := a.smoothD
  change relValue (a.f.an ptC) a.p
    (pairB ptC ℂ 1 a.f (a.map.pullB ℂ 1 ev (X.periodN s 1 v))) = _
  rw [Along.pullB_periodN_complex,h.represents,
    relValue_of_integral (asForm_closed idC h.cycle.1) (h.cycle.pull_asForm idC)
      (relRestrictSmooth_period_pairForm idC h.cycle) a.p a.smooth a.agrees,
    add_sub_assoc,h.correction]
  apply congrArg (· + z)
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  exact h.integrand

end Arc
end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.Arc.integral
#print axioms JSP1045.PanelGrowth.Arc.rat
