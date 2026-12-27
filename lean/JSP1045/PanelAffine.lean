import JSP1045.PanelWeights
import JSP1045.PanelFlags
import JSP1045.LevelGood
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleClosure
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ConstantRank
import OAI.NumberTheory.Transcendence.GeometricPeriods.PeriodBase.Bases

/-! An affine chart with finite étale level structure at each marked point. -/
noncomputable section
namespace JSP1045

open Matrix
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Groups
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink.Period
open OAI.AlgebraicGeometry.ZilberPink.Coefficients
open OAI.AlgebraicGeometry.ZilberPink.Jacobi.PeriodGeneration
open PanelGauge

variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n] {V : Panel 2 H n}

/-- Only a principal open around the original mark and then a finite étale
cover are needed. The Betti change of basis is independent of the point. -/
theorem panel_affine (hv : V.Sound) (hp : Moderate V.P) (s : H.Mark) :
    ∃ (K : Hall) (u : Pass K H) (r : H.A) (C : GL n ℚ) (D : GL n K.A)
      (J : Hall) (f : Pass J K) (i : FI)
      (b : Box (n := FI.of n) i ((panel (V.pull u) C D).pull f)),
      u.Inlet r ∧ u.lift K.zero = s ∧
      f.ψ.Etale ∧ f.ψ.Finite ∧ f.lift J.zero = K.zero ∧ Function.Surjective f.lift ∧
      b.X.Good ∧ ∀ t, (V.fiber (u.lift (f.lift t))).IsHom
        (((panel (V.pull u) C D).pull f).fiber t) (C.val.map (algebraMap ℚ ℂ)) := by
  letI : GeometricPeriods.Tin := GeometricPeriods.Tin.of_prerequisites
  letI : Clarity := Clarity.of_prerequisites
  letI : HorizontalClosure := HorizontalClosure.of_prerequisites
  obtain ⟨K,u,r,D,d,hu,hs,hF⟩ := frame hv s
  obtain ⟨C,w,hW⟩ := weights ((V.pull u).fiber K.zero)
  obtain ⟨J,f,i,b,et,fin,eq,surj,hb⟩ := good_level_cover K.zero
    (sound (V.pull u) C D (hv.pull u)) (moderate (V.pull u) C D (hp.pull u))
    (w := w) (d := d) hW (fun t => flag (V.pull u) C D t (hF t))
  exact ⟨K,u,r,C,D,J,f,i,b,hu,hs,et,fin,eq,surj,hb,fun t => move_hom _ C⟩

end JSP1045
#print axioms JSP1045.panel_affine
