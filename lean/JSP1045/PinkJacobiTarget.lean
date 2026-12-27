import OAI.AlgebraicGeometry.ZilberPink.AG.CPChart
import OAI.AlgebraicGeometry.ZilberPink.AG.Projective
import OAI.AlgebraicGeometry.ZilberPink.AG.SmoothPt
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective

/-! The two nonzero blocks cut out a smooth quasi-projective open. -/
noncomputable section
namespace JSP1045.PinkBridge
open Set OAI.NumberTheory.Transcendence Analytic
open OAI.AlgebraicGeometry.ZilberPink AG
open _root_.AlgebraicGeometry PSpace

abbrev BlockIndex (I : Type) := Bool × I × I
abbrev FibreAmbient (L I : Type) := (Option L → CP I) × (L → CP (BlockIndex I))

def fibreOpen (L I : Type) : Set (FibreAmbient L I) :=
  {y | ∀ l e, ∃ i j : I, InChart (y.2 l) (e,i,j)}

variable (L I : Type) [Finite L] [Finite I]

lemma fibre_open : ZO (fibreOpen L I) := by
  have e : fibreOpen L I = ⋂ l : L, ⋂ b : Bool, ⋃ i : I, ⋃ j : I,
      (fun y : FibreAmbient L I => y.2 l) ⁻¹' {p | InChart p (b,i,j)} := by
    ext y
    simp [fibreOpen]
  rw [e]
  exact zo_iInter fun l => zo_iInter fun b => zo_iUnion fun i => zo_iUnion fun j =>
    (zo_inChart (b,i,j)).preimage (morph_snd.apply l)

instance fibre_lc : Fact (ZLC (fibreOpen L I)) := ⟨(fibre_open L I).zlc⟩

theorem fibre_smooth : Smooth (model (fibreOpen L I)).π :=
  (fibre_open L I).openImm_val.smooth
    (smooth_prod (smooth_pi fun _ => inferInstance) (smooth_pi fun _ => inferInstance))

theorem fibre_qp : IsQuasiProjective (model (fibreOpen L I)).π := by
  letI : CategoryTheory.MorphismProperty.IsStableUnderComposition (C := Scheme.{0}) @IsQuasiProjective :=
    ⟨fun f g hf hg => IsQuasiProjective.comp f g⟩
  exact imm_val.quasiProjective
    (prop_prod @IsQuasiProjective (prop_pi @IsQuasiProjective fun _ => inferInstance)
      (prop_pi @IsQuasiProjective fun _ => inferInstance))

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.fibre_smooth
#print axioms JSP1045.PinkBridge.fibre_qp
