import JSP1045.PrymArithmeticMatch
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Paths
import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Affine.PrincipalOpen

/-! Analytic loops on any nonempty principal open surject onto the
original loops. In particular the scalar centralizer survives even
if none of the chosen auxiliary denominators is a unit at the center. -/
noncomputable section
namespace JSP1045.Prym
open Function Matrix OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink AG Jacobi
local notation "Loops" => Path.Homotopic.Quotient

variable {H J : Hall} {f : Pass J H}

private lemma open_pass (hf : f.Principal) : AG.OpenImm f.pt := by
  let X : AffineChart H.E := { A := H.A, geometric := H.geometric, a := H.a }
  obtain ⟨U,rfl⟩ := AffineChart.of_field J hf.field
  obtain ⟨r,h⟩ := hf
  let a : AffineChart.Away X r := ⟨U,f.toHom,h⟩
  exact a.openImm

lemma principal_sails (hf : f.Principal) (s t : J.Mark)
    (q : Loops (H.loc (f.lift s)) (H.loc (f.lift t))) :
    ∃ p : Loops (J.loc s) (J.loc t), p.map f.pt ≍ q := by
  revert q
  rw [f.loc_lift,f.loc_lift]
  intro q
  obtain ⟨p,hp⟩ := (open_pass hf).paths_surjective (J.loc s) (J.loc t) q
  exact ⟨p,heq_of_eq hp⟩

variable {n : Type} [Fintype n] [DecidableEq n] (X : ArithmeticSystem 2 H n) {s : J.Mark}

theorem principal_action (hf : f.Principal) (s : J.Mark)
    (q : Loops (H.loc (f.lift s)) (H.loc (f.lift s))) :
    ∃ p : Loops (J.loc s) (J.loc s), (X.pull f).tr s s (J.sail p) =
      X.tr (f.lift s) (f.lift s) (H.sail q) := by
  obtain ⟨p,hp⟩ := principal_sails hf s s q
  exact ⟨p,by rw [← ArithmeticSystem.map_betti,← ArithmeticSystem.map_betti,X.pull_betti f s s p q hp]⟩

theorem principal_scalars (hf : f.Principal) (h : Scalars ℚ_[2] (sailAction X (f.lift s))) :
    Scalars ℚ_[2] (sailAction (X.pull f) s) := by
  choose p eq using principal_action X hf s
  apply h.transport p (LinearEquiv.refl ℚ_[2] _)
  intro q v
  change (X.tr _ _ (H.sail q)).val.mulVecLin v =
    ((X.pull f).tr s s (J.sail (p q))).val.mulVecLin v
  rw [eq]

end JSP1045.Prym
#print axioms JSP1045.Prym.principal_scalars
