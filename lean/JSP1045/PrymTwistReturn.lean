import JSP1045.PrymFactorExtend

/-! The geometric scalar centralizer on the moving-node family
forces any arithmetization of its Betti restriction on a dense open
to agree there with a twist coming from the entire family. -/
noncomputable section
namespace JSP1045.Prym
open Function OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems

variable {J H : Hall} {f : Pass J H} {n : Type} [Fintype n] [DecidableEq n]

theorem Factor.unique_principal (hf : f.Principal) :
    Injective (fun D : Factor H => D.pull f.toHom) := by
  intro C D h
  obtain ⟨s,hs⟩ := J.dense_loc_injective.nonempty
  apply Factor.by_loop (H.loc (f.lift s))
  intro r
  obtain ⟨u,rfl⟩ := principal_loops hf hs r
  rw [Pass.sendLift,C.send_val,D.send_val]
  exact congrArg (fun A : Factor J => A.tr u) h

theorem twist_return (hf : f.Principal) (X : ArithmeticSystem 2 H n)
    (Y : ArithmeticSystem 2 J n) {s : J.Mark} (inj : Injective (J.eval s))
    (betti : ∀ q, (X.pull f).betti s s q = Y.betti s s q)
    (sc : Scalars ℚ_[2] (sailAction X (f.lift s))) :
    ∃ C : Factor H, (C.pull f.toHom).system Y = X.pull f := by
  obtain ⟨D,e⟩ := factor_exists (X.pull f) Y inj betti (principal_scalars X hf sc)
  obtain ⟨C,h⟩ := D.extend_principal hf
  exact ⟨C,h.symm ▸ e⟩

theorem twist_extend (hf : f.Principal) (X : ArithmeticSystem 2 H n)
    (Y : ArithmeticSystem 2 J n) {s : J.Mark} (inj : Injective (J.eval s))
    (betti : ∀ q, (X.pull f).betti s s q = Y.betti s s q)
    (sc : Scalars ℚ_[2] (sailAction X (f.lift s))) :
    ∃ C : Factor H, (C.system X).pull f = Y := by
  have sc' : Scalars ℚ_[2] (sailAction Y s) := by
    apply (principal_scalars X hf sc).transport id (LinearEquiv.refl ℚ_[2] _)
    intro q v
    change ((X.pull f).tr s s (J.sail q)).val.mulVecLin v =
      (Y.tr s s (J.sail q)).val.mulVecLin v
    rw [← ArithmeticSystem.map_betti,← ArithmeticSystem.map_betti,betti]
  obtain ⟨D,e⟩ := factor_exists Y (X.pull f) inj (fun q => (betti q).symm) sc'
  obtain ⟨C,h⟩ := D.extend_principal hf
  exact ⟨C,by rw [C.pull_system,h,e]⟩

end JSP1045.Prym
#print axioms JSP1045.Prym.Factor.unique_principal
#print axioms JSP1045.Prym.twist_return
#print axioms JSP1045.Prym.twist_extend
