import JSP1045.PrymDivFactorMatch

/-! If the geometric centralizer is scalar, any other arithmetic system
with identical Betti monodromy in the given frame is a scalar twist. -/
noncomputable section
namespace JSP1045.Prym
open Matrix OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
local notation "K" => ℚ_[2]
local notation "Loops" => Path.Homotopic.Quotient

variable {H : Hall} {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

theorem factor_bases (X : ArithmeticSystem 2 H m) (Y : ArithmeticSystem 2 H n)
    (s : H.Mark) (β : Matrix m n K)
    (h : ∀ r, (X.tr s s r).val * β = β * (Y.tr s s r).val) (u v : H.Mark) (r) :
    (X.tr u v r).val * β = β * (Y.tr u v r).val := by
  let p (t : H.Mark) : Loops s t := .mk (PathConnectedSpace.somePath _ _)
  let a (t : H.Mark) := H.sail ((p t).map H.loc)
  have eq := h (((a u).trans r).trans (a v).symm)
  simpa only [X.tr_trans s v s,Y.tr_trans s v s,X.tr_trans s u v,Y.tr_trans s u v,
    X.tr_symm,Y.tr_symm,a,X.tr_sail,Y.tr_sail,inv_one,mul_one,one_mul] using eq

theorem factor_exists (X Y : ArithmeticSystem 2 H n) {s : H.Mark}
    (inj : Function.Injective (H.eval s))
    (betti : ∀ q, X.betti s s q = Y.betti s s q)
    (sc : Scalars K (sailAction X s)) : ∃ D : Factor H, D.system Y = X := by
  obtain ⟨D,h⟩ : ∃ D : Factor H, ∀ r,
      (X.tr s s r).val * (1 : Matrix n n K) = 1 * ((D.system Y).tr s s r).val := by
    cases isEmpty_or_nonempty n with
    | inl empty =>
      let D : Factor H := {
        tr := fun _ => 1
        cont := fun _ _ => continuous_const
        trans := fun _ _ => (one_mul _).symm
        sail := fun _ => rfl
      }
      exact ⟨D,fun _ => Subsingleton.elim _ _⟩
    | inr ne =>
      refine factor_match X Y s 1 one_ne_zero ?_ ?_
      · intro q
        rw [mul_one,one_mul,← X.map_betti,← Y.map_betti,betti]
      · intro r
        rw [mul_one,one_mul]
        exact scalar_arithmetic X Y inj betti sc r
  have e (u v : H.Mark) (r) : (D.system Y).tr u v r = X.tr u v r := by
    apply Units.ext
    simpa only [mul_one,one_mul] using (factor_bases X _ s _ h u v r).symm
  refine ⟨D,ArithmeticSystem.ext (funext fun u => funext fun v => funext (e u v)) ?_⟩
  funext u v d
  have k := e u v (H.dock d)
  rw [ArithmeticSystem.tr_dock,ArithmeticSystem.tr_dock] at k
  exact Units.map_injective (Matrix.map_injective (algebraMap ℚ K).injective) k

end JSP1045.Prym
#print axioms JSP1045.Prym.factor_exists
