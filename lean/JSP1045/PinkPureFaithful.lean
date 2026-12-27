import OAI.NumberTheory.Transcendence.Groups.Arith.Adelic

namespace JSP1045.PinkBridge
open OAI.NumberTheory.Transcendence Groups Set Matrix Modularity

theorem faithful_diagonal {n : Type} [Fintype n] [DecidableEq n]
    {G : Subgroup (GL n ℂ)} (d : DefinedOver ℚ (G : Set (GL n ℂ))) :
    Function.Injective d.diagonal := by
  intro a b h
  let q : Nat.Primes := ⟨2,Nat.prime_two⟩
  have : Nontrivial Af := ⟨0,1,fun e => (zero_ne_one : (0:ℚ_[q]) ≠ 1) (congrArg (fun u : Af => u q) e)⟩
  have p : GeneralLinearGroup.map (algebraMap ℚ Af) (coordsLift G ℚ a) =
      GeneralLinearGroup.map (algebraMap ℚ Af) (coordsLift G ℚ b) :=
    congrArg Subtype.val h
  have e : coordsLift G ℚ a = coordsLift G ℚ b := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    apply (algebraMap ℚ Af).injective
    exact congrArg (fun u : GL n Af => u.val i j) p
  apply Subtype.ext
  apply Subtype.ext
  rw [← map_coordsLift a,← map_coordsLift b,e]
end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.faithful_diagonal
