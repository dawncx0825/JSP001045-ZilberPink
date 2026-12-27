import OAI.NumberTheory.Transcendence.Geo.Proj.Twist
import OAI.NumberTheory.Transcendence.Geo.Log.StrictSmooth

/-! Division of a twisted differential by the square-root section.
The branch calculation uses the ordinary derivative of the quadratic
relation, including at points where the root is not a unit. -/
noncomputable section
set_option maxHeartbeats 260000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Function Filter Topology
open OAI.NumberTheory.Transcendence LogSch LogFam

theorem unframe {T : Type} [TopologicalSpace T] {R : RingSh (TopSite T)}
    {M : ModSh R} {L : LineBundle R} (y : R.Raw) (reg : L.Reg y)
    (mono : ∀ x, Injective (fun m : M x => y x • m))
    (w : M.Raw) (dv : ∀ x, ∃ m : M x, y x • m = w x) :
    ∃ m : M.Raw, y • m = w ∧ ∀ x, M.TwRegAt L x w → M.RegAt x m := by
  choose m hm using dv
  have e : y • (show M.Raw from m) = w := funext hm
  refine ⟨m,e,?_⟩
  intro x hw
  apply Sheets.regAt_reflect (b := (M.twist L).sheets) (f := fun z v => y z • v)
    (fun _ ht => (reg x).smul_twist ht) (Eventually.of_forall mono)
  rw [← e] at hw
  exact hw

theorem branch_differential {A B : Type} [CommRing A] [CommRing B]
    {P : Prelog A} {Q : Prelog B} {D : Diff P} {E : Diff Q}
    {f : A →+* B} {φ : P.Hom Q f} (a : D.Allows E φ)
    (z : A) (y : B) (e : f z = y^2)
    (monic : ∀ w : D.Omega, ∃ c : A, c • D.dx z = w) (w : D.Omega) :
    ∃ m : E.Omega, y • m = a.omegaMap w := by
  obtain ⟨c,rfl⟩ := monic w
  refine ⟨f c • (E.dx y + E.dx y),?_⟩
  rw [map_smulₛₗ,a.omegaMap_dx,e,pow_two,E.dx_mul,smul_comm y,smul_add]

theorem rank_one {S : LogSch} (A : LogFam S) {x : A.X} {z : A.X.Os x}
    (strict : (A.π.log.stalk x).IsStrict)
    (c : A.π.hom.Chart x (fun _ : Unit => z))
    (w : (A.diff.stalk x).Omega) :
    ∃ r : A.X.Os x, r • (A.diff.stalk x).dx z = w := by
  let b := A.strictBasis strict c
  refine ⟨b.repr w (),?_⟩
  have h := b.sum_repr w
  simpa only [Fintype.sum_unique,b,strictBasis_apply] using h

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.unframe
#print axioms JSP1045.Prym.Graph.branch_differential
#print axioms JSP1045.Prym.Graph.rank_one
