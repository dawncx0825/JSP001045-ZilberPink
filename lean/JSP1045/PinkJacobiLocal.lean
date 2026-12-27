import JSP1045.PinkJacobiMap
import JSP1045.PinkJacobiRatio

/-! Recover the unquotiented fibre coordinates from the finite
projective maps as germs, with periods supplied by the base. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink Pink.PointedDomain
open OAI.NumberTheory.Transcendence Groups Matrix QGrp Hodge Analytic
open AlgebraicGeometry.PSpace Exponential.Siegel ThetaSpace Filter Set Topology
open scoped Plot Matrix.Norms.Elementwise MixedTate.Jets
open JSP1045.Jacobi
private lemma holThetaChar {g : ℕ} {τ : Mat g} (h : IsSiegel τ) (u : TChar g) (z : V g) :
    HolAt (Function.uncurry (θχ u)) (τ,z) := by
  let : IsHolModel (PairSpace g) :=
    inferInstanceAs (IsHolModel ((Fin g → Fin g → ℂ) × (Fin g → ℂ)))
  exact holAt_of_analyticAt (E := PairSpace g) (f := fun q => θχ u q.1 q.2) (h.analyticAt_θχ_uncurry u z)

namespace PolarOrigin

variable {m : PointedDomain} (O : PolarOrigin m) {p : Middle m} {A : PolarFamily p}
    (D : ∀ i, DarbouxChart (A.form i)) [BasisBounds.{0}] (G : Grid (D none).g)
    {Y : Type} [TopologicalSpace Y] [Plots Y] {f : m.dom → Y} {x : m.dom}

theorem read_point (i : Option (PairIndex m)) (ht : Reads f x (D i).tau)
    (hj : Reads f x (O.jacobi D G)) : Reads f x (O.setPoint D i) := by
  have hM : Reads f x (fun y => O.middleMap D G y i) :=
    (hj.comp regAt_fst).comp (regAt_apply i)
  have hi := thetaPoint_imm G ((D i).siegel (A.pos i x)) (O.z (D i) x)
  exact (ht.pair hM).recover (a := O.setPoint D i)
    (b' := fun q : PairSpace (D none).g => (q.1,thetaPoint G q))
    hi (((D i).hol_tau x).prodMk (O.hol_z (D i) x)).continuousAt

theorem read_center (k : PairIndex m) (hf : ContinuousAt f x)
    (ht : ∀ i, Reads f x (D i).tau)
    (hj : Reads f x (O.jacobi D G)) : Reads f x (O.corrected D k.1 k.2) := by
  have s (i) := (D i).siegel (A.pos i x)
  have a (i) (u : G.I) : Reads f x (fun y => θχ u.val ((D i).tau y) (O.z (D i) y)) :=
    (O.read_point D G i (ht i) hj).comp
      (q := Function.uncurry (θχ u.val)) (holThetaChar (s i) u.val (O.z (D i) x))
  have b (i) (u : G.I) : Reads f x (fun y => θ₀ u.val ((D i).tau y)) :=
    (ht i).comp (q := θ₀ u.val) (holAt_of_analyticAt ((s i).analyticAt_θ₀ u.val))
  obtain ⟨i,hi⟩ := grid_nonzero G (s none) (O.z (D none) x)
  obtain ⟨j,hj'⟩ := grid_nonzero G (s (some k)) 0
  obtain ⟨l,hl⟩ := grid_nonzero G (s none) 0
  obtain ⟨v,hv⟩ := grid_nonzero G (s (some k)) (O.z (D (some k)) x)
  have r : Reads f x (CP.proj ∘ fun y => O.two D G y k) :=
    (hj.comp regAt_snd).comp (regAt_apply k)
  have c : HolAt (fun y => O.two D G y k) x := regAt_pi.mpr fun t =>
    O.hol_block D k.1 k.2 t.2.1.val t.2.2.val t.1 x
  apply Reads.phase hf ((a (some k) v).mul (b none l)) ((a none i).mul (b (some k) j))
    (O.hol_corrected D k.1 k.2 x).continuousAt (mul_ne_zero hv hl) (mul_ne_zero hi hj')
  refine (r.ratio c.continuousAt (true,l,v) (false,i,j) (mul_ne_zero hi hj')).congr ?_
  exact .of_forall fun y => by simp only [two,block,mul_assoc]

end PolarOrigin
end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.PolarOrigin.read_center
