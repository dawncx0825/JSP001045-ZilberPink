import JSP1045.PinkThetaImmersion
import JSP1045.PinkPolarBlock

/-! Finite projective coordinates on the mixed domain. Both blocks of
each central coordinate are nonvanishing as vectors. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink Pink.PointedDomain
open OAI.NumberTheory.Transcendence Groups Matrix QGrp Hodge Analytic
open AlgebraicGeometry.PSpace Exponential.Siegel ThetaSpace Filter Set Topology
open scoped Plot Matrix.Norms.Elementwise MixedTate.Jets
open JSP1045.Jacobi
namespace PolarOrigin

variable {m : PointedDomain} (O : PolarOrigin m) {p : Middle m} {A : PolarFamily p}
    (D : ∀ i, DarbouxChart (A.form i)) [BasisBounds.{0}] (G : Grid (D none).g)

abbrev PairIndex (m : PointedDomain) := m.P.n × m.P.n
abbrev setPoint (i : Option (PairIndex m)) (x : m.dom) : PairSpace (D none).g :=
  ((D i).tau x,O.z (D i) x)

def middleMap (x : m.dom) (i : Option (PairIndex m)) :=
  thetaPoint G (O.setPoint D i x)

def two (x : m.dom) (l : PairIndex m) (i : Bool × G.I × G.I) :=
  O.block D l.1 l.2 x i.2.1.val i.2.2.val i.1

def centralMap (x : m.dom) (l : PairIndex m) := CP.proj (O.two D G x l)

def jacobi (x : m.dom) := (O.middleMap D G x,O.centralMap D G x)

theorem both (x : m.dom) (l : PairIndex m) (e : Bool) :
    ∃ i j : G.I, O.two D G x l (e,i,j) ≠ 0 := by
  have s (i) := (D i).siegel (A.pos i x)
  cases e
  · obtain ⟨i,hi⟩ := grid_nonzero G (s none) (O.z (D none) x)
    obtain ⟨j,hj⟩ := grid_nonzero G (s (some l)) 0
    exact ⟨i,j,mul_ne_zero hi hj⟩
  · obtain ⟨i,hi⟩ := grid_nonzero G (s none) 0
    obtain ⟨j,hj⟩ := grid_nonzero G (s (some l)) (O.z (D (some l)) x)
    exact ⟨i,j,mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) hj) hi⟩

theorem two_ne (x : m.dom) (l : PairIndex m) : O.two D G x l ≠ 0 := by
  obtain ⟨i,j,h⟩ := O.both D G x l false
  exact fun e => h (congrFun e (false,i,j))

theorem hol_jacobi (x : m.dom) : HolAt (O.jacobi D G) x := by
  refine RegAt.prodMk (regAt_pi.mpr fun i => ?_) (regAt_pi.mpr fun l => ?_)
  · exact (thetaPoint_hol G ((D i).siegel (A.pos i x)) (O.z (D i) x)).comp (f := O.setPoint D i) (x := x)
      (((D i).hol_tau x).prodMk (O.hol_z (D i) x))
  · exact (CP.regAt_proj (O.two_ne D G x l)).comp (f := fun y => O.two D G y l) (x := x)
      (regAt_pi.mpr fun i => O.hol_block D l.1 l.2 i.2.1.val i.2.2.val i.1 x)

private lemma project_scale {ι : Type} [Nonempty ι] {u v : ι → ℂ}
    (hv : v ≠ 0) {c : ℂ} (hc : c ≠ 0) (e : ∀ i, u i = c * v i) :
    CP.proj u = CP.proj v := by
  rw [show u = c • v from funext e]
  exact CP.proj_of_rep (CP.rep_smul (CP.rep_proj hv) hc)

theorem jacobi_level {U : Set m.P.af} (hu : U ∈ 𝓝 1) :
    ∃ K : m.Level, DefinedOver.LevelNeat K.val ∧ (K.val : Set m.P.af) ⊆ U ∧
      ∀ g ∈ m.Gamma K, ∀ x : m.dom, O.jacobi D G (m.act g x) = O.jacobi D G x := by
  obtain ⟨J,_,ju,b⟩ := O.block_level D G.L G.level_ne hu
  obtain ⟨K,nk,kj,e⟩ := O.multipliers D G.L G.level_ne
    (J.property.2.mem_nhds J.val.one_mem)
  refine ⟨K,nk,kj.trans ju,?_⟩
  intro g hg x
  obtain ⟨c,hc⟩ := (e g hg).2 x
  refine Prod.ext (funext fun i => ?_) (funext fun l => ?_)
  · let a (y) := expi (thetaQuad ((D i).tau y) (O.w (D i) y))
    have hn (y) : a y ≠ 0 := Complex.exp_ne_zero _
    let t := expi (-(O.turn (A := A) i g x)) * c i
    have ht : t ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) (hc i).1
    apply project_scale (thetaVec_ne G ((D i).siegel (A.pos i x)) (O.z (D i) x))
      (div_ne_zero (mul_ne_zero ht (hn x)) (hn (m.act g x)))
    intro j
    have u := ((hc i).2 _ (G.level j)).2
    rw [thetaF_vec,thetaF_vec,← mul_assoc] at u
    change _ = _ / _ * _
    rw [div_mul_eq_mul_div,eq_div_iff (hn _),mul_comm]
    exact u
  · obtain ⟨d,hd,k⟩ := b g (Gamma_mono (K := K) (L := J) kj hg) x l.1 l.2
    exact project_scale (O.two_ne D G x l) hd fun i =>
      k _ _ (G.level i.2.1) (G.level i.2.2) i.1

end PolarOrigin
end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.PolarOrigin.hol_jacobi
#print axioms JSP1045.PinkBridge.PolarOrigin.jacobi_level
