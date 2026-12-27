import JSP1045.PinkPureCusp
import JSP1045.PinkPurePeriods

/-! Arithmetic directions for a neighbourhood of a foot point. -/
noncomputable section
namespace JSP1045.PinkGrowth
open OAI.AlgebraicGeometry.ZilberPink Pink PointedDomain
open OAI.NumberTheory.Transcendence Groups Matrix Set Module Filter Topology
open JSP1045.PinkBridge
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped Matrix.Norms.Operator

variable {m : PointedDomain} {ι : Type} [Fintype ι] {b : LieFrame m.P ι}
    {A : AtHodge (m.h m.pt)} {p : m.Prime} {K : m.Level}

abbrev Plane (G : QGrp) := Submodule ℝ (RealLie G)

def RationalSpace {G : QGrp} (b : LieFrame G ι) (V : Plane G) :=
  V ≤ Submodule.span ℝ ((V : Set _) ∩ (b.grid : Set _))

structure Block (b : LieFrame m.P ι) (K : m.Level) (V : Plane m.P) where
  I : Type
  [fin : Fintype I]
  z : I → RealLie m.P
  r : I → ℝ
  pos : ∀ i, 0 < r i
  mem : ∀ i, z i ∈ V
  nz : ∀ i, z i ≠ 0
  grid : ∀ i, r i • z i ∈ b.grid
  period : ∀ i, m.P.ex (r i • (z i).val) ∈ m.Gamma K
attribute [instance] Block.fin

variable {V : Plane m.P}

def Block.vec (d : Block b K V) (i : d.I) := d.r i • d.z i

def Fits (A : AtHodge (m.h m.pt)) (p : m.Prime) (w : InnerAbelian V)
    (d : Block b K V) (δ : ℝ) (g : m.moves) : Prop :=
  let g' := PrimeReal p g
  let e := direction A g' w
  (∀ i, ‖normMap A g' (d.z i) - normMap A g' e‖ ≤ δ) ∧
  ∃ u : d.I → ℝ, (∀ i, 0 ≤ u i) ∧ ∑ i, u i • d.vec i = e

lemma block_near (A : AtHodge (m.h m.pt)) (p : m.Prime) (K : m.Level)
    (w : InnerAbelian V) (rat : RationalSpace b V) (nv : V ≠ ⊥)
    {δ : ℝ} (hδ : 0 < δ) (g : m.moves) :
    ∃ d : Block b K V, ∀ᶠ u in 𝓝 g, Fits A p w d δ u := by
  let a := PrimeReal p g
  let e := direction A a w
  have q := direction_axis A a w
  have ne : e ≠ 0 := by
    intro h
    apply nv
    refine bot_unique fun v hv => (show v = 0 from ?_)
    exact ((q.dil _ hv).symm.trans (by change ⁅⁅e,_⁆,v⁆ = 0; rw [h,zero_lie,zero_lie]))
  have c : Tendsto (fun y => normMap A a (direction A (PrimeReal p y) w))
      (𝓝 g) (𝓝 (normMap A a e)) := by
    let l := ((normMap A a).toLinearMap.comp A.J.symm.toLinearMap).toContinuousLinearMap
    suffices Continuous (fun y => normMap A a (direction A (PrimeReal p y) w)) from
      this.tendsto g
    refine (l.continuous.comp ((direction_fixed A w).comp (primeReal_continuous p))).congr ?_
    intro y
    change normMap A a (A.J.symm (A.J _)) = _
    rw [A.J.symm_apply_apply]
  obtain ⟨I,fi,z,mz,t⟩ := finite_directions rat (normMap A a)
    ne q.mem (fun _ => (direction_axis A _ w).mem) c hδ
  have d (i : I) : ∃ r : ℝ, 0 < r ∧ r • z i ∈ b.grid ∧
      m.P.ex (r • (z i).val) ∈ m.Gamma K := by
    obtain ⟨s,hs,l⟩ := (mz i).2.2.2
    obtain ⟨n,hn,nt,-⟩ := axis_period m b l (q.dil _ (V.smul_mem _ (mz i).1)) K
    refine ⟨(n : ℝ) * s,by positivity,?_,?_⟩
    · rw [mul_smul,Nat.cast_smul_eq_nsmul]
      exact b.grid.toAddSubmonoid.nsmul_mem l n
    · rw [mul_smul,Nat.cast_smul_eq_nsmul]
      exact nt
  choose r hr iz hz using d
  let u : Block b K V :=
    ⟨I,z,r,hr,fun i => (mz i).1,fun i => (mz i).2.1,iz,hz⟩
  have a' : ∀ᶠ y in 𝓝 g, ∀ i, ‖normMap A (PrimeReal p y) (z i) -
      normMap A (PrimeReal p y) (direction A (PrimeReal p y) w)‖ < δ :=
    eventually_all.mpr fun i => ((((move_norm_cont A (z i)).sub
      (direction_continuous A w)).norm.comp (primeReal_continuous p)).tendsto g).eventually
        (gt_mem_nhds (mz i).2.2.1)
  refine ⟨u,?_⟩
  filter_upwards [a',t] with y h1 h2
  obtain ⟨c,cp,-,e'⟩ := h2
  refine ⟨fun i => (h1 i).le,fun i => c i / r i,
    fun i => div_nonneg (cp i) (hr i).le,?_⟩
  change ∑ i, (c i / r i) • (r i • z i) = _
  refine Eq.trans ?_ e'
  exact Finset.sum_congr rfl fun i _ => by rw [smul_smul,div_mul_cancel₀ _ (hr i).ne']

end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.block_near

end

noncomputable section
namespace JSP1045.PinkGrowth
open OAI.AlgebraicGeometry.ZilberPink Pink PointedDomain
open OAI.NumberTheory.Transcendence Groups Matrix Set Module
attribute [local instance 100] LieRing.ofAssociativeRing
open scoped Matrix.Norms.Operator InnerProductSpace

variable {G : QGrp} {ι : Type} [Fintype ι] {h : Hodge G} (A : AtHodge h)
  (b : LieFrame G ι)

variable {m : PointedDomain}

theorem translate_top {g y : G.pts ℝ} {z : RealLie G} {C τ : ℝ}
    {V : Submodule ℝ (RealLie G)} [DecidableEq ι]
    (a : G.pts ℝ) (ha : b.rep a.val ∈ (QGrp.gl ι).pts ℤ)
    (mv : Travel h y g z)
    (s : Stack (b.grid : Set (RealLie G)) (weight A g) C τ (place A g) V z) :
    ∃ W z', Travel h (a*y) (a*g) z' ∧
      Stack (b.grid : Set (RealLie G)) (weight A (a*g)) C τ (place A (a*g)) W z' := by
  have e := s.map (adR a.val a.property)
    (b.ad_grid a ha) (weight_left A a g)
  rw [place_left A] at e
  exact ⟨_,_,mv.left a,e⟩

set_option maxHeartbeats 500000 in
theorem prime_positions (p : m.Prime) (N : m.Level) (b : LieFrame m.P ι)
    (A : AtHodge (m.h m.pt)) :
    ∃ (C τ : ℝ) (K : Set m.moves), 1 ≤ C ∧ 0 < τ ∧ IsCompact K ∧
      ∀ y : m.moves, ∃ k ∈ m.deck N, ∃ g ∈ K, ∃ W z,
        Travel (m.h m.pt) (PrimeReal p (k*y)) (PrimeReal p g) z ∧
        Stack (b.grid : Set (RealLie m.P)) (weight A (PrimeReal p g))
          C τ (place A (PrimeReal p g)) W z := by
  classical
  have nc := (p.seed m.pt).noncompact
  obtain ⟨size,u⟩ := shortest_exists b A nc
  obtain ⟨C,τ,c,s⟩ := folding A b nc u
  obtain ⟨D,d,r⟩ := shortest_thick b A p.crest u s.positive
  let X := {g : m.P.pts ℝ // τ ≤ size g}
  obtain ⟨K,hk,t⟩ := finite_cover_vle ((m.peak_arithmetic N).commensurable.vle'.inf
    (QGrp.Hom.vle_integral b.rep)) (fun x : X => x.val.val) d (fun x => r x.val x.property)
  refine ⟨C,τ,Subtype.val ⁻¹' K,c,s.positive,
    m.closed_moves.isClosedEmbedding_subtypeVal.isCompact_preimage hk,fun y => ?_⟩
  obtain ⟨g,V,z,th,mv,stack⟩ := s.descend (PrimeReal p y)
  obtain ⟨k,⟨ak,rk⟩,tk⟩ := t ⟨g,th⟩
  let a : m.moves := ⟨k,m.Gamma_moves N ak⟩
  have g0 : g.val ∈ m.moves := by
    have u : y.val⁻¹ * g.val ∈ m.moves := p.peak_warm_le mv.1
    simpa using m.moves.mul_mem y.property u
  let u : m.moves := ⟨g.val,g0⟩
  refine ⟨a,ak,a*u,tk,?_⟩
  have ee := translate_top A b (PrimeReal p a) rk mv stack
  change ∃ W z', Travel (m.h m.pt) (PrimeReal p a * PrimeReal p y) (PrimeReal p a * g) z' ∧
    Stack (b.grid : Set (RealLie m.P)) (weight A (PrimeReal p a*g)) C τ (place A (PrimeReal p a*g)) W z'
  exact ee

end JSP1045.PinkGrowth
#print axioms JSP1045.PinkGrowth.prime_positions
