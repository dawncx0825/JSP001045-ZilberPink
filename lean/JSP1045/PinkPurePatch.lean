import JSP1045.PinkPureLocal
import JSP1045.PinkPureDominate

/-! Passing a finite collection of translated systems to one common
normal level, retaining control on every coset. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink PointedDomain PurePeriod
open OAI.NumberTheory.Transcendence Groups Analytic Set Filter Topology
open FlagLinePower

variable {m : PointedDomain} {l : m.PureDomainData} {L : FlagLine l.directStage}
    {K N : m.Level} {I : Type} [Finite I] {U : I → Set m.dom}

theorem LocalControl.common (K : m.Level) (c : ∀ i, LocalControl L N (U i)) :
    ∃ J : m.Level, J.val ≤ K.val ∧
      (∀ a ∈ m.deck K, ∀ b ∈ m.deck J, a*b*a⁻¹ ∈ m.deck J) ∧
      ∀ i x, Controlled L (m.deck J) x (U i) := by
  unfold LocalControl at c
  choose S q e using c
  let g (z : Σ i, ↥(S i)) := z.2.val
  obtain ⟨C,-,-,t⟩ := slash_level m N g (fun z => q _ _ z.2.property)
  obtain ⟨J,-,jk,jc,s⟩ := shrink_normal (D := m.D) K C
  refine ⟨J,jk,?_,fun i => e i J (fun a ha k h => t ⟨i,⟨a,ha⟩⟩ k (Gamma_mono (m := m) jc h))⟩
  intro a ha b hb
  obtain ⟨_,x,y⟩ := (mem_Gamma a.val).mp ha
  obtain ⟨_,v,w⟩ := (mem_Gamma b.val).mp hb
  let t : m.P.pts ℚ := ⟨a.val,x⟩
  let z : m.P.pts ℚ := ⟨b.val,v⟩
  refine (mem_Gamma _).mpr ⟨(a*b*a⁻¹).property,(t*z*t⁻¹).property,?_⟩
  have r := s (⟨m.P.diag t,y⟩⁻¹) (m.P.diag z) w
  change m.P.diag (t*z*t⁻¹) ∈ J.val
  rw [map_mul,map_mul,map_inv]
  simpa only [Subgroup.coe_inv,inv_inv] using r

set_option maxHeartbeats 700000 in
theorem LocalControl.global (c : ∀ i, LocalControl L N (U i))
    (cov : ∀ y : m.dom, ∃ i, ∃ g ∈ m.deck K, g • y ∈ U i)
    (p : Peak L) (w : m.IntegralNeat K) :
    ∃ J : m.Level, J.val ≤ K.val ∧ ∀ x, ∃ n, BoundaryAt (high L n) (m.deck J) x := by
  classical
  obtain ⟨J,j,n,b⟩ := LocalControl.common K c
  have s := pure_summable l (w.mono j)
  have := m.manifold
  have v : VLe (m.deck K) (m.deck J) := ((m.peak_arithmetic K).commensurable.vle.trans
    (m.peak_arithmetic J).commensurable.vle').comap m.moves.subtype
  have := v.finite
  let R := m.deck K ⧸ (m.deck J).subgroupOf (m.deck K)
  let a (r : R) := r.out.val
  let W (z : I × R) := (fun y => a z.2 • y) ⁻¹' U z.1
  letI := Fintype.ofFinite I
  letI := Fintype.ofFinite R
  refine ⟨J,j,fun x => ?_⟩
  have t (z : I × R) : Controlled L (m.deck J) x (W z) := by
    refine (b z.1 (a z.2 • x)).shift (n _ z.2.out.property) ?_
    simpa only [inv_inv] using n (a z.2)⁻¹ (inv_mem z.2.out.property)
  apply (Controlled.finite p s (D := W) Finset.univ (fun z _ => t z)).boundary
  intro y
  obtain ⟨i,g,hg,u⟩ := cov y
  let r : R := (⟨g,hg⟩ : m.deck K)
  have h : (a r)⁻¹ * g ∈ m.deck J :=
    show r.out⁻¹ * ⟨g,hg⟩ ∈ (m.deck J).subgroupOf (m.deck K) from QuotientGroup.eq.mp r.out_eq
  refine ⟨_,h,mem_iUnion₂.mpr ⟨(i,r),Finset.mem_univ _,?_⟩⟩
  change a r • ((a r)⁻¹ * g) • y ∈ U i
  rwa [← mul_smul,mul_inv_cancel_left]

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.LocalControl.common
#print axioms JSP1045.PinkBridge.LocalControl.global
