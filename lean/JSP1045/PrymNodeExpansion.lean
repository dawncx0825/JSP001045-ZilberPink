import JSP1045.PrymNodeCoordinates
import JSP1045.PrymNodeLeading

/-! Simultaneously expand the algebraic numerator and the central
logarithmic form. On the zero window no hypothesis on the boundary
is needed, since the ordinary to logarithmic map is injective. -/
noncomputable section
set_option maxHeartbeats 280000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Scheme Filter Topology
open OAI.NumberTheory.Transcendence LogFam LogSch
variable {K : Type} [Field K] {P : SNC K}
    {ι : Type} [Finite ι] {x : P.bar.X} {L : P.bar.X.Line}
    {v w s a d : P.bar.X.Raw} {b : ι → P.bar.X.Raw}
    {A H : (omega P.bar).Raw} {B : ι → (omega P.bar).Raw} {l : (logOmega P).Raw}

structure Expansion (P : SNC K) (v : P.bar.X.Raw) (A H : (omega P.bar).Raw)
    (B : ι → (omega P.bar).Raw) (s a d : P.bar.X.Raw) (b : ι → P.bar.X.Raw)
    (x : P.bar.X) : Prop where
  param : P.bar.X.RegAt x s
  leading : P.bar.X.RegAt x a
  first : P.bar.X.RegAt x d
  second : ∀ i, P.bar.X.RegAt x (b i)
  chart : P.bar.π.Chart x (fun _ : Unit => s x)
  basis : ∀ᶠ u in 𝓝 x, InBasis P.bar v s A a u ∧ InBasis P.bar v s H d u ∧
    ∀ i, InBasis P.bar v s (B i) (b i) u

theorem expansion_at (hv : (L⁻¹).RegAt x v) (sm : P.bar.π.SmoothAt x)
    (dim : P.bar.π.rdim x = 1) (ha : (omega P.bar).TwRegAt L x A)
    (hh : (omega P.bar).TwRegAt L x H) (hb : ∀ i, (omega P.bar).TwRegAt L x (B i)) :
    ∃ s a d b, Expansion P v A H B s a d b x := by
  obtain ⟨s,a,d,b,hs,ra,rd,rb,ne⟩ := common_chart hv sm dim ha hh hb
  exact ⟨s,a,d,b,hs,ra,rd,rb,ne.self_of_nhds.1,ne.mono fun _ h => h.2⟩

variable [DivisorFacts]

theorem Expansion.zero (p : Expansion P v A H B s a d b x)
    (e : poleMap P x (A x) = 0) : ∀ᶠ z in 𝓝 x, a z = 0 := by
  have inj := (pole_clear P x 0 (fun _ => Submodule.zero_mem _)).1
  have z : A x = 0 := inj (e.trans (map_zero _).symm)
  have basis := p.basis.self_of_nhds.1
  have n : a x = 0 := by
    apply coord_unique (X := P.bar) p.chart
    unfold InBasis at basis
    rw [← basis,z,smul_zero,zero_smul]
  exact p.leading.eventuallyEq (P.bar.X.regAt_zero x) n

theorem Expansion.retain (p : Expansion P v A H B s a d b x)
    (hx : x ∈ Set.range P.j.hom) (e : poleMap P x (A x) = w x • l x)
    (hv : (L⁻¹).RegAt x v) (hw : L.RegAt x w) (hl : (logOmega P).RegAt x l) :
    ∃ r : P.bar.X.Raw, P.bar.X.RegAt x r ∧ ∀ᶠ z in 𝓝 x,
      a z = v z * w z * r z ∧ l z = r z • (P.family.diff.stalk z).dx (s z) := by
  apply p.basis.self_of_nhds.1.retained_near hx p.chart e p.param p.leading _ hl
  apply LineBundle.RegAt.scheme
  simpa using hv.mul hw

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.Expansion.zero
#print axioms JSP1045.Prym.Graph.Expansion.retain
