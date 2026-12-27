import JSP1045.PrymFilBothEnds
import JSP1045.PrymFilNodeLimit
import JSP1045.PrymFilOpenCriterion
import JSP1045.PrymLoopRetained
import JSP1045.PrymFilAxisTests
import JSP1045.PrymGraphCountAt



/-! Lift the deletion kernel in a single marking on a positive radius. -/
noncomputable section
set_option linter.unusedSectionVars false
set_option quotPrecheck false
set_option maxHeartbeats 490000
namespace JSP1045.Prym.NodeOrbit.Family.Landing
open Matrix Module Filter _root_.Topology
open AlgebraicGeometry CategoryTheory Scheme SFT Function Set
open OAI.NumberTheory.Transcendence Cell Betti PeriodBounds.MarkedSystems
open Central OpenBundle MarkedSmoothing Near
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection

variable {K : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} {F : Family (K := K) M}
    {D : F.CompleteSplit} {E : F.Split}
    {L T : Hall} {Y : SNC L.A} {ι : Type} {y : ι → (base (Sp L.A) ⟶ Y.U)}
    {n : ℕ} {Z : MarkedSmoothing Y y n} {A : WholeCover Z.W Z.u Z.C}
    {o : Hom T Z.C.Y.H} {q : Pass T F.a.J}
    {D' : Z.CompactSplit} {B : A.Face Z.m.transverse.sr D' o.ψ}
    {k : Cart (Sp.map q.ψ) B.Z F.Z.bar}
    {c : Common k D F.m.transverse.sr B.E (Z.m.transverse.sr.pull B.b.hom)}
    (R : F.Landing D E Z A o q B k c)
    {x : T.Pt} {ax : Z.TimeAxis} (center : ax.y.val = Z.C.Y.H.seat (o.pt x))


variable [Current] [StiffGeometry]
    {m l r : Type} [Fintype m] [DecidableEq m] [Fintype l] [DecidableEq l] [Fintype r]
    {E₀ : Z.Split} {f₀ : C(T.Pt,(Sp Z.B.A).pt ℂ)}
    {H : ArithmeticSystem 2 Z.C.star.U.H m}
    (v : SFT.Cart (Sp.map Z.C.star.loc.ψ) Z.cov.curve A.curve)
    (hv : v.Comm v Z.cov.flip A.flip)
    (M₀ : AntiMarking Z.cov.curve Z.cov.flip H)
    (U : R.face.Probe E₀ f₀ x)
    (θ : (l → ℚ) ≃ₗ[ℚ] (Cell.pair (glue (X := F.Z.U) E F.regular)).HB (F.targetMap q x) ℚ 1)
    (D₀ : Matrix m r ℚ) (bij : Function.Bijective D₀.mulVec)
    (dim : ∀ z, X.U.π.rdim z = 1)
    (d : ∀ z, Y.U.π.rdim z = 1) (pc : PathConnectedSpace (Y.U.pt (L.seat (L.loc L.zero))))
    {zero : o.ψ Z.C.t = 0} (b : AtRay Z.C o zero x)

local notation "ρ" => algebraMap ℚ ℚ_[2]

local notation "target" => F.targetMap q x
local notation "marked" => overQ (OpenFace.coords v M₀ θ D₀ b R.face E₀ f₀)
local notation "sc" => U.full.axis.a
local notation "test" => fun ε : ℝ => U.frame v hv M₀ D₀ b (ε^2)
local notation "𝓕" => 𝓝[>] (0:ℝ)

variable [DecidableEq r]
variable (pc₀ : PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero))))
    (P : Matrix r r ℚ)
    (hi : D₀.map ρ * (1 + P.map ρ) = (H.tr _ _ b.inertia).val * D₀.map ρ)

open Near.Vary WholeCover
local notation "η" => algebraMap ℚ ℂ
local notation "LP" => Near.Vary.Loop A.totalTime A.curve.π.pt
local notation "idx" => Central.TestIndex D F.m.transverse.sr target
local notation "fc" => R.full U.full.center
variable {J : Hall} {W : SchFT J.A} {j : W ⟶ W} {H₁ : ArithmeticSystem 2 J r}
    (M₁ : AntiMarking W j H₁) (p : Pass J Z.C.star.U.H)
    (a : Cart (Sp.map p.ψ) W Z.cov.curve)
    {s₀ : J.Mark} (co : ∀ w, M₀.pulledCoord p a s₀ (D₀ *ᵥ w) = (M₁.coord s₀ w).val)
    [Smooth W.π] [IsProjective W.π] (hd : a.Comm a j Z.cov.flip)
    (y₁ : ℝ → J.Mark) (ca : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), ContinuousAt y₁ ε)
    {Q : ℂ × unitInterval → (Sp Z.C.Y.A).pt ℂ}
    (paths : U.Paths (B := H) b p y₁ Q)
    (origin : ∀ᶠ t in 𝓝 (0:ℂ), Q (t,0) = (U.full.axis.a.j t).val)
    (mot : Motion (Near.time Z.C) Q U.full.axis.y.val)
    (kit : LoopKit A.totalTime A.curve.π.pt Q A.totalFlip (A.centralNodesSet Q))
    {V₁ V₂ : Set (A.curve.X.pt ℂ)} (o₁ : IsOpen V₁) (o₂ : IsOpen V₂)
    (all : A.centralNodesSet Q ⊆ V₁ ∪ V₂)
    (lifts : ∀ i : Central.TestIndex D F.m.transverse.sr (F.targetMap q x), ∃ G : Near.Vary.Loop A.totalTime A.curve.π.pt Q,
      (G.Located kit V₁ V₂ ∨ G.Located kit V₂ V₁) ∧
      A.Traces U.full.axis.a origin D F.m.transverse.sr (F.targetMap q x) (R.full U.full.center) i G)
    [PathConnectedSpace (F.Z.bar.pt (F.targetMap q x))] [Nonempty ((nodes (X := F.Z.bar) D F.m.transverse.sr).pt (F.targetMap q x))]
local notation "edge" => fun G => M₁.OnEdge (a.comp v) G y₁


local notation "nodes₀" => (nodes (X := F.Z.bar) D F.m.transverse.sr).pt target
local notation "nodes₁" => (nodes (X := F.Z.U) E F.regular).pt target

include U hv M₀ bij d dim pc pc₀ θ hi in
theorem node_count_le : Nat.card nodes₀ ≤ Fintype.card r + 1 := by
  have := A.separated
  have ex := (A.nodal sc (Z.bar_dim d)).range_eq_ker (A.exchange_chart sc (Z.bar_dim d))
    (Z.two_at A sc d pc U.full.center) U.hv
  obtain ⟨ε,e₁,J₀,φ,_⟩ := ((tendsto_sq_pos.eventually ex).and
    (R.available_frames v hv M₀ U θ D₀ bij d b P hi)).exists
  have inj := (specialize_equiv D F.m.transverse.sr target fc (A.exchange_proj sc)
    (R.full_deck U.full.center) J₀ (e₁ J₀.S J₀.spec J₀.T J₀.tr)).1
  let w := LinearMap.ker (forgetB target ℚ 1 (glue D F.m.transverse.sr))
  let ι := φ.symm.toLinearMap.comp ((specializeMinus D F.m.transverse.sr target fc
    (A.exchange_proj sc) (R.full_deck U.full.center) J₀).comp w.subtype)
  have mono : Function.Injective ι := φ.symm.injective.comp (inj.comp w.subtype_injective)
  have bound := LinearMap.finrank_le_finrank_of_injective mono
  rw [finrank_pi] at bound
  have ne : Nonempty ((nodes (X := F.Z.bar) D F.m.transverse.sr).pt (F.a.J.seat (q.pt x))) :=
    inferInstanceAs (Nonempty nodes₀)
  exact (F.count_full D dim pc₀ (q.pt x)).symm.le.trans (Nat.add_le_add_right bound 1)

set_option maxHeartbeats 860000 in
include bij d hi θ in
theorem complete_frames : ∀ᶠ ε : ℝ in 𝓕, ∃ J φ, (test) ε J φ ∧
    (∀ w, φ (P *ᵥ w) = J.logMinus (A.exchange_proj sc) (φ w)) ∧
    ∀ t w, (marked) t w ↔ J.Rel (φ t).val (moved E F.regular target U.g (θ w)) := by
  refine (tendsto_sq_pos.eventually
    ((U.probe_log v hv M₀ θ D₀ bij d b P hi).and
      (U.gain.and (U.full.available d zero)))).mono ?_
  intro ε ok
  let J := Classical.choice ok.2.1
  let a := ok.2.2.choose
  let ha := ok.2.2.choose_spec
  let cr := ok.1 J a ha
  exact ⟨J,cr.choose_spec.2.choose,⟨a,ha,cr.choose,cr.choose_spec.1,cr.choose_spec.2.choose_spec.1⟩,
    cr.choose_spec.2.choose_spec.2⟩

include bij d hi in
lemma vanishing_frames (u : r → ℚ) (zero₀ : (marked) u 0) :
    ∀ᶠ ε : ℝ in 𝓕, ∃ J φ, (test) ε J φ ∧
      (∀ w, φ (P *ᵥ w) = J.logMinus (A.exchange_proj sc) (φ w)) ∧ J.Rel (φ u).val 0 := by
  filter_upwards [R.complete_frames v hv M₀ U θ D₀ bij d b P hi] with ε data
  obtain ⟨J,φ,fr,lg,h⟩ := data
  have rel := (h u 0).mp zero₀
  rw [map_zero,map_zero] at rel
  exact ⟨J,φ,fr,lg,rel⟩

include hv co hd paths ca d pc origin lifts dim pc₀ bij hi in
theorem actual_deleted {α : Type} (β : α → nodes₀ → ℂ)
    (gen : ∀ χ : nodes₀ → ℚ, (∀ (z : nodes₀) (w : nodes₁),
      (glue D F.m.transverse.sr).an target z =
        F.Z.j.an target ((glue E F.regular).an target w) → χ z = 0) →
      η ∘ χ ∈ Submodule.span ℂ (range β))
    (nil : P * P = 0) (f : α → ℝ → r → ℂ)
    (point : ∀ (i : idx) (G : LP Q),
      (G.Located kit V₁ V₂ ∨ G.Located kit V₂ V₁) →
      A.Traces sc origin D F.m.transverse.sr target fc i G →
      ∀ t h, M₁.AlongLoop (a.comp v) G y₁ (f t) h →
        Tendsto h 𝓕 (𝓝 (4 * (β t i.2.1 - β t i.1))))
    (z : α → r → ℂ)
    (lim : ∀ t, Tendsto (fun ε => f t ε + Bank.radial (ε^2) • (P.map η *ᵥ f t ε)) 𝓕 (𝓝 (z t)))
    (mer : ∀ t i, ∃ h : ℂ → ℂ, MeromorphicAt h 0 ∧ ∀ᶠ ε : ℝ in 𝓕,
      (P.map η *ᵥ f t ε) i = h ((ε:ℂ)^2))
    (u : r → ℚ) (ker : (marked) u 0) :
    η ∘ u ∈ Submodule.span ℂ (range z) := by
  letI := F.full_discrete D dim target
  have := A.separated
  have := HallTile.snc_connected X pc₀ (F.a.proj.pt (q.pt x))
  let e := F.b.U.ptHomeo (F.a.proj.toHom.seat (q.pt x))
  have : PathConnectedSpace (F.Z.U.pt target) := e.symm.surjective.pathConnectedSpace e.symm.continuous
  have pair := R.paired_loops v hv M₀ U D₀ d b M₁ p a co hd y₁ ca paths
  have av := R.vanishing_frames v hv M₀ U θ D₀ bij d b P hi u ker
  refine deleted_span D F.m.transverse.sr F.Z.j E (j := R.j) R.co target fc U.g
    (R.opens U.full.center) (A.exchange_proj sc) (R.full_deck U.full.center)
    (compact_dim F.Z (Star.face_dim (F := F) dim)) (A.nodal sc (Z.bar_dim d))
    (Z.invol_section A sc) (A.exchange_chart sc (Z.bar_dim d)) (Z.two_at A sc d pc U.full.center)
    U.hv U.A P nil (test) u av z β gen ?_
  intro i
  obtain ⟨G,r,l,ok,tr,m,h,j⟩ := A.traced_rows sc origin kit D F.m.transverse.sr target fc
    lifts (edge) U.A (test) pair i
  refine ⟨r,l,h,j,fun t => ?_⟩
  have sq : P.map η * P.map η = 0 := by
    rw [← Matrix.map_mul,nil,Matrix.map_zero _ (map_zero _)]
  exact JSP1045.Prym.Graph.row_limit (P.map η) (f t) (z t) (η ∘ r) _ sq
    (point i G ok tr t _ (m.alongLoop (f t))) (lim t) (mer t) JSP1045.Prym.Graph.squared_time

end JSP1045.Prym.NodeOrbit.Family.Landing
#print axioms JSP1045.Prym.NodeOrbit.Family.Landing.node_count_le
#print axioms JSP1045.Prym.NodeOrbit.Family.Landing.actual_deleted
end




/-! Read the relative comparison by two types of tests in the open window. -/
noncomputable section
set_option linter.unusedSectionVars false
set_option quotPrecheck false
set_option maxHeartbeats 470000
namespace JSP1045.Prym.NodeOrbit.Family.Landing
open Matrix Module Filter _root_.Topology
open AlgebraicGeometry CategoryTheory Scheme SFT Function Set
open OAI.NumberTheory.Transcendence Cell Betti PeriodBounds.MarkedSystems
open Central OpenBundle MarkedSmoothing Near
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection

variable {K : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} {F : Family (K := K) M}
    {D : F.CompleteSplit} {E : F.Split}
    {L T : Hall} {Y : SNC L.A} {ι : Type} {y : ι → (base (Sp L.A) ⟶ Y.U)}
    {n : ℕ} {Z : MarkedSmoothing Y y n} {A : WholeCover Z.W Z.u Z.C}
    {o : Hom T Z.C.Y.H} {q : Pass T F.a.J}
    {D' : Z.CompactSplit} {B : A.Face Z.m.transverse.sr D' o.ψ}
    {k : Cart (Sp.map q.ψ) B.Z F.Z.bar}
    {c : Common k D F.m.transverse.sr B.E (Z.m.transverse.sr.pull B.b.hom)}
    (R : F.Landing D E Z A o q B k c)
    {x : T.Pt} {ax : Z.TimeAxis} (center : ax.y.val = Z.C.Y.H.seat (o.pt x))


variable [Current] [StiffGeometry]
    {m l r : Type} [Fintype m] [DecidableEq m] [Fintype l] [DecidableEq l] [Fintype r]
    {E₀ : Z.Split} {f₀ : C(T.Pt,(Sp Z.B.A).pt ℂ)}
    {H : ArithmeticSystem 2 Z.C.star.U.H m}
    (v : SFT.Cart (Sp.map Z.C.star.loc.ψ) Z.cov.curve A.curve)
    (hv : v.Comm v Z.cov.flip A.flip)
    (M₀ : AntiMarking Z.cov.curve Z.cov.flip H)
    (U : R.face.Probe E₀ f₀ x)
    (θ : (l → ℚ) ≃ₗ[ℚ] (Cell.pair (glue (X := F.Z.U) E F.regular)).HB (F.targetMap q x) ℚ 1)
    (D₀ : Matrix m r ℚ) (bij : Function.Bijective D₀.mulVec)
    (dim : ∀ z, X.U.π.rdim z = 1)
    (d : ∀ z, Y.U.π.rdim z = 1) (pc : PathConnectedSpace (Y.U.pt (L.seat (L.loc L.zero))))
    {zero : o.ψ Z.C.t = 0} (b : AtRay Z.C o zero x)

local notation "ρ" => algebraMap ℚ ℚ_[2]

local notation "target" => F.targetMap q x
local notation "marked" => overQ (OpenFace.coords v M₀ θ D₀ b R.face E₀ f₀)
local notation "sc" => U.full.axis.a
local notation "test" => fun ε : ℝ => U.frame v hv M₀ D₀ b (ε^2)
local notation "𝓕" => 𝓝[>] (0:ℝ)

variable [DecidableEq r]
variable (pc₀ : PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero))))
    (P : Matrix r r ℚ)
    (hi : D₀.map ρ * (1 + P.map ρ) = (H.tr _ _ b.inertia).val * D₀.map ρ)

open Near.Vary WholeCover
local notation "η" => algebraMap ℚ ℂ
local notation "LP" => Near.Vary.Loop A.totalTime A.curve.π.pt
local notation "idx" => Central.TestIndex D F.m.transverse.sr target
local notation "fc" => R.full U.full.center
variable {J : Hall} {W : SchFT J.A} {j : W ⟶ W} {H₁ : ArithmeticSystem 2 J r}
    (M₁ : AntiMarking W j H₁) (p : Pass J Z.C.star.U.H)
    (a : Cart (Sp.map p.ψ) W Z.cov.curve)
    {s₀ : J.Mark} (co : ∀ w, M₀.pulledCoord p a s₀ (D₀ *ᵥ w) = (M₁.coord s₀ w).val)
    [Smooth W.π] [IsProjective W.π] (hd : a.Comm a j Z.cov.flip)
    (y₁ : ℝ → J.Mark) (ca : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), ContinuousAt y₁ ε)
    {Q : ℂ × unitInterval → (Sp Z.C.Y.A).pt ℂ}
    (paths : U.Paths (B := H) b p y₁ Q)
    (origin : ∀ᶠ t in 𝓝 (0:ℂ), Q (t,0) = (U.full.axis.a.j t).val)
    (mot : Motion (Near.time Z.C) Q U.full.axis.y.val)
    (kit : LoopKit A.totalTime A.curve.π.pt Q A.totalFlip (A.centralNodesSet Q))
    {V₁ V₂ : Set (A.curve.X.pt ℂ)} (o₁ : IsOpen V₁) (o₂ : IsOpen V₂)
open OAI.NumberTheory.Transcendence.Analytic
local notation "edge" => fun G => M₁.OnEdge (a.comp v) G y₁
local notation "openIdx" => TestIndex E F.regular target
local notation "ret" => (A.singular sc \ R.face.deleted x U.full.axis : Set (A.disk sc))
local notation "sheet₀" => sheet D F.m.transverse.sr target (R.movingCenter U.full.center origin)
local notation "ctr" => ((R.movingCenter U.full.center origin) ∘ (R.j.an target))

variable (stable : ∀ t ∈ V₁, A.totalFlip t ∈ V₁)
    (runs : ∀ i, (sheet D F.m.transverse.sr (F.targetMap q x)
        (R.movingCenter U.full.center origin) i).val ∈ V₁ ↔
      i ∈ range (F.Z.j.an (F.targetMap q x)))
    [CManifold (F.Z.U.pt (F.targetMap q x))]
    [PathConnectedSpace (F.Z.U.pt (F.targetMap q x))]
    [Nonempty ((nodes (X := F.Z.U) E F.regular).pt (F.targetMap q x))]
    [CompactSpace (F.Z.bar.pt (F.targetMap q x))]

include origin in
lemma above_view (z : (F.openTotal E).pt target) :
    A.above sc (U.g z).val = ((ctr) z).val :=
  congrArg (A.above sc) (R.opens U.full.center z)

include stable runs in
lemma in_window (i : ret) : A.above sc i.val ∈ V₁ := by
  obtain ⟨z,hz⟩ := U.g.surjective ⟨i.val,i.prop.1.1,i.prop.2⟩
  have h : (U.g z).val = i.val := congrArg Subtype.val hz
  rw [← h,R.above_view U origin]
  rcases sheet_at E F.regular z with ⟨w,rfl⟩ | ⟨w,rfl⟩
  · rw [R.open_right U.full.center origin w]
    exact (runs _).2 (mem_range_self w)
  · rw [R.open_left U.full.center origin w]
    exact stable _ ((runs _).2 (mem_range_self w))

include stable runs o₁ mot in
lemma open_traces (i : openIdx) :
    ∃ G : LP Q, G.Located kit V₁ V₁ ∧ A.OpenTrace sc E F.regular target U.g i G := by
  have mv : Motion (Near.time Z.C) Q (Q (0,0)) := (mot.center 0).symm ▸ mot
  obtain ⟨G,h,f,e,h₁,h₂⟩ :=
    R.lift_retained U.full.center origin runs mv kit o₁ stable i
  exact ⟨G,h,f,fun z => (R.above_view U origin _).trans
    (congrArg Subtype.val (e z)),h₁,h₂⟩

variable [PathConnectedSpace (F.Z.bar.pt (F.targetMap q x))]
    [Nonempty ((nodes (X := F.Z.bar) D F.m.transverse.sr).pt (F.targetMap q x))]
include hv stable runs co hd paths ca d o₁ mot bij hi in
theorem open_rows :
    ∃ (a₀ : ret → r → ℚ) (r₀ : openIdx → r → ℚ) (β : openIdx → l → ℚ),
      (∀ x₀ w, (marked) x₀ w ↔ (∀ i, a₀ i ⬝ᵥ x₀ = 0) ∧ ∀ i, r₀ i ⬝ᵥ x₀ = β i ⬝ᵥ w) ∧
      (∀ i, ∃ G : LP Q, G.Located kit V₁ V₁ ∧ (edge) G (a₀ i) ∧
        ∀ z, (G.central z).val = A.above sc i.val) ∧
      (∀ i, ∃ G : LP Q, G.Located kit V₁ V₁ ∧ (edge) G (r₀ i) ∧
        A.OpenTrace sc E F.regular target U.g i G) ∧
      ∀ i w, β i ⬝ᵥ w = 2 * relValue ((glue E F.regular).an target) i.2.2
        (pairB target ℚ 1 (glue E F.regular) (θ w)) := by
  have := A.separated
  have av := R.available_frames v hv M₀ U θ D₀ bij d b P hi
  have pair := R.paired_loops v hv M₀ U D₀ d b M₁ p a co hd y₁ ca paths
  exact A.open_criterion sc origin mot kit o₁ E F.regular target U.g U.deck θ
    (edge) U.A (test) pair (A.nodal sc (Z.bar_dim d)) (A.exchange_chart sc (Z.bar_dim d))
    (Z.invol_section A sc) U.hv marked av (R.in_window U origin stable runs)
    (R.open_traces U origin mot kit o₁ stable runs)

end JSP1045.Prym.NodeOrbit.Family.Landing
#print axioms JSP1045.Prym.NodeOrbit.Family.Landing.open_rows
end





/-! Use compact and open periods in the same logarithmic coordinates. -/
noncomputable section
set_option linter.unusedSectionVars false
set_option quotPrecheck false
set_option maxHeartbeats 490000
namespace JSP1045.Prym.NodeOrbit.Family.Landing
open Matrix Module Filter _root_.Topology
open AlgebraicGeometry CategoryTheory Scheme SFT Function Set
open OAI.NumberTheory.Transcendence Cell Betti PeriodBounds.MarkedSystems
open Central OpenBundle MarkedSmoothing Near
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection

variable {K : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} {F : Family (K := K) M}
    {D : F.CompleteSplit} {E : F.Split}
    {L T : Hall} {Y : SNC L.A} {ι : Type} {y : ι → (base (Sp L.A) ⟶ Y.U)}
    {n : ℕ} {Z : MarkedSmoothing Y y n} {A : WholeCover Z.W Z.u Z.C}
    {o : Hom T Z.C.Y.H} {q : Pass T F.a.J}
    {D' : Z.CompactSplit} {B : A.Face Z.m.transverse.sr D' o.ψ}
    {k : Cart (Sp.map q.ψ) B.Z F.Z.bar}
    {c : Common k D F.m.transverse.sr B.E (Z.m.transverse.sr.pull B.b.hom)}
    (R : F.Landing D E Z A o q B k c)
    {x : T.Pt} {ax : Z.TimeAxis} (center : ax.y.val = Z.C.Y.H.seat (o.pt x))


variable [Current] [StiffGeometry]
    {m l r : Type} [Fintype m] [DecidableEq m] [Fintype l] [DecidableEq l] [Fintype r]
    {E₀ : Z.Split} {f₀ : C(T.Pt,(Sp Z.B.A).pt ℂ)}
    {H : ArithmeticSystem 2 Z.C.star.U.H m}
    (v : SFT.Cart (Sp.map Z.C.star.loc.ψ) Z.cov.curve A.curve)
    (hv : v.Comm v Z.cov.flip A.flip)
    (M₀ : AntiMarking Z.cov.curve Z.cov.flip H)
    (U : R.face.Probe E₀ f₀ x)
    (θ : (l → ℚ) ≃ₗ[ℚ] (Cell.pair (glue (X := F.Z.U) E F.regular)).HB (F.targetMap q x) ℚ 1)
    (D₀ : Matrix m r ℚ) (bij : Function.Bijective D₀.mulVec)
    (dim : ∀ z, X.U.π.rdim z = 1)
    (d : ∀ z, Y.U.π.rdim z = 1) (pc : PathConnectedSpace (Y.U.pt (L.seat (L.loc L.zero))))
    {zero : o.ψ Z.C.t = 0} (b : AtRay Z.C o zero x)

local notation "ρ" => algebraMap ℚ ℚ_[2]

local notation "target" => F.targetMap q x
local notation "marked" => overQ (OpenFace.coords v M₀ θ D₀ b R.face E₀ f₀)
local notation "sc" => U.full.axis.a
local notation "test" => fun ε : ℝ => U.frame v hv M₀ D₀ b (ε^2)
local notation "𝓕" => 𝓝[>] (0:ℝ)

variable [DecidableEq r]
variable (pc₀ : PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero))))
    (P : Matrix r r ℚ)
    (hi : D₀.map ρ * (1 + P.map ρ) = (H.tr _ _ b.inertia).val * D₀.map ρ)

open Near.Vary WholeCover OAI.NumberTheory.Transcendence.Analytic
local notation "η" => algebraMap ℚ ℂ
local notation "LP" => Near.Vary.Loop A.totalTime A.curve.π.pt
local notation "idx" => Central.TestIndex D F.m.transverse.sr target
local notation "fc" => R.full U.full.center
variable {J : Hall} {W : SchFT J.A} {j : W ⟶ W} {H₁ : ArithmeticSystem 2 J r}
    (M₁ : AntiMarking W j H₁) (p : Pass J Z.C.star.U.H)
    (a : Cart (Sp.map p.ψ) W Z.cov.curve)
    {s₀ : J.Mark} (co : ∀ w, M₀.pulledCoord p a s₀ (D₀ *ᵥ w) = (M₁.coord s₀ w).val)
    [Smooth W.π] [IsProjective W.π] (hd : a.Comm a j Z.cov.flip)
    (y₁ : ℝ → J.Mark) (ca : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), ContinuousAt y₁ ε)
    {Q : ℂ × unitInterval → (Sp Z.C.Y.A).pt ℂ}
    (paths : U.Paths (B := H) b p y₁ Q)
    (origin : ∀ᶠ t in 𝓝 (0:ℂ), Q (t,0) = (U.full.axis.a.j t).val)
    (mot : Motion (Near.time Z.C) Q U.full.axis.y.val)
    (kit : LoopKit A.totalTime A.curve.π.pt Q A.totalFlip (A.centralNodesSet Q))
    {V₁ V₂ : Set (A.curve.X.pt ℂ)} (o₁ : IsOpen V₁) (o₂ : IsOpen V₂)
    (all : A.centralNodesSet Q ⊆ V₁ ∪ V₂)
    (lifts : ∀ i : Central.TestIndex D F.m.transverse.sr (F.targetMap q x), ∃ G : Near.Vary.Loop A.totalTime A.curve.π.pt Q,
      (G.Located kit V₁ V₂ ∨ G.Located kit V₂ V₁) ∧
      A.Traces U.full.axis.a origin D F.m.transverse.sr (F.targetMap q x) (R.full U.full.center) i G)
    [PathConnectedSpace (F.Z.bar.pt (F.targetMap q x))] [Nonempty ((nodes (X := F.Z.bar) D F.m.transverse.sr).pt (F.targetMap q x))]
local notation "edge" => fun G => M₁.OnEdge (a.comp v) G y₁


local notation "nodes₀" => (nodes (X := F.Z.bar) D F.m.transverse.sr).pt target
local notation "nodes₁" => (nodes (X := F.Z.U) E F.regular).pt target

variable (stable : ∀ t ∈ V₁, A.totalFlip t ∈ V₁)
    (runs : ∀ i, (sheet D F.m.transverse.sr (F.targetMap q x)
        (R.movingCenter U.full.center origin) i).val ∈ V₁ ↔
      i ∈ range (F.Z.j.an (F.targetMap q x)))
    [CManifold (F.Z.U.pt (F.targetMap q x))]
    [PathConnectedSpace (F.Z.U.pt (F.targetMap q x))]
    [Nonempty ((nodes (X := F.Z.U) E F.regular).pt (F.targetMap q x))]
    [CompactSpace (F.Z.bar.pt (F.targetMap q x))]

include hv co hd paths ca d pc origin mot lifts dim pc₀ bij hi stable runs o₁ o₂ all in
theorem row_data {α : Type} (nil : P * P = 0) (f : α → ℝ → r → ℂ)
    (w : α → l → ℂ) (unit : ℝ → r → ℂ)
    (meas : R.Readings U θ M₁ (a.comp v) y₁ origin kit V₁ V₂ f w unit) :
    Graph.RowData P (marked) (fun y => forgetB _ ℚ 1 (glue E F.regular) (θ y) = 0) f w unit := by
  have slow := R.actual_slow v hv M₀ U θ D₀ bij d pc b P hi M₁ p a co hd y₁ ca paths
    origin mot kit o₁ o₂ all lifts
  refine ⟨fun t => slow _ (meas.1 t),slow _ meas.2.2.2.1,?_,?_,?_⟩
  · intro z res
    obtain ⟨χ,x₁,x₂,diff,point⟩ := meas.2.2.2.2
    have neq (i j) (u : (glue D F.m.transverse.sr).an target i =
        F.Z.j.an _ ((glue E F.regular).an _ x₁))
        (m : (glue D F.m.transverse.sr).an target j =
        F.Z.j.an _ ((glue E F.regular).an _ x₂)) : 2 * χ j ≠ 2 * χ i :=
      fun h => diff i j u m (mul_left_cancel₀ (by norm_num : (2:ℚ) ≠ 0) h)
    refine R.actual_unit v hv M₀ U θ D₀ bij dim d pc b pc₀ P hi M₁ p a co hd y₁ ca paths
      origin kit lifts (fun i => 2 * χ i) (x₁ := x₁) (x₂ := x₂) neq nil unit ?_ z res.tend res.mer
    intro i G ok tr h rh
    rw [show η (2 * (2 * χ i.2.1 - 2 * χ i.1)) =
        4 * ((η ∘ χ) i.2.1 - (η ∘ χ) i.1) by
      simp only [Function.comp_apply,map_mul,map_sub,map_ofNat]
      ring]
    exact point i G ok tr h rh
  · intro k inst q₁ q₂ inj cols t z res
    obtain ⟨s,r,b,eq,cs,cr,cb⟩ := R.open_rows v hv M₀ U θ D₀ bij d b P hi M₁ p a co hd y₁
      ca paths origin mot kit o₁ stable runs
    refine res.read nil s r b (w t) ?_ ?_ q₁ q₂ inj
      (fun x y sx rx => (cols x y).mp ((eq x y).mpr ⟨sx,rx⟩))
    · intro i
      obtain ⟨G,l,h,ev⟩ := cs i
      exact (meas.2.1 t).1 i G l ev _ (h.alongLoop _)
    intro i
    obtain ⟨G,l,h,ev⟩ := cr i
    exact (meas.2.1 t).2 i G l ev _ (cb i) _ (h.alongLoop _)
  intro z res x₀ hx₀
  obtain ⟨δ,m,β,gen,read⟩ := meas.2.2.1
  have sub : Submodule.span ℂ (range (z ∘ m)) ≤ Submodule.span ℂ (range z) :=
    Submodule.span_mono (by rintro _ ⟨i,rfl⟩;exact ⟨m i,rfl⟩)
  apply sub
  exact R.actual_deleted v hv M₀ U θ D₀ bij dim d pc b pc₀ P hi M₁ p a co hd y₁ ca paths
    origin kit lifts β gen nil (f ∘ m) (fun i G ok tr t => read t i G ok tr)
    (z ∘ m) (fun t => (res (m t)).tend) (fun t => (res (m t)).mer) x₀ hx₀

end JSP1045.Prym.NodeOrbit.Family.Landing
#print axioms JSP1045.Prym.NodeOrbit.Family.Landing.row_data
end




/-! The compact lifting and retained lifting in a single marking. -/
noncomputable section
set_option linter.unusedSectionVars false
set_option quotPrecheck false
set_option maxHeartbeats 490000
namespace JSP1045.Prym.NodeOrbit.Family.Landing
open Matrix Module Filter _root_.Topology
open AlgebraicGeometry CategoryTheory Scheme SFT Function Set
open OAI.NumberTheory.Transcendence Cell Betti PeriodBounds.MarkedSystems
open Central OpenBundle MarkedSmoothing Near
open OAI.AlgebraicGeometry.ZilberPink Tangent FlagGeneration.CurveDetection

variable {K : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} {F : Family (K := K) M}
    {D : F.CompleteSplit} {E : F.Split}
    {L T : Hall} {Y : SNC L.A} {ι : Type} {y : ι → (base (Sp L.A) ⟶ Y.U)}
    {n : ℕ} {Z : MarkedSmoothing Y y n} {A : WholeCover Z.W Z.u Z.C}
    {o : Hom T Z.C.Y.H} {q : Pass T F.a.J}
    {D' : Z.CompactSplit} {B : A.Face Z.m.transverse.sr D' o.ψ}
    {k : Cart (Sp.map q.ψ) B.Z F.Z.bar}
    {c : Common k D F.m.transverse.sr B.E (Z.m.transverse.sr.pull B.b.hom)}
    (R : F.Landing D E Z A o q B k c)
    {x : T.Pt} {ax : Z.TimeAxis} (center : ax.y.val = Z.C.Y.H.seat (o.pt x))


variable [Current] [StiffGeometry]
    {m l r : Type} [Fintype m] [DecidableEq m] [Fintype l] [DecidableEq l] [Fintype r]
    {E₀ : Z.Split} {f₀ : C(T.Pt,(Sp Z.B.A).pt ℂ)}
    {H : ArithmeticSystem 2 Z.C.star.U.H m}
    (v : SFT.Cart (Sp.map Z.C.star.loc.ψ) Z.cov.curve A.curve)
    (hv : v.Comm v Z.cov.flip A.flip)
    (M₀ : AntiMarking Z.cov.curve Z.cov.flip H)
    (U : R.face.Probe E₀ f₀ x)
    (θ : (l → ℚ) ≃ₗ[ℚ] (Cell.pair (glue (X := F.Z.U) E F.regular)).HB (F.targetMap q x) ℚ 1)
    (D₀ : Matrix m r ℚ) (bij : Function.Bijective D₀.mulVec)
    (dim : ∀ z, X.U.π.rdim z = 1)
    (d : ∀ z, Y.U.π.rdim z = 1) (pc : PathConnectedSpace (Y.U.pt (L.seat (L.loc L.zero))))
    {zero : o.ψ Z.C.t = 0} (b : AtRay Z.C o zero x)

local notation "ρ" => algebraMap ℚ ℚ_[2]

local notation "target" => F.targetMap q x
local notation "marked" => overQ (OpenFace.coords v M₀ θ D₀ b R.face E₀ f₀)
local notation "sc" => U.full.axis.a
local notation "test" => fun ε : ℝ => U.frame v hv M₀ D₀ b (ε^2)
local notation "𝓕" => 𝓝[>] (0:ℝ)

variable [DecidableEq r]
variable (pc₀ : PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero))))
    (P : Matrix r r ℚ)
    (hi : D₀.map ρ * (1 + P.map ρ) = (H.tr _ _ b.inertia).val * D₀.map ρ)

open Near.Vary WholeCover Jacobi Coefficients OAI.NumberTheory.Transcendence.Analytic
local notation "η" => algebraMap ℚ ℂ
local notation "LP" => Near.Vary.Loop A.totalTime A.curve.π.pt
local notation "idx" => Central.TestIndex D F.m.transverse.sr target
local notation "fc" => R.full U.full.center
variable {J : Hall} {W : SchFT J.A} {j : W ⟶ W} {V : Coeff J r}
    (M₁ : AntiMarking W j V.toArithmeticSystem) (p : Pass J Z.C.star.U.H)
    (a : Cart (Sp.map p.ψ) W Z.cov.curve)
    {s₀ : J.Mark} (co : ∀ w, M₀.pulledCoord p a s₀ (D₀ *ᵥ w) = (M₁.coord s₀ w).val)
    [Smooth W.π] [IsProjective W.π] (hd : a.Comm a j Z.cov.flip)
    (y₁ : ℝ → J.Mark) (ca : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), ContinuousAt y₁ ε)
    {Q : ℂ × unitInterval → (Sp Z.C.Y.A).pt ℂ}
    (paths : U.Paths (B := H) b p y₁ Q)
    (origin : ∀ᶠ t in 𝓝 (0:ℂ), Q (t,0) = (U.full.axis.a.j t).val)
    (mot : Motion (Near.time Z.C) Q U.full.axis.y.val)
    [Nonempty ((nodes (X := F.Z.U) E F.regular).pt (F.targetMap q x))]
    {α : Type} {J₀ : Hall} {M' : Panel 2 J₀ l} {s : J₀.Mark} {tall : Set α}
    {f : α → ℝ → r → ℂ} {unit : ℝ → r → ℂ} {W' : Matrix l α ℂ}

include hv co hd paths ca d pc mot dim pc₀ bij hi in
theorem integrate (nil : P * P = 0)
    (read : R.Integrals U θ M₁ (a.comp v) y₁ origin M' s tall f unit W') :
    Graph.RowData P (marked) (fun y => forgetB _ ℚ 1 (glue E F.regular) (θ y) = 0) f
      (fun u => (M'.P s).val *ᵥ W'.col u) unit := by
  obtain ⟨cm,pcf,compact,cmu,pcu⟩ := F.lifting_fibers pc₀ (q.pt x)
  have : CManifold (F.Z.bar.pt target) := cm
  have : CManifold (F.Z.U.pt target) := cmu
  have : PathConnectedSpace (F.Z.bar.pt target) := pcf
  have : PathConnectedSpace (F.Z.U.pt target) := pcu
  have : CompactSpace (F.Z.bar.pt target) := compact
  have nf := nodes_enlarge D F.m.transverse.sr F.Z.j E (j := R.j) R.co target
  obtain ⟨u₁,u₂,kit,hu,hv',all,runs,readings⟩ := read.windows
  have move : Motion (Near.time Z.C) Q (Q (0,0)) := by rw [mot.center]; exact mot
  have lifts := R.lift_across U.full.center origin move kit hu hv' all
  exact R.row_data v hv M₀ U θ D₀ bij dim d pc b pc₀ P hi M₁ p a co hd y₁ ca paths
    origin mot kit hu.isOpen hv'.isOpen all lifts hu.stable runs nil f _ unit readings

end JSP1045.Prym.NodeOrbit.Family.Landing
#print axioms JSP1045.Prym.NodeOrbit.Family.Landing.integrate
end
