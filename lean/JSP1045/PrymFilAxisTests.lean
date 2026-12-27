import JSP1045.PrymFilCircleRows
import JSP1045.PrymFilOpenCriterion
import JSP1045.PrymNodeAnchoredAxis
import JSP1045.PrymFilBound
import JSP1045.PrymRelayAxial
import JSP1045.PrymLoopLanding
import JSP1045.PrymStarFace
import JSP1045.PrymNearOpenMark



/-! Conditions on scalar integrals of the lifted loops on a pair of windows. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 460000
namespace JSP1045.Prym.AntiMarking
open AlgebraicGeometry CategoryTheory Function SFT Filter _root_.Topology Set Matrix
open OAI.NumberTheory.Transcendence Betti Cell PeriodBounds.MarkedSystems
open scoped unitInterval
local notation "η" => algebraMap ℚ ℂ

variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n]
    {X : SchFT H.A} {j : X ⟶ X} {R : ArithmeticSystem 2 H n}
    {M : AntiMarking X j R}
    {S : Scheme.{0}} {Y : SFT S} {e : Sp H.A ⟶ S} {c : Cart e X Y}
    {p : C(Y.X.pt ℂ,ℂ)} {q : ℂ × I → S.pt ℂ}
    {L : Near.Vary.Loop p Y.π.pt q} {a : ℝ → H.Mark}

abbrev AlongLoop (M : AntiMarking X j R) (c : Cart e X Y)
    (L : Near.Vary.Loop p Y.π.pt q) (a : ℝ → H.Mark) (F : ℝ → n → ℂ) (f : ℝ → ℂ) : Prop :=
  ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ g : ε ∈ Ico 0 L.r,
    ∃ (x : X.pt (H.seat (H.loc (a ε)))) (γ : Path x x),
      (∀ i, c.hom.pt (γ i).val = L.f ((⟨ε,g⟩,1),i)) ∧
      f ε = loopValue γ (singleB _ ℂ 1 X (M.readC (a ε) (F ε)))

theorem OnEdge.alongLoop {l : n → ℚ} (h : M.OnEdge c L a l) (F : ℝ → n → ℂ) :
    M.AlongLoop c L a F (fun ε => (η ∘ l) ⬝ᵥ F ε) := by
  filter_upwards [OnEdge.period M c L a h] with ε k
  obtain ⟨g,x,γ,e,f⟩ := k
  exact ⟨g,x,γ,e,f (F ε)⟩
end JSP1045.Prym.AntiMarking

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


open Near.Vary WholeCover
variable {l r : Type} [Fintype l] [DecidableEq l] [Fintype r] [DecidableEq r]
    {E₀ : Z.Split} {f₀ : C(T.Pt,(Sp Z.B.A).pt ℂ)}
    (U : R.face.Probe E₀ f₀ x)
    (θ : (l → ℚ) ≃ₗ[ℚ] (Cell.pair (glue (X := F.Z.U) E F.regular)).HB (F.targetMap q x) ℚ 1)
    {J : Hall} {W : SchFT J.A} {j : W ⟶ W} {H₁ : ArithmeticSystem 2 J r}
    (M₁ : AntiMarking W j H₁)
    {e : Sp J.A ⟶ Sp Z.C.Y.A} (a₀ : Cart e W A.curve) (y₁ : ℝ → J.Mark)
    {Q : ℂ × unitInterval → (Sp Z.C.Y.A).pt ℂ}
    (origin : ∀ᶠ t in 𝓝 (0:ℂ), Q (t,0) = (U.full.axis.a.j t).val)
    (kit : LoopKit A.totalTime A.curve.π.pt Q A.totalFlip (A.centralNodesSet Q))
    (V₁ V₂ : Set (A.curve.X.pt ℂ))

local notation "target" => F.targetMap q x
local notation "sc" => U.full.axis.a
local notation "𝓕" => 𝓝[>] (0:ℝ)
local notation "η" => algebraMap ℚ ℂ
local notation "LP" => Near.Vary.Loop A.totalTime A.curve.π.pt Q
local notation "idx" => Central.TestIndex D F.m.transverse.sr target
local notation "openIdx" => Central.TestIndex E F.regular target
local notation "fc" => R.full U.full.center
local notation "nodes₀" => (nodes (X := F.Z.bar) D F.m.transverse.sr).pt target
local notation "nodes₁" => (nodes (X := F.Z.U) E F.regular).pt target
local notation "ret" => (A.singular sc \ R.face.deleted x U.full.axis : Set (A.disk sc))

def Controlled (f : ℝ → r → ℂ) : Prop :=
  ∀ G : LP, (G.Located kit V₁ V₂ ∨ G.Located kit V₂ V₁) →
    ∀ h, M₁.AlongLoop a₀ G y₁ f h → Neck.Slow h

def NodeValues (f : ℝ → r → ℂ) (β : nodes₀ → ℂ) : Prop :=
  ∀ (i : idx) (G : LP), (G.Located kit V₁ V₂ ∨ G.Located kit V₂ V₁) →
    A.Traces sc origin D F.m.transverse.sr target fc i G →
    ∀ h, M₁.AlongLoop a₀ G y₁ f h → Tendsto h 𝓕 (𝓝 (4 * (β i.2.1 - β i.1)))

def OpenValues (f : ℝ → r → ℂ) (w : l → ℂ) : Prop :=
  (∀ (i : ret) (G : LP), G.Located kit V₁ V₁ →
    (∀ t, (G.central t).val = A.above sc i.val) →
    ∀ h, M₁.AlongLoop a₀ G y₁ f h → Tendsto h 𝓕 (𝓝 0)) ∧
  ∀ (i : openIdx) (G : LP), G.Located kit V₁ V₁ →
    A.OpenTrace sc E F.regular target U.g i G →
    ∀ b : l → ℚ, (∀ k, b ⬝ᵥ k = 2 * relValue ((glue E F.regular).an target) i.2.2
      (pairB target ℚ 1 (glue E F.regular) (θ k))) →
    ∀ h, M₁.AlongLoop a₀ G y₁ f h → Tendsto h 𝓕 (𝓝 ((η ∘ b) ⬝ᵥ w))

def Readings {α : Type} (f : α → ℝ → r → ℂ) (w : α → l → ℂ)
    (unit : ℝ → r → ℂ) : Prop :=
  (∀ t, Controlled M₁ a₀ y₁ kit V₁ V₂ (f t)) ∧
  (∀ t, R.OpenValues U θ M₁ a₀ y₁ kit V₁ (f t) (w t)) ∧
  (∃ (δ : Type) (k : δ → α) (β : δ → nodes₀ → ℂ),
    (∀ χ : nodes₀ → ℚ, (∀ (z : nodes₀) (w : nodes₁),
      (glue D F.m.transverse.sr).an target z =
        F.Z.j.an target ((glue E F.regular).an target w) → χ z = 0) →
      η ∘ χ ∈ Submodule.span ℂ (range β)) ∧
    ∀ t, R.NodeValues U M₁ a₀ y₁ origin kit V₁ V₂ (f (k t)) (β t)) ∧
  Controlled M₁ a₀ y₁ kit V₁ V₂ unit ∧
  ∃ (χ : nodes₀ → ℚ) (x₁ x₂ : nodes₁),
    (∀ z w, (glue D F.m.transverse.sr).an target z =
        F.Z.j.an target ((glue E F.regular).an target x₁) →
      (glue D F.m.transverse.sr).an target w =
        F.Z.j.an target ((glue E F.regular).an target x₂) → χ w ≠ χ z) ∧
    R.NodeValues U M₁ a₀ y₁ origin kit V₁ V₂ unit (η ∘ χ)

end JSP1045.Prym.NodeOrbit.Family.Landing
end




/-! Coordinate evaluations of the generic model along the second
end of the homotopy of axes. -/
noncomputable section
set_option maxHeartbeats 290000
namespace JSP1045.Prym.FreeBase
open AlgebraicGeometry Filter _root_.Topology Function
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Analytic
open OAI.AlgebraicGeometry.ZilberPink Jacobi Transport AG
open JSP1045.Prym.Graph.Generic

open scoped unitInterval
local notation "𝓕" => 𝓝[>] (0:ℝ)
variable {H S : Hall} {α : Type} [Fintype α] {C : FreeBase (hallChart H) α} [Fintype C.ι]
    {x : C.Y.Pt} {T : Type} [CommRing T] (w : Pass H S)
    (d : T →+* C.Y.A) (q : ℂ × I → (Sp T).pt ℂ) (y : ℝ → C.star.U.H.Mark)
local notation "i" => C.star.loc.ψ.comp (C.x.ψ.comp w.ψ)

structure Calibrated (C : FreeBase (hallChart H) α) [Fintype C.ι] (w : Pass H S)
    (x : C.Y.Pt) (d : T →+* C.Y.A) (q : ℂ × I → (Sp T).pt ℂ) (y : ℝ → C.star.U.H.Mark)
    (φ : FractionRing S.A →+* ℂ)
    (β : ℂ → (Sp (Rx (C.star.loc.ψ.comp (C.x.ψ.comp w.ψ)))).pt ℂ) : Prop where
  field_eq : φ.comp (algebraMap S.A (FractionRing S.A)) = x.toRingHom.comp (C.x.ψ.comp w.ψ)
  end_eq : ∀ᶠ t in 𝓝 (0:ℂ), q (t,1) = Sp.pt ((Disk.axis C.toCurveInduction x t).toRingHom.comp d)
  wet_eq : ∀ᶠ ε : ℝ in 𝓝[>] 0, C.star.loc.pt (C.star.U.H.loc (y ε)) =
    Disk.axis C.toCurveInduction x ((ε:ℂ)^2)
  along : let m := C.star.loc.ψ.comp (C.x.ψ.comp w.ψ)
    ∀ᶠ t in 𝓝[≠] (0:ℂ), HolAt β t ∧
      (Sp.map ((incl m).comp (C.star.loc.ψ.comp d))).pt (β t) = q (t,1) ∧
      (Sp.map (JSP1045.Prym.Graph.Generic.coeff m)).pt (β t) = Sp.pt φ ∧
      (∀ l, (β t).toRingHom (incl m (C.star.loc.ψ (d l))) = (q (t,1)).toRingHom l)
  restrict : let m := C.star.loc.ψ.comp (C.x.ψ.comp w.ψ)
    ∀ᶠ ε : ℝ in 𝓝[>] 0, (β ((ε:ℂ)^2)).toRingHom.comp (incl m) = C.star.U.H.eval (y ε)

variable {w d q y} in
theorem Calibrated.marked {J : Hall} {u : Pass J H} {o : Hom J C.Y.H}
    {s : J.Mark} {φ : FractionRing S.A →+* ℂ} {β : ℂ → (Sp (Rx i)).pt ℂ}
    (h : C.Calibrated w (o.pt (J.loc s)) d q y φ β) (base : C.x.comp o = u.toHom) :
    φ.comp (algebraMap S.A (FractionRing S.A)) = (J.eval s).comp (u.ψ.comp w.ψ) := by
  have eq : o.ψ.comp C.x.ψ = u.ψ := congrArg (fun z : Hom J H => z.ψ) base
  rw [h.field_eq,← eq]
  rfl

lemma marked_injective {J : Hall} {u : Pass J H} (pu : u.Pointed)
    (pw : w.Pointed) (o : Hom J C.Y.H) (base : C.x.comp o = u.toHom)
    (init : Injective S.a.toRingHom) {s : J.Mark} (hs : Injective (J.eval s)) :
    Injective ((o.pt (J.loc s)).toRingHom.comp (C.x.ψ.comp w.ψ)) := by
  have q : S.a.toRingHom = J.a.toRingHom.comp (u.ψ.comp w.ψ) :=
    congrArg (fun z : S.Pt => z.toRingHom) ((pw.comp pu).anchored.symm)
  have h : Injective (u.ψ.comp w.ψ) := by
    rw [q] at init
    exact fun _ _ e => init (congrArg J.a.toRingHom e)
  have eq : o.ψ.comp C.x.ψ = u.ψ := congrArg (fun z : Hom J H => z.ψ) base
  change Injective ((J.eval s).comp ((o.ψ.comp C.x.ψ).comp w.ψ))
  rw [eq]
  exact hs.comp h

end JSP1045.Prym.FreeBase
#print axioms JSP1045.Prym.FreeBase.marked_injective
end




/-! Geometry requested on a single calibrated axis, before choosing any rational graph presentation. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 460000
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


open Near.Vary WholeCover Jacobi Coefficients OAI.NumberTheory.Transcendence.Analytic
variable {l r : Type} [Fintype l] [DecidableEq l] [Fintype r] [DecidableEq r]
    {E₀ : Z.Split} {f₀ : C(T.Pt,(Sp Z.B.A).pt ℂ)}
    (U : R.face.Probe E₀ f₀ x)
    (θ : (l → ℚ) ≃ₗ[ℚ] (Cell.pair (glue (X := F.Z.U) E F.regular)).HB (F.targetMap q x) ℚ 1)
    {J : Hall} {W : SchFT J.A} {j : W ⟶ W} {V : Coeff J r}
    (M₁ : AntiMarking W j V.toArithmeticSystem)
    {e : Sp J.A ⟶ Sp Z.C.Y.A} (a₀ : Cart e W A.curve) (y₁ : ℝ → J.Mark)
    {Q : ℂ × unitInterval → (Sp Z.C.Y.A).pt ℂ}
    (origin : ∀ᶠ t in 𝓝 (0:ℂ), Q (t,0) = (U.full.axis.a.j t).val)
    {α : Type} {J₀ : Hall} (M' : Panel 2 J₀ l) (s : J₀.Mark) (tall : Set α)
    (f : α → ℝ → r → ℂ) (unit : ℝ → r → ℂ) (W' : Matrix l α ℂ)

local notation "target" => F.targetMap q x
local notation "Φ" => sheet D F.m.transverse.sr target (R.movingCenter U.full.center origin)
local notation "𝓕" => 𝓝[>] (0:ℝ)

structure Integrals : Prop where
  onto : Submodule.span ℂ (range W'.col) = ⊤
  flags : (M'.fiber s).F 1 ≤ Submodule.span ℂ ((fun u => (M'.P s).val *ᵥ W'.col u) '' tall)
  upper : ∀ u ∈ tall, ∀ᶠ ε in 𝓕, f u ε ∈ V.flag (y₁ ε) 1
  windows : ∃ (V₁ V₂ : Set (A.curve.X.pt ℂ))
      (kit : LoopKit A.totalTime A.curve.π.pt Q A.totalFlip (A.centralNodesSet Q)),
    Patch Φ A.totalFlip (A.centralNodesSet Q) V₁ ∧
    Patch Φ A.totalFlip (A.centralNodesSet Q) V₂ ∧ A.centralNodesSet Q ⊆ V₁ ∪ V₂ ∧
    (∀ i, (Φ i).val ∈ V₁ ↔ i ∈ range (F.Z.j.an target)) ∧
    R.Readings U θ M₁ a₀ y₁ origin kit V₁ V₂ f (fun u => (M'.P s).val *ᵥ W'.col u) unit

end JSP1045.Prym.NodeOrbit.Family.Landing
end




/-! Scalar integration input, independent of rational graph coordinates or the inertia matrix. -/
noncomputable section
set_option maxHeartbeats 1000000
namespace JSP1045.Prym.NodeOrbit
open AlgebraicGeometry CategoryTheory SFT Function Set Matrix
open OAI.NumberTheory.Transcendence Cell Betti PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent FlagGeneration.CurveDetection
open Central Near MarkedSmoothing HallTile Lattice.Chart
local notation "L₂" => ℚ_[2]
local notation "ρ" => algebraMap ℚ L₂

variable {K T V J : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} {F : Family (K := K) M}
    {M' : Moving (completed F.Z) (unmarked (completed F.Z)) N (Sp.pt F.a.J.a.toRingHom)}
    {G : Family (K := F.a.J) M'} {e : Pass V G.a.J} (A : Star G e) (he : e.Principal)
    (g : Pass T A.S) (u : Pass J F.a.J) (p : Pass T J)
    (dim : ∀ x, X.U.π.rdim x = 1)
    (pc : PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero))))

namespace Star
variable [Current] [StiffGeometry]

variable {E : F.Split} {D : F.CompleteSplit}
    {P : WholeCover (A.smoothing he).W (A.smoothing he).u (A.smoothing he).C}
    {D' : (A.smoothing he).CompactSplit}
    {Y : P.Face (A.smoothing he).m.transverse.sr D' (A.narrow g).ψ}
    {j : Cart (Sp.map (u.comp p).ψ) Y.Z F.Z.bar}
    {o : Common j D F.m.transverse.sr Y.E ((A.smoothing he).m.transverse.sr.pull Y.b.hom)}
    (R : F.Landing D E (A.smoothing he) P (A.narrow g) (u.comp p) Y j o)
    (E₀ : (A.smoothing he).Split)
    (c : SFT.Cart (Sp.map A.C.star.loc.ψ) (A.smoothing he).cov.curve P.curve)
    (hc : c.Comm c (A.smoothing he).cov.flip P.flip)
    {m n l : Type} [Fintype m] [DecidableEq m] [Fintype l] [DecidableEq l]
    [Fintype n] [DecidableEq n] 
    {B : ArithmeticSystem 2 A.C.star.U.H m}
    (M₀ : AntiMarking (A.smoothing he).cov.curve (A.smoothing he).cov.flip B)
    {W : SNC J.A} {D₁ : SchFT J.A} {i : D₁ ⟶ W.U}
    {r : Cart (Sp.map u.ψ) W.U F.Z.U}
    {t : Cart (Sp.map u.ψ) D₁ (nodes (X := F.Z.U) E F.regular)}
    (ht : t.Comm r i (glue E F.regular))
    {Q : Panel 2 J l} {k : Marking J l (Cell.pair i) 1}

    {dQ : Module.Basis l J.A ((Cell.pair i).HN 1)}
    (fr : k.DefinesPeriodFrame dQ Q)
    {S : Hall} {α : Type} [Fintype α] {b : FreeBase (hallChart S) α}
    {R₁ : Coeff b.star.U.H n} {model : Model b.toCurveInduction R₁}
    {L : LogChange b R₁ model} {o' : Hom L.J b.Y.H} (focus : L.Focus o')
    [Fintype b.ι] {S₀ : Hall} (j₁ : Pass S₀ T) (w : Pass S S₀)
    {X' : SchFT b.star.U.A} {σ : X' ⟶ X'}
    (M₁ : AntiMarking X' σ R₁.toArithmeticSystem)
    (d : Hom b.Y.H A.C.Y.H) (v : Pass b.star.U.H A.C.star.U.H)
    (a : Cart (Sp.map v.ψ) X' (A.smoothing he).cov.curve)
    (time : d.ψ A.C.t = b.t) (comm : A.C.star.loc.comp v.toHom = d.comp b.star.loc)
    (base : d.comp o' = (A.narrow g).comp ((j₁.comp w).comp L.u).toHom)

open Filter _root_.Topology Graph.Generic
variable {d₀ : Type} [Fintype d₀]
    (vv : d₀ → n → Rx (b.star.loc.ψ.comp (b.x.ψ.comp w.ψ)))
    (vv₀ : n → Rx (b.star.loc.ψ.comp (b.x.ψ.comp w.ψ)))
    (ww : d₀ → l → FractionRing S₀.A) (tall : Set d₀)

def AxisTests (Q : Panel 2 J l) : Prop :=
  ∀ (s : L.J.Mark), Injective (L.J.eval s) →
  let s₀ := ((j₁.comp w).comp L.u).lift s
  ∀ U : R.face.Probe E₀ (A.faceMap.comp g.pt) (T.loc s₀),
  Nat.card ((nodes (X := F.Z.bar) D F.m.transverse.sr).pt
    (F.targetMap (u.comp p) (T.loc s₀))) ≤ Fintype.card n + 1 →
  ∀ (q : ℂ × unitInterval → (Sp A.C.Y.A).pt ℂ),
    Near.Vary.Motion (Near.time A.C) q U.full.axis.y.val →
  ∀ (origin : ∀ᶠ t in 𝓝 (0:ℂ), q (t,0) = (U.full.axis.a.j t).val)
    (y₁ : ℝ → b.star.U.H.Mark) (φ : FractionRing S₀.A →+* ℂ)
    (β : ℂ → (Sp (Rx (b.star.loc.ψ.comp (b.x.ψ.comp w.ψ)))).pt ℂ),
    b.Calibrated w (o'.pt (L.J.loc s)) d.ψ q y₁ φ β →
  let ev := fun ε : ℝ => (β ((ε:ℂ)^2)).toRingHom
  let h := fun (v' : n → Rx (b.star.loc.ψ.comp (b.x.ψ.comp w.ψ))) (ε : ℝ) =>
    (R₁.P (y₁ ε)).val *ᵥ (ev ε ∘ v')
  R.Integrals (V := R₁) U (openCoord u p E ht k s₀) M₁ (a.comp c) y₁ origin
    (Q.pull ((p.comp (j₁.comp w)).comp L.u)) s tall (fun i => h (vv i)) (h vv₀)
    (Matrix.of (fun l' i => φ (ww i l')))

end Star
end JSP1045.Prym.NodeOrbit
end
