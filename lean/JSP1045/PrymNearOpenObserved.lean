import JSP1045.PrymNearOpenLocal
import JSP1045.PrymNearRead
import JSP1045.PrymNearShared
import JSP1045.PrymNearScopes
import JSP1045.PrymNearObserved

/-! Arithmetic comparison on an arbitrary open face. -/
noncomputable section
set_option maxHeartbeats 390000
namespace JSP1045.Prym.MarkedSmoothing.OpenFace
open AlgebraicGeometry CategoryTheory Scheme Function Set Filter Topology
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems Betti
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent FlagGeneration.CurveDetection
open Central Near WholeCover Matrix
open scoped unitInterval

variable {K D : Hall} {X : SNC K.A} {ι : Type} {z : ι → (SFT.base (Sp K.A) ⟶ X.U)}
    {N : ℕ} {Z : MarkedSmoothing X z N} {F : WholeCover Z.W Z.u Z.C}
    {o : Hom D Z.C.Y.H}
    {S : Scheme.{0}} {Y : SFT S} {L : Y.X.Line} {sa : Y.X.Raw}
    {E : DoubleCover L (sa^2)} {hs : L.Reg sa} {f : C(D.Pt,S.pt ℂ)}
    (H : Z.OpenFace F o (Y := Y) E hs f)
    {E₀ : Z.Split} {f₀ : C(D.Pt,(Sp Z.B.A).pt ℂ)}
    {P : InteriorCover Z.W Z.u Z.C}
    (c : SFT.Cart (Sp.map Z.C.star.loc.ψ) P.curve F.curve)

local notation "L₂" => ℚ_[2]
local notation "ρ" => algebraMap ℚ L₂
local notation "Paths" => Path.Homotopic.Quotient

variable {H}
    {x y : D.Pt} {zero : o.ψ Z.C.t = 0}
    {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {B : ArithmeticSystem 2 Z.C.star.U.H m}
    (M : AntiMarking P.curve P.flip B)
    (A : H.Probe E₀ f₀ x) (C : H.Probe E₀ f₀ y)
    (η : (n → ℚ) → (pair (glue (X := Y) E hs)).HB (f x) ℚ 1)
    (θ : (n → ℚ) → (pair (glue (X := Y) E hs)).HB (f y) ℚ 1)
    {a : AtRay Z.C o zero x} {b : AtRay Z.C o zero y}
    {ε : ℝ}

def Probe.rational (L : A.Test ε) (ha : A.RunsAt ε a)
    (v : m → ℚ) (w : n → ℚ) :=
  A.Reads c L ha (M.coord (a.lift 1) v).val (η w)

def Probe.fiberGraph (L : A.Test ε) (ha : A.RunsAt ε a) :=
  spanGraph (A.rational c M η L ha)

variable [Current]

def Probe.accept (a : AtRay Z.C o zero x) (v : m → L₂) (w : n → L₂) :=
  ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (L : A.Test ε) (a' : AtRay Z.C o zero x) (ha : A.RunsAt ε a'),
    ((B.tr _ _ (a.up a' (.refl _))).val *ᵥ v,w) ∈ A.fiberGraph c M η L ha

variable (H)

def observed (E₀ : Z.Split) (f₀ : C(D.Pt,(Sp Z.B.A).pt ℂ)) (a : AtRay Z.C o zero x) (v : m → L₂) (w : n → L₂) :=
  ∀ A : H.Probe E₀ f₀ x, A.accept c M η a v w

variable {H} [StiffGeometry] (dim : ∀ x, X.U.π.rdim x = 1)

include dim in
theorem Probe.Step.advance {p : Path x y} (step : A.Step C p)
    (R : Matrix n n ℚ)
    (flat : ∀ w, H.stable.rel.tr ℚ 1 (.mk p) (η w) = θ (R *ᵥ w)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (L : A.Test ε) (U : C.Test ε)
      (a : AtRay Z.C o zero x) (b : AtRay Z.C o zero y)
      (ha : A.RunsAt ε a) (hb : C.RunsAt ε b) (v : m → L₂) (w : n → L₂),
      (v,w) ∈ A.fiberGraph c M η L ha →
      ((B.tr _ _ (a.up b (D.sail (.mk p)))).val *ᵥ v,R.map ρ *ᵥ w) ∈
        C.fiberGraph c M θ U hb := by
  filter_upwards [Probe.Step.read (P := P) (zero := zero) c dim A C step] with ε move
  intro L U a b ha hb v w e
  obtain ⟨q,hq,tr⟩ := move L U a b ha hb
  rw [hq,← ArithmeticSystem.map_betti]
  refine spanGraph.move (S := (B.betti (a.lift 1) (b.lift 1) (.mk q)).val) (T := R)
    (g := A.rational c M η L ha) (h := C.rational c M θ U hb) ?_ e
  intro i j hi
  have eq := tr (M.coord (a.lift 1) i).val (η j) hi
  have path : carry P q (M.coord (a.lift 1) i).val =
      (M.coord (b.lift 1) ((B.betti (a.lift 1) (b.lift 1) (.mk q)).val *ᵥ i)).val :=
    M.coord_tr P.stiff (a.lift 1) (b.lift 1) q i
  exact Eq.mp (congrArg₂ (C.Reads c U hb) path (flat j)) eq

include dim in
theorem Probe.Step.transfer {p : Path x y} (step : A.Step C p)
    (R : Matrix n n ℚ)
    (flat : ∀ w, H.stable.rel.tr ℚ 1 (.mk p) (η w) = θ (R *ᵥ w))
    (a : AtRay Z.C o zero x) (b : AtRay Z.C o zero y)
    (v : m → L₂) (w : n → L₂) (input : A.accept c M η a v w) :
    C.accept c M θ b ((B.tr _ _ (a.up b (D.sail (.mk p)))).val *ᵥ v) (R.map ρ *ᵥ w) := by
  have adv := Probe.Step.advance (zero := zero) c M A C η θ dim step R flat
  filter_upwards [adv,A.gain,Probe.Step.available (zero := zero) A C step,input]
    with ε tr l marks read
  intro U b' hb
  obtain ⟨L⟩ := l
  obtain ⟨a',_,ha,_⟩ := marks
  have eq : (a.up b (D.sail (.mk p))).trans (b.up b' (.refl _)) =
      (a.up a' (.refl _)).trans (a'.up b' (D.sail (.mk p))) := by
    let e := baseEdge Z.C o zero
    refine (e.up_trans a.runs b.runs b'.runs _ _).symm.trans ?_
    refine Eq.trans ?_ (e.up_trans a.runs a'.runs b'.runs _ _)
    exact congrArg (e.up a.runs b'.runs) ((Site.FPath.trans_refl _).trans (Site.FPath.refl_trans _).symm)
  have m := congrArg (B.tr (a.lift 1) (b'.lift 1)) eq
  rw [B.tr_trans _ (b.lift 1),B.tr_trans _ (a'.lift 1)] at m
  rw [mulVec_mulVec,← Units.val_mul,m,Units.val_mul,← mulVec_mulVec]
  exact tr L U a' b' ha hb _ _ (read L a' ha)

end JSP1045.Prym.MarkedSmoothing.OpenFace
#print axioms JSP1045.Prym.MarkedSmoothing.OpenFace.Probe.Step.transfer
end

/-! The resulting rational graph is invariant under arbitrary motion on the open face. -/
noncomputable section
set_option maxHeartbeats 390000
namespace JSP1045.Prym.MarkedSmoothing.OpenFace
open AlgebraicGeometry CategoryTheory Scheme Function Set Filter Topology
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems Betti
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent FlagGeneration.CurveDetection
open Central Near WholeCover Matrix
open scoped unitInterval

variable {K D : Hall} {X : SNC K.A} {ι : Type} {z : ι → (SFT.base (Sp K.A) ⟶ X.U)}
    {N : ℕ} {Z : MarkedSmoothing X z N} {F : WholeCover Z.W Z.u Z.C}
    {o : Hom D Z.C.Y.H}
    {S : Scheme.{0}} {Y : SFT S} {L : Y.X.Line} {sa : Y.X.Raw}
    {E : DoubleCover L (sa^2)} {hs : L.Reg sa} {f : C(D.Pt,S.pt ℂ)}
    (H : Z.OpenFace F o (Y := Y) E hs f)
    {E₀ : Z.Split} {f₀ : C(D.Pt,(Sp Z.B.A).pt ℂ)}
    {P : InteriorCover Z.W Z.u Z.C}
    (c : SFT.Cart (Sp.map Z.C.star.loc.ψ) P.curve F.curve)

local notation "L₂" => ℚ_[2]
local notation "ρ" => algebraMap ℚ L₂
local notation "Paths" => Path.Homotopic.Quotient

variable {H}
    {x y : D.Pt} {zero : o.ψ Z.C.t = 0}
    {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {B : ArithmeticSystem 2 Z.C.star.U.H m}
    (M : AntiMarking P.curve P.flip B)
    (A : H.Probe E₀ f₀ x) (C : H.Probe E₀ f₀ y)
    (η : (n → ℚ) → (pair (glue (X := Y) E hs)).HB (f x) ℚ 1)
    (θ : (n → ℚ) → (pair (glue (X := Y) E hs)).HB (f y) ℚ 1)
    {a : AtRay Z.C o zero x} {b : AtRay Z.C o zero y}
    {ε : ℝ}

variable [Current] [StiffGeometry] (dim : ∀ x, X.U.π.rdim x = 1)
include dim in
theorem Probe.observed_iff (a : AtRay Z.C o zero x) (v : m → L₂) (w : n → L₂) :
    H.observed c M η E₀ f₀ a v w ↔ A.accept c M η a v w := by
  refine ⟨fun h => h A,fun h U => ?_⟩
  have st := Probe.constant dim zero A U
  have flat (k : n → ℚ) :
      H.stable.rel.tr ℚ 1 (Path.Homotopic.Quotient.mk (Path.refl x)) (η k) =
        η ((1 : Matrix n n ℚ) *ᵥ k) := by
    rw [one_mulVec]
    change H.stable.rel.tr ℚ 1 (.refl x) (η k) = _
    rw [Cell.Stiff.tr_refl] <;> rfl
  have q := Probe.Step.transfer c M A U η η dim st 1 flat a a v w h
  have e : a.up a (D.sail (Path.Homotopic.Quotient.mk (Path.refl x))) = .refl _ := by
    change a.up a (D.sail (.refl x)) = _
    rw [D.sail_refl]
    exact (baseEdge Z.C o zero).up_refl a.runs
  rw [e,B.tr_refl,Units.val_one,one_mulVec,Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _),one_mulVec] at q
  exact q

variable (H E₀) (base : ∀ x, Z.pointBase (Z.C.Y.H.seat (o.pt x)) = f₀ x)

include dim base in
theorem observed_transport (zero : o.ψ Z.C.t = 0) :
    ∀ (x y : D.Pt) (p : Path.Homotopic.Quotient x y)
      (η : (n → ℚ) → (pair (glue (X := Y) E hs)).HB (f x) ℚ 1) (θ : (n → ℚ) → (pair (glue (X := Y) E hs)).HB (f y) ℚ 1) (R : Matrix n n ℚ),
      (∀ w, H.stable.rel.tr ℚ 1 p (η w) = θ (R *ᵥ w)) →
      ∀ (a : AtRay Z.C o zero x) (b : AtRay Z.C o zero y)
      (v : m → L₂) (w : n → L₂), H.observed c M η E₀ f₀ a v w →
      H.observed c M θ E₀ f₀ b ((B.tr _ _ (a.up b (D.sail p))).val *ᵥ v) (R.map ρ *ᵥ w) := by
  apply Curves.path_induction
  · intro x y z p q h k η θ R flat a b v w hv
    obtain ⟨d⟩ := Bank.basic_exists (b := Z.C.toCurveInduction) o zero y
    let ξ := H.stable.rel.tr ℚ 1 p ∘ η
    have hξ (i : n → ℚ) : H.stable.rel.tr ℚ 1 p (η i) =
        ξ ((1 : Matrix n n ℚ) *ᵥ i) := by rw [one_mulVec] <;> rfl
    have h' := h η ξ 1 hξ a d v w hv
    rw [Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _),one_mulVec] at h'
    have kξ (i) : H.stable.rel.tr ℚ 1 q (ξ i) = θ (R *ᵥ i) :=
      (H.stable.rel.tr_trans_apply ℚ 1 p q (η i)).symm.trans (flat i)
    have e : a.up b (D.sail (p.trans q)) =
        (a.up d (D.sail p)).trans (d.up b (D.sail q)) := by
      rw [D.sail_trans]
      exact (baseEdge Z.C o zero).up_trans a.runs d.runs b.runs _ _
    rw [e,B.tr_trans _ (d.lift 1),Units.val_mul,← mulVec_mulVec]
    exact k ξ θ R kξ d b _ _ h'
  intro x
  obtain ⟨U,hU,l⟩ := H.local_steps dim base E₀ zero x
  refine ⟨U,hU,fun y z p hp η θ R flat a b v w hv => ?_⟩
  obtain ⟨A,C,step⟩ := l y z p hp
  apply (Probe.observed_iff c M C θ dim b _ _).mpr
  exact Probe.Step.transfer c M A C η θ dim step R flat a b v w (hv A)

include base dim in
theorem observed_iff_transfer (zero : o.ψ Z.C.t = 0)
    (p : Path.Homotopic.Quotient x y)
    (flat : ∀ w, H.stable.rel.tr ℚ 1 p (η w) = θ w)
    (a : AtRay Z.C o zero x) (b : AtRay Z.C o zero y) (v : m → L₂) (w : n → L₂) :
    H.observed c M θ E₀ f₀ b ((B.tr _ _ (a.up b (D.sail p))).val *ᵥ v) w ↔
    H.observed c M η E₀ f₀ a v w := by
  have rev (j : n → ℚ) : H.stable.rel.tr ℚ 1 p.symm (θ j) = η j := by
    rw [← flat,Cell.Stiff.tr_symm,LinearEquiv.symm_apply_apply]
  constructor
  · intro h
    have k := observed_transport H E₀ c M dim base zero y x p.symm θ η 1
      (by intro j;rw [one_mulVec];exact rev j) b a _ w h
    have inv : (a.up b (D.sail p)).trans (b.up a (D.sail p.symm)) = .refl _ := by
      refine ((baseEdge Z.C o zero).up_trans a.runs b.runs a.runs _ _).symm.trans ?_
      refine Eq.trans (congrArg (a.up a) (D.sail_trans p p.symm).symm) ?_
      rw [Path.Homotopic.Quotient.trans_symm,D.sail_refl]
      exact (baseEdge Z.C o zero).up_refl a.runs
    rw [mulVec_mulVec,← Units.val_mul,← B.tr_trans _ (b.lift 1),inv,B.tr_refl,
      Units.val_one,one_mulVec,Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _),one_mulVec] at k
    exact k
  intro h
  have k := observed_transport H E₀ c M dim base zero x y p η θ 1
    (by intro j;rw [one_mulVec];exact flat j) a b v w h
  rw [Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _),one_mulVec] at k
  exact k

end JSP1045.Prym.MarkedSmoothing.OpenFace
#print axioms JSP1045.Prym.MarkedSmoothing.OpenFace.observed_transport
end
