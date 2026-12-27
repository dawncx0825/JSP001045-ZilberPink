import JSP1045.PrymNodeColumnExact
import JSP1045.PrymDivEventual
import JSP1045.PrymFilNodeLimit
set_option quotPrecheck false
noncomputable section
set_option maxHeartbeats 550000
namespace JSP1045.Prym.WholeCover
open AlgebraicGeometry CategoryTheory Scheme Filter Topology
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems Analytic
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Graph
open OAI.NumberTheory.Transcendence.Betti

private lemma lift_reads {U V W : Type} [TopologicalSpace U]
    [TopologicalSpace V] [TopologicalSpace W] (e : U ≃ₜ V)
    (r l : C(V,W)) (c : (cochain ℂ W).E 1) (f : U → ℂ)
    (pr : ∀ {x y : V} (p : Path x y),
      pathEval (p.map r.continuous) c = f (e.symm y) - f (e.symm x) ∧
      pathEval (p.map l.continuous) c = f (e.symm x) - f (e.symm y)) :
    ∀ {x y : U} (p : Path x y),
      pathEval (p.map (r.comp (⟨e,e.continuous⟩ : C(U,V))).continuous) c = f y - f x ∧
      pathEval (p.map (l.comp (⟨e,e.continuous⟩ : C(U,V))).continuous) c = f x - f y := by
  intro x y p
  have h := pr (p.map e.continuous)
  rw [e.symm_apply_apply,e.symm_apply_apply] at h
  exact h

local notation "D" => ℂ × ℂ
variable {K J : Hall} {X : SchFT K.A} {L : X.X.Line} {s h : X.X.Raw}
    {W : BranchSystem L s h X.π} {u : Pass J K} {C : FreeBase (hallChart J) W.ι}
    (F : WholeCover W u C) {k R : Type} [Field k] [CommRing R]
    {P : SNC k} {A Y : SchFT R} {φ : k →+* R}
    {ρ : Sp R ⟶ Sp C.Y.A} {σ : Sp k ⟶ Sp K.A}
    (j : SFT.Cart ρ Y F.curve) (a : SFT.Cart σ P.bar X)
    (p : Y ⟶ A) (q : SFT.Cart (Sp.map φ) A P.bar)
    (w : (Sp k).pt ℂ) (β : ℂ → (Sp R).pt ℂ)
open OAI.NumberTheory.Transcendence LogFam LogSch Betti
open TopologicalSpace
open scoped unitInterval
attribute [local implicit_reducible] WholeCover.curve
local notation "𝓕" => 𝓝[>] (0:ℝ)
local notation "𝒵" => fun ε : ℝ => Y.π.An (β ((ε:ℂ)^2))
variable (Q : ℂ × I → (Sp C.Y.A).pt ℂ) {ι : Type} [Fintype ι]
    {t : R} {c : ι → R} {y : Y.X.Raw} {U : TopologicalSpace.Opens P.bar.X}
    {m : (omega Y).Raw} {l : (logOmega P).Raw}
variable {F j a p q w β Q} {col : LocalColumn P (a.hom.lineMap L) (a.hom.rawMap s) U q t c p y m l}
    {W₀ : Set (F.curve.X.pt ℂ)} {δ : ∀ ε : ℝ, (cochain ℂ (Y.π.An (β ((ε:ℂ)^2)))).E 1}
    (H : F.ColumnAxis j a p q w β Q col W₀ δ)
    {T : D → F.curve.X.pt ℂ} {τ : D → ℂ} {G : D → P.bar.X.pt ℂ}
    {g : D → Y.X.pt ℂ}
    {v : X.X.Raw}
open Near.Vary Neck Metric
local notation "E" => reading (P := P)
local notation "J₀" => fun (ε : ℝ) (x : 𝒵 ε) => j.hom.pt (Subtype.val x)
local notation "b₀" => fun ε : ℝ => β ((ε:ℂ)^2)
local notation "xp" => Expansion P (a.hom.rawMap v) col.A col.H col.B
variable {B : Type} [TopologicalSpace B]
    {i : B → F.curve.X.pt ℂ} {a₀ : (cochain ℂ B).E 1}
local notation "S₀" => a.hom.rawMap v * a.hom.rawMap s

open Central
variable {S : Scheme.{0}} {Y' : SFT S} {M : Y'.X.Line} {s' : Y'.X.Raw}
    {D₁ : DoubleCover M (s'^2)} {hs' : M.Reg s'} {b : S.pt ℂ}
    (e : P.bar.pt w ≃ₜ Y'.pt b)
    (p₀ : X.X ⟶ Y'.X)
    (i₀ : (total (X := Y') D₁ hs').pt b → F.curve.X.pt ℂ)
    (sheet : SheetMap i₀ (F.D.p ≫ F.q ≫ p₀).pt (fun y : Y'.pt b => y.val)
      (fun z : F.curve.X.pt ℂ => Scheme.pt.eval z F.D.y)
      (fun z : F.curve.X.pt ℂ => Scheme.pt.eval ((F.D.p ≫ F.q).pt z) s)
      ((right D₁ hs').an b) ((left D₁ hs').an b))
    (project : ∀ z : P.bar.pt w, (e z).val = p₀.pt (a.hom.pt z.val))

include H sheet project in
theorem ColumnAxis.via_potential [Smooth Y.π] [LogSch.DivisorFacts]
    (hs : L.Reg s) (inj : Function.Injective i₀)
    (V : P.bar.X.Raw) (α : P.bar.pt w → ℂ) (reg : P.bar.X.RegOn U V)
    (dl : ∀ x ∈ U, l x = (P.family.diff.stalk x).dx (V x))
    (val : ∀ x : P.bar.pt w, x.val.support ∈ U → α x = x.val.eval V)
    (u₀ : (cochain ℂ ((total (X := Y') D₁ hs').pt b)).E 1)
    (ha : (cochain ℂ ((total (X := Y') D₁ hs').pt b)).Cycle u₀)
    (pr : Primitive D₁ hs' b (α ∘ e.symm) u₀) :
    ∀ᶠ kit in F.smallKits Q, CentralTrace (Z := 𝒵) J₀ δ kit W₀ i₀ u₀ :=
  Realized.eventual
    (H.seen_exact (α := α) (a₀ := u₀) (i := i₀) (p₀ := p₀)
      hs reg dl (sheet.comp (⟨e,e.continuous⟩ : ContinuousMap (P.bar.pt w) (Y'.pt b))) project
      (lift_reads e ((right D₁ hs').an b) ((left D₁ hs').an b) u₀ α (fun {_ _} γ => pr γ))
      val ha inj)

end JSP1045.Prym.WholeCover
#print axioms JSP1045.Prym.WholeCover.ColumnAxis.via_potential
