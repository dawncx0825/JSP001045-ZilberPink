import JSP1045.PrymNodeBarChord
import JSP1045.PrymNodeExactBasis
import JSP1045.PrymNodeColumnTrace
noncomputable section
set_option maxHeartbeats 320000
namespace JSP1045.Prym.WholeCover
open AlgebraicGeometry CategoryTheory Scheme Filter Topology
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems Analytic
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Graph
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
local notation "d₀" => F.D.p ≫ F.q
local notation "A₀" => Aligned j a (p.hom ≫ q.hom) (d₀) β w T
local notation "xp" => Expansion P (a.hom.rawMap v) col.A col.H col.B
variable {B : Type} [TopologicalSpace B]
    {i : B → F.curve.X.pt ℂ} {a₀ : (cochain ℂ B).E 1}
local notation "S₀" => a.hom.rawMap v * a.hom.rawMap s
variable {A' : Scheme.{0}} {p₀ : X.X ⟶ A'}
    {J₁ : P.bar.π.An w → A'.pt ℂ} {right left : C(P.bar.π.An w,B)}
    {V : P.bar.X.Raw} {α : P.bar.π.An w → ℂ}

include H in
theorem ColumnAxis.seen_exact [Smooth Y.π] [DivisorFacts]
    (hs : L.Reg s) (reg : P.bar.X.RegOn U V)
    (dl : ∀ x ∈ U, l x = (P.family.diff.stalk x).dx (V x))
    (sheet : SheetMap i (F.D.p ≫ F.q ≫ p₀).pt J₁
      (fun z => z.eval F.D.y) (fun z => ((d₀).pt z).eval s) right left)
    (project : ∀ z : P.bar.π.An w, J₁ z = p₀.pt (a.hom.pt z.val))
    (read : ∀ {x y : P.bar.π.An w} (γ : Path x y),
      pathEval (γ.map right.continuous) a₀ = α y - α x ∧
      pathEval (γ.map left.continuous) a₀ = α x - α y)
    (value : ∀ x : P.bar.π.An w, x.val.support ∈ U → α x = x.val.eval V)
    (ha : (cochain ℂ B).Cycle a₀) (inj : Function.Injective i) :
    F.Realized Q (seenTest (Z := 𝒵) J₀ δ i a₀ H.cycle ha W₀) := by
  apply H.trace_test ha inj
  intro T τ G g v u₀ n d b e hx fr tm exp
  have hu := H.mem e hx
  have hv := (F.read_trivialization (P := P) e fr).1
  have eq₀ := col.residue (G 0).support
  rw [dl _ hu] at eq₀
  obtain ⟨r,hr,eq⟩ := exp.exact_basis (F := V) eq₀ hv ((hs.pull a.hom) _) (reg _ hu)
  have dc := F.central_disk (P := P) e.central e.hol e.compare tm fr.1 hs
    (n := n) (r := r) (eq.mono fun _ h => h.1)
  have lim := exact_disk (P := P) e.central e.base exp.param hr (reg _ hu) (eq.mono fun _ h => h.2)
  have near : ∀ᶠ z in 𝓝 (0:D), ContinuousAt G z ∧ P.bar.π.pt (G z) = w ∧ (G z).support ∈ U :=
    (e.central.eventually.mono fun _ h => h.continuousAt).and (e.base.and
      (((pt.continuous_support.tendsto _).comp e.central.continuousAt.tendsto).eventually
        (U.isOpen.eventually_mem hu)))
  refine ⟨r,?_⟩
  filter_upwards [dc,lim,shrink_disk near,shrink_disk e.compare] with R h z good ea
  refine ⟨h,?_⟩
  intro l₀ r₀ hl hr₀ f ef lim₀
  have zero : ‖(0:ℂ)‖ < R := by rw [norm_zero];exact (norm_nonneg _).trans_lt hl
  have proj (t : I) := ea _ (chord_in hl hr₀ zero t.prop)
  obtain ⟨x,y,γ,mx,my,eg⟩ := bar_chord (P := P) good hl hr₀
  have sign := F.sign_chord (P := P) (a := a.hom) (G := G) (T := T) fr.2 proj ef lim₀
  intro x₀ y₀ γ₀ h₀
  refine Seen.of_potential sheet sign read γ ?_ ?_ γ₀ h₀
  · intro t
    rw [project,eg,proj,ef,pt.pt_comp,pt.pt_comp,pt.pt_comp]
  · have e₁ := eg 1
    have e₀ := eg 0
    rw [γ.target] at e₁
    rw [γ.source] at e₀
    rw [value _ my,value _ mx,e₁,e₀,z l₀ r₀ hl hr₀]
    rfl

end JSP1045.Prym.WholeCover
#print axioms JSP1045.Prym.WholeCover.ColumnAxis.seen_exact
