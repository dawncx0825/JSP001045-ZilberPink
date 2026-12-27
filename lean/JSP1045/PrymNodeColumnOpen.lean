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
    {J₁ : P.U.π.An w → A'.pt ℂ} {right left : C(P.U.π.An w,B)}
    {c₀ : (cochain ℂ (P.U.π.An w)).E 1}

include H in
theorem ColumnAxis.seen_open [Smooth Y.π] [DivisorFacts]
    (hs : L.Reg s) (sub : ∀ x ∈ U, x ∈ Set.range P.j.hom)
    (sheet : SheetMap i (F.D.p ≫ F.q ≫ p₀).pt J₁
      (fun z => z.eval F.D.y) (fun z => ((d₀).pt z).eval s) right left)
    (project : ∀ z : P.U.π.An w, J₁ z = p₀.pt (a.hom.pt (P.j.hom.pt z.val)))
    (read : ∀ {x y : P.U.π.An w} (γ : Path x y),
      pathEval (γ.map right.continuous) a₀ = pathEval γ c₀ ∧
      pathEval (γ.map left.continuous) a₀ = -pathEval γ c₀)
    (hc : (cochain ℂ (P.U.π.An w)).Cycle c₀)
    (pr : ∀ x : P.U.π.An w, LocalPrimitive P.U w c₀ (restrictForm P l) x)
    (ha : (cochain ℂ B).Cycle a₀) (inj : Function.Injective i) :
    F.Realized Q (seenTest (Z := 𝒵) J₀ δ i a₀ H.cycle ha W₀) := by
  apply H.trace_test ha inj
  intro T τ G g v u₀ n d b e hx fr tm exp
  have hu := H.mem e hx
  have hv := (F.read_trivialization (P := P) e fr).1
  obtain ⟨r,hr,eq⟩ := exp.retain (sub _ hu) (col.residue _) hv ((hs.pull a.hom) _) (col.log hu)
  have dc := F.central_disk (P := P) e.central e.hol e.compare tm fr.1 hs
    (n := n) (r := r) (eq.mono fun _ h => h.1)
  obtain ⟨g₀,flat⟩ := normalized_disk (P := P) e.central e.base (sub _ hu)
    exp.param hr (l := l) (eq.mono fun _ h => h.2)
  refine ⟨r,?_⟩
  filter_upwards [dc,flat,shrink_disk e.compare] with R h z ea
  refine ⟨h,?_⟩
  intro l₀ r₀ hl hr₀ f ef lim
  have zero : ‖(0:ℂ)‖ < R := by rw [norm_zero];exact (norm_nonneg _).trans_lt hl
  intro x y γ₀ e₀
  exact F.seen_chord (P := P) (a := a.hom) (G := G) (T := T) sheet project read hc pr z.1 z.2
    hl hr₀ fr.2 (fun t => ea _ (chord_in hl hr₀ zero t.prop)) ef lim γ₀ e₀

end JSP1045.Prym.WholeCover
#print axioms JSP1045.Prym.WholeCover.ColumnAxis.seen_open
