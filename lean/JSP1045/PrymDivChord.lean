import JSP1045.PrymDivSeen
import JSP1045.PrymNodeCentralPath
import JSP1045.PrymNodeCentralDisk
import JSP1045.PrymNodeFTC

/-! Strip limits on the central normalization. The same argument
also covers the radial segment ending precisely at a node. -/
noncomputable section
set_option maxHeartbeats 215000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Scheme Filter Topology Metric Set
open OAI.NumberTheory.Transcendence LogFam LogSch Analytic Betti PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Neck Near.Vary Graph
open scoped unitInterval Interval
local notation "D" => ℂ × ℂ

lemma Near.Vary.Seen.circle {X Y : Type} [TopologicalSpace Y] {Z : ℝ → Type}
    [∀ ε, TopologicalSpace (Z ε)] {j : ∀ ε, Z ε → X}
    {c : ∀ ε, (cochain ℂ (Z ε)).E 1} {i : Y → X}
    {a : (cochain ℂ Y).E 1} {f : Strip X}
    (inj : Function.Injective i) (ha : (cochain ℂ Y).Cycle a)
    (point : ∀ t, f (0,1) t = f (0,1) 0) (lim : HasLimit Z j c f 0) :
    Seen j c i a f := by
  intro x y p e
  have eq (t) : p t = Path.refl x t := by
    apply inj
    change i (p t) = i x
    rw [e,point,← e,p.source]
  rw [pathEval_congr eq,pathEval_refl ha]
  exact lim

namespace WholeCover

variable {K J : Hall} {X : SchFT K.A} {L : X.X.Line} {s h : X.X.Raw}
    {W : BranchSystem L s h X.π} {u : Pass J K} {C : FreeBase (hallChart J) W.ι}
    (F : WholeCover W u C) {k : Type} [Field k] {P : SNC k}
    {a : P.bar.X ⟶ X.X} {v : X.X.Raw}
    {G : D → P.bar.X.pt ℂ} {T : D → F.D.Y.pt ℂ}
    {Z : ℝ → Type} [∀ ε, TopologicalSpace (Z ε)] {j : ∀ ε, Z ε → F.D.Y.pt ℂ}
    {c : ∀ ε, (cochain ℂ (Z ε)).E 1} {f : Strip (F.D.Y.pt ℂ)}
    {l r m : ℂ} {R : ℝ}
local notation "q₀" => F.D.p ≫ F.q
local notation "ax" => fun x : ℝ => ((x:ℂ),(0:ℂ))
local notation "Y₀" => (fun z => pt.eval (T z) (scaledRoot F v))
local notation "S₀" => (fun z => pt.eval (G z) (Scheme.Hom.rawMap a v * Scheme.Hom.rawMap a s))

lemma half_central (r : ℝ) (t : I) :
    Neck.pt 0 (Path.segment 0 r t) = chord 0 r 0 t := by
  simp [Neck.pt,chord,Path.segment_apply,AffineMap.lineMap_apply_module,smul_eq_mul]

lemma half_sign (hr : 0 ≤ R)
    (lim : ∃ ζ : ℂ, (ζ = 1 ∨ ζ = -1) ∧ (∀ x ∈ Icc 0 R, Y₀ (ax x) * ζ = S₀ (ax x)) ∧
      HasLimit Z j c f (ζ * m)) :
    ∃ ζ : ℂ, (ζ = 1 ∨ ζ = -1) ∧
      (∀ x ∈ Icc (0:ℝ) 1, Y₀ (chord 0 R 0 x) * ζ = S₀ (chord 0 R 0 x)) ∧
      HasLimit Z j c f (ζ * m) := by
  obtain ⟨ζ,hz,sg,v⟩ := lim
  refine ⟨ζ,hz,fun x hx => ?_,v⟩
  have h := sg (Path.segment 0 R ⟨x,hx⟩) (by
    rw [← uIcc_of_le hr]; exact segment_mem _ _ _)
  rw [← half_central R ⟨x,hx⟩]
  simpa only [Neck.pt,zero_pow (by decide : 2 ≠ 0),zero_div,Complex.ofReal_zero] using h

theorem sign_chord (hv : IsUnit v)
    (ea : ∀ t : I, a.pt (G (chord l r 0 t)) = (q₀).pt (T (chord l r 0 t)))
    (e : ∀ t : I, f (0,1) t = T (chord l r 0 t))
    (lim : ∃ ζ : ℂ, (ζ = 1 ∨ ζ = -1) ∧
      (∀ x ∈ Icc (0:ℝ) 1, Y₀ (chord l r 0 x) * ζ = S₀ (chord l r 0 x)) ∧
      HasLimit Z j c f (ζ * m)) :
    Signed j c f (fun z => z.eval F.D.y) (fun z => ((q₀).pt z).eval s) m := by
  obtain ⟨ζ,hz,sg,m⟩ := lim
  refine ⟨ζ,hz,fun t => ?_,m⟩
  simp only [e,pt.eval_pt]
  exact F.unframe_sign (P := P) _ _ (ea t) hv (sg t t.prop)

variable {b : (Sp k).pt ℂ} {g : D → P.U.X.pt ℂ} {d : (logOmega P).Raw}
    {w : D → ℂ} {c₀ : (cochain ℂ (P.U.π.An b)).E 1}
    {A : Scheme.{0}} {p : X.X ⟶ A} {B : Type} [TopologicalSpace B]
    {i : B → F.D.Y.pt ℂ} {J₀ : P.U.π.An b → A.pt ℂ}
    {right left : C(P.U.π.An b,B)} {a₀ : (cochain ℂ B).E 1}

theorem seen_chord
    (sheet : SheetMap i (F.D.p ≫ F.q ≫ p).pt J₀
      (fun z => z.eval F.D.y) (fun z => ((q₀).pt z).eval s) right left)
    (project : ∀ z : P.U.π.An b, J₀ z = p.pt (a.pt (P.j.hom.pt z.val)))
    (read : ∀ {x y : P.U.π.An b} (γ : Path x y),
      pathEval (γ.map right.continuous) a₀ = pathEval γ c₀ ∧
      pathEval (γ.map left.continuous) a₀ = -pathEval γ c₀)
    (hc : (cochain ℂ (P.U.π.An b)).Cycle c₀)
    (pr : ∀ x : P.U.π.An b, LocalPrimitive P.U b c₀ (restrictForm P d) x)
    (hw : ContinuousOn w (ball 0 R))
    (flat : ∀ z ∈ ball (0:D) R, P.j.hom.pt (g z) = G z ∧
      FlatAt P.U g b (restrictForm P d) w z)
    (hl : ‖l‖ < R) (hr : ‖r‖ < R)
    (hv : IsUnit v)
    (ea : ∀ t : I, a.pt (G (chord l r 0 t)) = (q₀).pt (T (chord l r 0 t)))
    (e : ∀ t : I, f (0,1) t = T (chord l r 0 t))
    (lim : ∃ ζ : ℂ, (ζ = 1 ∨ ζ = -1) ∧
      (∀ x ∈ Icc (0:ℝ) 1, Y₀ (chord l r 0 x) * ζ = S₀ (chord l r 0 x)) ∧
      HasLimit Z j c f (ζ * lineValue w l r 0)) :
    Seen j c i a₀ f := by
  apply Seen.of_path sheet (F.sign_chord (P := P) hv ea e lim) read
  obtain ⟨x,y,γ,eg,val⟩ := central_chord hw flat hc pr hl hr
  refine ⟨x,y,γ,fun t => ?_,val⟩
  rw [project,eg,ea,e,pt.pt_comp,pt.pt_comp,pt.pt_comp]

end WholeCover
end JSP1045.Prym
#print axioms JSP1045.Prym.WholeCover.seen_chord

