import JSP1045.PrymActualPuncture
import JSP1045.PrymDivConnected
import JSP1045.PrymRelativeMove
import JSP1045.PrymReadRelative

/-! Both maps use the same cut, one common disk and the actual relative cell.
The assertion holds on a punctured right neighborhood of zero. -/
noncomputable section
set_option maxHeartbeats 540000
namespace JSP1045.Prym.MarkedSmoothing
open AlgebraicGeometry CategoryTheory Scheme
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Set Near Central WholeCover Filter _root_.Topology Function

variable {K : Hall} {X : SNC K.A} {I : Type} {z : I → (SFT.base (Sp K.A) ⟶ X.U)}
    {N : ℕ} (Z : MarkedSmoothing X z N) (F : WholeCover Z.W Z.u Z.C)
    {b : (Sp (MvPolynomial Z.C.ι Z.J.E)).pt ℂ}
    {y : Z.C.forget.An b} (a : SectionAt (W := Z.W) y)

lemma invol : Involutive (F.exchange a) :=
  graphDeck_sq a.j (F.deckAt b) F.deck_axis (F.deck_invol b)

abbrev rel (E : Z.Split) (y : Z.C.forget.An b) :=
  (Cell.pair (glue (X := Z.Z.U) E Z.reg)).HB (Z.pointAt y) ℚ 1

end JSP1045.Prym.MarkedSmoothing

namespace JSP1045.Prym.Near
open Set Filter Topology Function

def Reads {X : Type} [TopologicalSpace X] [T2Space X]
    (p : C(X,ℂ)) (d : C(X,X)) (N : Set X) (iv : Involutive d) (e : ∀ x, p (d x) = p x)
    (M : Type) [AddCommGroup M] [Module ℚ M] : Prop :=
    ∃ (D : Set X) (C : Corners p d D N)
      (j : M →ₗ[ℚ] partH p D), Injective j ∧
      (∀ x, x ∈ range j ↔ C.tau iv e x = -x) ∧
      ∃ V ∈ 𝓝 (0 : ℂ), ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ L : C.Comparison V ε,
        Injective (L.includeBoundary e) ∧
        ∃ q : Boundary (L.variation e) →ₗ[ℚ] M, Surjective q ∧
          ∀ u, j (q (project (L.variation e) u)) =
            L.readCut iv e u.1

theorem reads_of_open {X : Type} [TopologicalSpace X] [T2Space X]
    {p : C(X,ℂ)} {d : C(X,X)} {N : Set X} (iv : Involutive d) (e : ∀ x, p (d x) = p x)
    {M : Type} [AddCommGroup M] [Module ℚ M]
    (h : Nodal p N) (sw : ∀ x ∈ N, SwapChart p d x)
    {D : Set X} (sub : D ⊆ N) (lift : ∀ C : Corners p d D N,
      ∃ j : M →ₗ[ℚ] partH p D, Injective j ∧ ∀ x, x ∈ range j ↔ C.tau iv e x = -x) :
    Reads p d N iv e M := by
  obtain ⟨C⟩ := corners (p := p) (d := d) h.finite sub (fun x m => sw x (sub m))
  obtain ⟨j,inj,r⟩ := lift C
  obtain ⟨V,v,w⟩ := C.comparison h iv sw
  refine ⟨D,C,j,inj,r,V,v,?_⟩
  filter_upwards [w] with ε t
  let L := Classical.choice t
  exact ⟨L,L.includeBoundary_inj e,L.read_relative iv e j inj r⟩

end JSP1045.Prym.Near

namespace JSP1045.Prym.MarkedSmoothing
open AlgebraicGeometry CategoryTheory Scheme
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Set Near Central WholeCover Filter _root_.Topology Function

variable {K : Hall} {X : SNC K.A} {I : Type} {z : I → (SFT.base (Sp K.A) ⟶ X.U)}
    {N : ℕ} (Z : MarkedSmoothing X z N) (F : WholeCover Z.W Z.u Z.C)
    {b : (Sp (MvPolynomial Z.C.ι Z.J.E)).pt ℂ}
    {y : Z.C.forget.An b} (a : SectionAt (W := Z.W) y)

theorem actual_read (hd : ∀ x, X.U.π.rdim x = 1) (E : Z.Split) :
    Reads (F.proj a) (F.exchange a) (F.singular a) (Z.invol F a) (F.exchange_proj a)
      (Z.rel E y) := by
  have h := F.nodal a (Z.bar_dim hd)
  have sw := F.exchange_chart a (Z.bar_dim hd)
  obtain ⟨D,sub,g,hg⟩ := Z.open_center F a E
  refine reads_of_open (Z.invol F a) (F.exchange_proj a) h sw sub (fun C => ?_)
  exact move_relative (X := Z.Z.U) E Z.reg (Z.pointAt y) g
    (C.switch (Z.invol F a) (F.exchange_proj a)) (fun v => Subtype.ext (hg v))

end JSP1045.Prym.MarkedSmoothing
#print axioms JSP1045.Prym.MarkedSmoothing.actual_read
