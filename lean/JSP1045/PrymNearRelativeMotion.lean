import JSP1045.PrymNearRelativePath

/-! Naturality of the relative comparison on a path of nodal curves. -/
noncomputable section
namespace JSP1045.Prym.Central
open AlgebraicGeometry CategoryTheory Function Set
open OAI.NumberTheory.Transcendence Betti Cell
open scoped unitInterval
open Near Filter Topology

variable {T : Scheme.{0}} {X : SFT T} {L : X.X.Line} {s : X.X.Raw}
    {D : DoubleCover L (s^2)} {hs : L.Reg s}
    {B : Type} [TopologicalSpace B] {f : C(B,T.pt ℂ)} {u v : B}

variable {A A' Z : Type} [TopologicalSpace A] [TopologicalSpace A'] [TopologicalSpace Z]
    {m : C(A,ℂ)} {n : C(A',ℂ)} {r : C(Z,ℂ)}
    {d : C(A,A)} {d' : C(A',A')} {U N : Set A} {U' N' : Set A'}
    {P : Corners m d U N} {Q : Corners n d' U' N'}
    {a : C(P.A,Z)} {b : C(Q.A,Z)}

variable [T2Space A] [T2Space A'] [T2Space Z]
    {c : C(Z,I)} {i : I} {V W R : Set ℂ}

theorem Stable.motion (st : Stable D hs f) (p : Path u v)
    (g : (total D hs).pt (f u) ≃ₜ punct m U)
    (h : (total D hs).pt (f v) ≃ₜ punct n U')
    (ma : AtEnd P.clock r c i a) (mb : ∀ x, r (b x) = Q.clock x)
    (j : C(fiber r 0,traceSpace (total D hs) f p))
    (ea : j.comp (onLevel (U := {0}) a ma.over) =
      (enter (total D hs) f p 0 p.source).comp ((fromView g).comp P.toPunct))
    (eb : j.comp (onLevel (U := {0}) b mb) =
      (enter (total D hs) f p 1 p.target).comp ((fromView h).comp Q.toPunct))
    (hm : Nodal m N) (hn : Nodal n N')
    (hd : Involutive d) (e : ∀ x, m (d x) = m x) (sw : ∀ x ∈ N, SwapChart m d x)
    (hd' : Involutive d') (e' : ∀ x, n (d' x) = n x) (sw' : ∀ x ∈ N', SwapChart n d' x)
    (motion : Motion r c R) (hr : R ∈ 𝓝 (0 : ℂ))
    (P' : Corners m d U N) (Q' : Corners n d' U' N')
    (hv : V ∈ 𝓝 (0 : ℂ)) (hw : W ∈ 𝓝 (0 : ℂ)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (F : P'.Comparison V ε) (G : Q'.Comparison W ε)
      (y : H m ε) (y' : H n ε) (x : (pair (glue D hs)).HB (f u) ℚ 1),
      Across ma.over mb (P.cut ε y) (Q.cut ε y') →
      F.Rel y (moved D hs (f u) g x) →
      G.Rel y' (moved D hs (f v) h (st.rel.tr ℚ 1 (.mk p) x)) := by
  filter_upwards [Corners.intrinsic_path hm hn hd e sw hd' e' sw' motion hr ma mb P' Q' hv hw]
    with ε path
  intro F G y y' x near start
  exact path F G y y' _ _ near (st.across p g h ma.over mb j ea eb x) start

end JSP1045.Prym.Central
#print axioms JSP1045.Prym.Central.Stable.motion
