import JSP1045.PrymNearActual
import JSP1045.PrymNearMoved
import JSP1045.PrymNearPath

/-! Restriction of the canonical relative class to a moving cut.
The compatibility condition is an equality of continuous maps of
the spaces themselves, before taking any cohomology. -/
noncomputable section
namespace JSP1045.Prym.Central
open AlgebraicGeometry CategoryTheory Function Set
open OAI.NumberTheory.Transcendence Betti Cell
open scoped unitInterval
open Near

variable {T : Scheme.{0}} {X : SFT T} {L : X.X.Line} {s : X.X.Raw}
    {D : DoubleCover L (s^2)} {hs : L.Reg s}
    {B : Type} [TopologicalSpace B] {f : C(B,T.pt ℂ)} {u v : B}

abbrev traceSpace (Y : SFT T) (f : C(B,T.pt ℂ)) (p : Path u v) : Type :=
  ((SFT.anOver T ⋙ SpaceOver.probe (f.comp p.toContinuousMap)).obj Y)

def enter (Y : SFT T) (f : C(B,T.pt ℂ)) (p : Path u v) (i : I) {y : B} (h : p i = y) :
    C(Y.pt (f y),traceSpace Y f p) :=
  ((SpaceOver.ev (f.comp p.toContinuousMap) i (congrArg f h)).app ((SFT.anOver T).obj Y)).hom

variable {A A' Z : Type} [TopologicalSpace A] [TopologicalSpace A'] [TopologicalSpace Z]
    {m : C(A,ℂ)} {n : C(A',ℂ)} {r : C(Z,ℂ)}
    {d : C(A,A)} {d' : C(A',A')} {U N : Set A} {U' N' : Set A'}
    {P : Corners m d U N} {Q : Corners n d' U' N'}
    {a : C(P.A,Z)} {b : C(Q.A,Z)}

theorem Stable.across (st : Stable D hs f) (p : Path u v)
    (g : (total D hs).pt (f u) ≃ₜ punct m U)
    (h : (total D hs).pt (f v) ≃ₜ punct n U')
    (ma : ∀ x, r (a x) = P.clock x) (mb : ∀ x, r (b x) = Q.clock x)
    (j : C(fiber r 0,traceSpace (total D hs) f p))
    (ea : j.comp (onLevel (U := {0}) a ma) =
      (enter (total D hs) f p 0 p.source).comp ((fromView g).comp P.toPunct))
    (eb : j.comp (onLevel (U := {0}) b mb) =
      (enter (total D hs) f p 1 p.target).comp ((fromView h).comp Q.toPunct))
    (x : (pair (glue D hs)).HB (f u) ℚ 1) :
    Across ma mb (P.centralCut (moved D hs (f u) g x))
      (Q.centralCut (moved D hs (f v) h (st.rel.tr ℚ 1 (.mk p) x))) := by
  obtain ⟨z,hz,hz'⟩ := into_probe D hs st.rel st.half st.full p x
  have e := across_of_pull ma mb j ((fromView g).comp P.toPunct)
    ((fromView h).comp Q.toPunct) (enter (total D hs) f p 0 p.source)
    (enter (total D hs) f p 1 p.target) ea eb z
  have m₀ : pullH ℚ (enter (total D hs) f p 0 p.source) 1 z = into D hs (f u) x := hz
  have m₁ : pullH ℚ (enter (total D hs) f p 1 p.target) 1 z =
      into D hs (f v) (st.rel.tr ℚ 1 (.mk p) x) := hz'
  rw [m₀,m₁,pullH_comp_apply,pullH_comp_apply] at e
  exact e

end JSP1045.Prym.Central
#print axioms JSP1045.Prym.Central.Stable.across
