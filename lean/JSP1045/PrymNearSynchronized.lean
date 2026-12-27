import JSP1045.PrymNearStar
import JSP1045.PrymNearMarkedTrack

/-! Betti transport on the actual open double cover and on its
nearby smooth compact fibers respects the graph of specialization. -/
noncomputable section
set_option maxHeartbeats 560000
namespace JSP1045.Prym.MarkedSmoothing
open AlgebraicGeometry CategoryTheory Scheme Function Set Filter Topology
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems Betti
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Central Near WholeCover
open scoped unitInterval

variable {K : Hall} {X : SNC K.A} {ι : Type} {z : ι → (SFT.base (Sp K.A) ⟶ X.U)}
    {N : ℕ} (Z : MarkedSmoothing X z N) (F : WholeCover Z.W Z.u Z.C)
    (E : Z.Split) {P : InteriorCover Z.W Z.u Z.C}
    (c : SFT.Cart (Sp.map Z.C.star.loc.ψ) P.curve F.curve)
    {J : Ribbon Z.C.forget.pt (Near.time Z.C)}
    (W : Windows F.curve.π.pt F.flip.hom.pt J)
    {B : Type} [TopologicalSpace B] {u v : B}
    (f : C(B,(Sp Z.B.A).pt ℂ)) (γ : Path u v)

abbrev relAt (w : (Sp Z.B.A).pt ℂ) := (pair (glue (X := Z.Z.U) E Z.reg)).HB w ℚ 1

def Sees {i : I} {w : (Sp Z.B.A).pt ℂ} {s : Z.C.star.U.Pt}
    (g : Z.centralView F E J i w) {A : Z.endCut F i J} {V : Set ℂ} {ε : ℝ}
    (L : A.Comparison V ε) (h : AtTime J ε i s) (a : P.betti s) (x : Z.relAt E w) :=
  L.Rel (F.starAt (P := P) c h a) (moved E Z.reg w g x)

theorem synchronized [StiffGeometry] (dim : ∀ x, X.U.π.rdim x = 1)
    (del : W.Deletes (Z.retained F)) (eq : ∀ i, Z.pointBase (J.j (i,0)) = f (γ i))
    {T : Set ℂ} (mot : Motion W.r W.b T) (ht : T ∈ 𝓝 (0 : ℂ))
    (g : Z.centralView F E J 0 (f u)) (k : Z.centralView F E J 1 (f v))
    (hg : ∀ w, Z.Reflects F E (F.above (slice J 0) (g w).val) w.val)
    (hk : ∀ w, Z.Reflects F E (F.above (slice J 1) (k w).val) w.val)
    (A : Z.endCut F 0 J) (D : Z.endCut F 1 J)
    {V U : Set ℂ} (hv : V ∈ 𝓝 (0 : ℂ)) (hu : U ∈ 𝓝 (0 : ℂ)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (L : A.Comparison V ε) (R : D.Comparison U ε)
      {s t : Z.C.star.U.Pt} (p : Path s t) (_ : ∀ i, AtTime J ε i (p i))
      (h₀ : AtTime J ε 0 s) (h₁ : AtTime J ε 1 t)
      (a : P.betti s) (x : Z.relAt E (f u)),
      Z.Sees F E c g L h₀ a x →
      Z.Sees F E c k R h₁ (carry P p a) ((Z.split_stable E dim f).rel.tr ℚ 1 (.mk γ) x) := by
  let M := Classical.choice (Z.atCut F W dim del 0)
  let N := Classical.choice (Z.atCut F W dim del 1)
  have tr := Z.marked_track F E W f γ dim del eq mot ht M N g k hg hk A D hv hu
  filter_upwards [tr] with ε h
  intro L R s t p hp h₀ h₁ a x e
  have near := F.smooth_across (P := P) c W p hp h₀ h₁ M.P N.P
    M.edge.over N.edge.over M.base N.base M.loc N.loc a
  exact h L R _ _ x near e

end JSP1045.Prym.MarkedSmoothing
#print axioms JSP1045.Prym.MarkedSmoothing.synchronized
