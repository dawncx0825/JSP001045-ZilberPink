import JSP1045.PrymNearTraceEnd
import JSP1045.PrymNearEndActual
import JSP1045.PrymNearRelativeMotion
import JSP1045.PrymNearWholeMotion

/-! Assemble actual endpoint charts and trace maps. This form is
independent of how the nearby smooth classes are produced. -/
noncomputable section
set_option maxHeartbeats 500000
namespace JSP1045.Prym.MarkedSmoothing
open AlgebraicGeometry CategoryTheory Scheme Function Set Filter Topology
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems Betti
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Central Near WholeCover
open scoped unitInterval

variable {K : Hall} {X : SNC K.A} {ι : Type} {z : ι → (SFT.base (Sp K.A) ⟶ X.U)}
    {N : ℕ} (Z : MarkedSmoothing X z N) (F : WholeCover Z.W Z.u Z.C)
    (E : Z.Split)
    {J : Ribbon Z.C.forget.pt (Near.time Z.C)}
    (W : Windows F.curve.π.pt F.flip.hom.pt J)
    {B : Type} [TopologicalSpace B] {u v : B}
    (f : C(B,(Sp Z.B.A).pt ℂ)) (γ : Path u v)

abbrev centralView (J : Ribbon Z.C.forget.pt (Near.time Z.C)) (i : I) (w : (Sp Z.B.A).pt ℂ) :=
  (total (X := Z.Z.U) E Z.reg).pt w ≃ₜ punct (F.proj (slice J i)) (Z.deleted F (slice J i))

structure AtCut (i : I) where
  P : Z.endCut F i J
  l : C(P.A,W.Z)
  edge : AtEnd P.clock W.r W.b i l
  loc : ∀ x, W.loc (l x) = F.above (slice J i) x.val
  base : ∀ x, W.b (l x) = i

theorem atCut (dim : ∀ x, X.U.π.rdim x = 1) (del : W.Deletes (Z.retained F)) (i : I) :
    Nonempty (Z.AtCut F W i) := by
  obtain ⟨p,l,e,r,q⟩ := Z.actual_endpoint F W dim del i
  exact ⟨p,l,e,r,q⟩

lemma invol_section {b : (Sp (MvPolynomial Z.C.ι Z.J.E)).pt ℂ} {y : Z.C.forget.An b}
    (a : SectionAt (W := Z.W) y) : Involutive (F.exchange a) :=
  graphDeck_sq a.j (F.deckAt b) F.deck_axis (F.deck_invol b)

theorem marked_track [StiffGeometry] (dim : ∀ x, X.U.π.rdim x = 1)
    (del : W.Deletes (Z.retained F)) (eq : ∀ i, Z.pointBase (J.j (i,0)) = f (γ i))
    {T : Set ℂ} (mot : Motion W.r W.b T) (ht : T ∈ 𝓝 (0 : ℂ))
    (A : Z.AtCut F W 0) (D : Z.AtCut F W 1)
    (g : Z.centralView F E J 0 (f u)) (k : Z.centralView F E J 1 (f v))
    (hg : ∀ w, Z.Reflects F E (F.above (slice J 0) (g w).val) w.val)
    (hk : ∀ w, Z.Reflects F E (F.above (slice J 1) (k w).val) w.val)
    (P : Z.endCut F 0 J) (Q : Z.endCut F 1 J)
    {V U : Set ℂ} (hv : V ∈ 𝓝 (0 : ℂ)) (hu : U ∈ 𝓝 (0 : ℂ)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (L : P.Comparison V ε) (R : Q.Comparison U ε)
      (y : H (F.proj (slice J 0)) ε) (y' : H (F.proj (slice J 1)) ε)
      (x : (pair (glue (X := Z.Z.U) E Z.reg)).HB (f u) ℚ 1),
      Across A.edge.over D.edge.over (A.P.cut ε y) (D.P.cut ε y') →
      L.Rel y (moved E Z.reg (f u) g x) →
      R.Rel y' (moved E Z.reg (f v) k ((Z.split_stable E dim f).rel.tr ℚ 1 (.mk γ) x)) := by
  have := F.separated
  have ex := Z.central_trace F E W f γ eq del
  let j := ex.choose
  have hj := ex.choose_spec
  have ea := Z.trace_end F E (slice J 0) W f γ j hj 0 u γ.source g hg A.P A.l A.edge.over A.loc A.base
  have eb := Z.trace_end F E (slice J 1) W f γ j hj 1 v γ.target k hk D.P D.l D.edge.over D.loc D.base
  have d := Z.bar_dim dim
  have result := (Z.split_stable E dim f).motion (P := A.P) (Q := D.P) (a := A.l) (b := D.l) γ g k A.edge D.edge.over j ea eb
    (F.nodal _ d) (F.nodal _ d)
    (Z.invol_section F _) (F.exchange_proj _) (F.exchange_chart _ d)
    (Z.invol_section F _) (F.exchange_proj _) (F.exchange_chart _ d)
    mot ht P Q hv hu
  exact result

end JSP1045.Prym.MarkedSmoothing
#print axioms JSP1045.Prym.MarkedSmoothing.marked_track
