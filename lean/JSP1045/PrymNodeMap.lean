import JSP1045.PrymNodeLocal
import JSP1045.PrymForget

/-! Forgetting additional nodes in the category of arithmetic panels. -/
noncomputable section
namespace JSP1045.HallTile
open AlgebraicGeometry CategoryTheory Function Module SFT
open OAI.NumberTheory.Transcendence Groups Cell PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open BettiFrame BettiFrame.Family

variable {H K : Hall} {I : Type} [Finite I] {n l : Type} [Fintype n] [Fintype l]
    [DecidableEq n] [DecidableEq l]
    {P : SNC H.A} {z : I → (SFT.base (Sp H.A) ⟶ P.U)}
    {m : Marking H n (P.U.markCell z) 1}
    {d : Basis n H.A ((P.U.markCell z).HN 1)} {V : Panel 2 H n}
    {R : SNC K.A} {A : SchFT K.A} {b : A ⟶ R.U}
    {k : Marking K l (Cell.pair b) 1}
    {d' : Basis l K.A ((Cell.pair b).HN 1)} {M : Panel 2 K l}

set_option maxHeartbeats 250000
theorem pull_any {X : Cell (SchFT H.A)} {Y : Cell (SchFT K.A)}
    {r : Marking H n X 1} {f : Basis n H.A (X.HN 1)}
    (cx : Compatible X) (frame : r.DefinesPeriodFrame f V)
    (e : Pass K H) {a : Along Y X (Sp.map e.ψ)} (ca : a.IsCart) :
    ∃ (q : Marking K n Y 1) (b : Basis n K.A (Y.HN 1)),
      q.DefinesPeriodFrame b (V.pull e) := by
  let := inputMixed
  let := inputLog
  let := MarkArtin.laws
  let := @MetricVelocity.of_prerequisites MarkArtin.kit
  exact slice_base_frame cx frame e ca (Prym.base_change (K := H) (H := K) ca cx 1)

theorem pull_marked (frame : m.DefinesPeriodFrame d V) (e : Pass K H)
    (a : Cart (Sp.map e.ψ) R.U P.U) {x : I → (SFT.base (Sp K.A) ⟶ R.U)}
    (hx : ∀ i, (Cart.base _).Comm a (x i) (z i)) :
    ∃ (r : Marking K n (R.U.markCell x) 1) (f : Basis n K.A ((R.U.markCell x).HN 1)),
      r.DefinesPeriodFrame f (V.pull e) := by
  obtain ⟨u,hu⟩ := markMap_square_cart _ a hx
  exact pull_any (Y := R.U.markCell x) (compatible P z) frame e (Along.isCart_pairCart hu)

theorem epi_any {X Y : Cell (SchFT K.A)}
    {r : Marking K n Y 1} {q : Marking K l X 1}
    {f : Basis n K.A (Y.HN 1)} {d₀ : Basis l K.A (X.HN 1)}
    {U : Panel 2 K n}
    (other : q.DefinesPeriodFrame d₀ M) (frame : r.DefinesPeriodFrame f U)
    (u : Y ⟶ X) (sur : Surjective (pullB (K.seat (K.loc K.zero)) ℚ 1 u)) :
    ∃ p : M.Map U, p.Epi := by
  let := inputMixed
  let := MarkArtin.laws
  let := MarkArtin.maps
  obtain ⟨p,hp,-⟩ := slice_surjection other frame u (fun _ => slice_keeps _ _ u) K.zero sur
  exact ⟨p,hp⟩

theorem framed_forget (frame : m.DefinesPeriodFrame d V)
    (other : k.DefinesPeriodFrame d' M) (e : Pass K H)
    (a : Cart (Sp.map e.ψ) R.U P.U) (y : I → (SFT.base (Sp K.A) ⟶ A))
    (hx : ∀ i, (Cart.base _).Comm a (y i ≫ b) (z i))
    (inj : Injective ((markMap y).an (K.seat (K.loc K.zero))))
    [DiscreteTopology (A.pt (K.seat (K.loc K.zero)))] :
    ∃ p : M.Map (V.pull e), p.Epi := by
  obtain ⟨r,f,hr⟩ := pull_marked frame e a hx
  have w : markMap y ≫ b = markMap (fun i => y i ≫ b) ≫ 𝟙 R.U := by
    rw [markMap_comp,Category.comp_id]
  exact epi_any other hr (pairMap _ _ _ _ w) (Prym.forget_nodes _ ℚ _ w inj)

end JSP1045.HallTile
#print axioms JSP1045.HallTile.framed_forget
