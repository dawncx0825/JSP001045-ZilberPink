import JSP1045.PrymNearEndAxis
import JSP1045.PrymNearEndCut
import JSP1045.PrymNearEndMap
import JSP1045.PrymNearView

/-! The actual time section produces the required full endpoint of the
cut family, with exactly the specified boundary nodes deleted. -/
noncomputable section
set_option maxHeartbeats 320000
namespace JSP1045.Prym.MarkedSmoothing
open AlgebraicGeometry CategoryTheory Scheme Function Set
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems Betti
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Central Near WholeCover
open scoped unitInterval

variable {K : Hall} {X : SNC K.A} {ι : Type} {z : ι → (SFT.base (Sp K.A) ⟶ X.U)}
    {N : ℕ} (Z : MarkedSmoothing X z N) (F : WholeCover Z.W Z.u Z.C)
    {J : Ribbon Z.C.forget.pt (Near.time Z.C)} (W : Windows F.curve.π.pt F.flip.hom.pt J)

abbrev endCut (i : I) (J : Ribbon Z.C.forget.pt (Near.time Z.C)) :=
  Corners (F.proj (slice J i)) (F.exchange (slice J i)) (Z.deleted F (slice J i))
    (F.singular (slice J i))

theorem actual_endpoint (dim : ∀ x, X.U.π.rdim x = 1)
    (del : W.Deletes (Z.retained F)) (i : I) :
    ∃ P : Z.endCut F i J, ∃ l : C(P.A,W.Z), AtEnd P.clock W.r W.b i l ∧
      (∀ x, W.loc (l x) = F.above (slice J i) x.val) ∧ (∀ x, W.b (l x) = i) := by
  let a := slice J i
  have fix (v : F.disk a) (h : v ∈ F.singular a) :
      F.proj a v = 0 ∧ F.flip.hom.pt (F.above a v) = F.above a v := by
    have he := (F.endpoint J i).time_eq v (by rw [show F.proj a v = 0 from h.1,norm_zero];exact J.pos)
    exact ⟨h.1,F.fixed_node (he.trans h.1) h.2⟩
  obtain ⟨P,eq⟩ := (F.endpoint J i).corners del (fun _ => Iff.rfl)
    (F.singular_finite a (Z.bar_dim dim)) (Z.deleted_sub F a) fix
  exact ⟨P,(F.endpoint J i).at_end P eq⟩

end JSP1045.Prym.MarkedSmoothing
#print axioms JSP1045.Prym.MarkedSmoothing.actual_endpoint
