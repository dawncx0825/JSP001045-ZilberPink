import JSP1045.PrymVanBranch
import JSP1045.PrymVanMatrix

/-! Full matrix span for the varying part of the first cohomology of
the double covers in the geometric linear system. -/
noncomputable section
namespace JSP1045.Prym.BranchSystem
open AlgebraicGeometry CategoryTheory Scheme Set Filter Topology Matrix
open OAI.NumberTheory.Transcendence Analytic Betti Curves MumfordTate.M
open DoubleCover Vanishing

variable {R : Type} [CommRing R] {X : SchFT R} {Y : SchFT ℂ}
    {L : X.X.Line} {s h : X.X.Raw} (W : BranchSystem L s h X.π)
    {σ : R →+* ℂ} (b : SFT.Cart (Sp.map σ) Y X)
    (D : W.system) (u v : W.ι → ℂ) {i : W.ι} (hi : v i ≠ 0)
    [Smooth X.π] [IsLocallyNoetherian X.X] [IsProper X.π]

abbrev deck : Deck (W.splitPacket b D u v hi) :=
  DoubleCover.deck W.w X.π (Sp.pt σ) D (split i u v hi) (W.splitPacket b D u v hi)
    (fun _ => rfl)

lemma deckAmbient : (W.deck b D u v hi).Ambient :=
  DoubleCover.ambient W.w X.π (Sp.pt σ) D (split i u v hi) (W.splitPacket b D u v hi)
    (fun _ => rfl) (W.fiber_slc b D _)

theorem packetH1 [Connectivity] (hd : ∀ x, X.π.rdim x = 1) (p : (W.pull b.pb).Linked u v) :
    PencilH1 (W.splitPacket b D u v hi) 0 (W.nodes b D u v hi) := by
  have : Smooth Y.π := MorphismProperty.of_isPullback b.pb inferInstance
  have : IsProper Y.π := MorphismProperty.of_isPullback b.pb inferInstance
  have hdY (y) := (Hom.rdim_baseChange b.pb y).trans (hd _)
  obtain ⟨-,fin,coprime,dim⟩ := W.realize b hd p.toPencil
  exact DoubleCover.pencil W.w X.π (Sp.pt σ) D (split i u v hi) (W.splitPacket b D u v hi)
    (fun _ => rfl) 0 u v W.gen.reg (split_line i u v hi) (W.isPencil b D u v hi hd p)
    (path_split (W := W.pull b.pb) (u := u) (v := v) (i := i) hdY hi) dim fin coprime

def rescale (hd : ∀ x, X.π.rdim x = 1) (p : (W.pull b.pb).Linked u v) :
    Rescale (W.deck b D u v hi) (W.splitPacket b D u v hi) 0 := by
  have : Smooth Y.π := MorphismProperty.of_isPullback b.pb inferInstance
  have : IsProper Y.π := MorphismProperty.of_isPullback b.pb inferInstance
  have hdY (y) := (Hom.rdim_baseChange b.pb y).trans (hd _)
  exact DoubleCover.rotation W.w X.π (Sp.pt σ) D (split i u v hi) (W.splitPacket b D u v hi)
    0 u v (fun _ => rfl) (split_line i u v hi) (p.direction_good hdY hi)

theorem span [Connectivity] (hd : ∀ x, X.π.rdim x = 1)
    (p : (W.pull b.pb).Linked u v) (a : (W.splitPacket b D u v hi).good)
    {n : Type} [Fintype n] [DecidableEq n]
    (e : kernel (W.splitPacket b D u v hi) a ≃ₗ[ℚ] (n → ℚ)) (A : πpath a a → Matrix n n ℚ)
    (rep : ∀ q x, A q *ᵥ e x = e (action q x)) :
    Submodule.span ℂ (range (fun q => (A q).map (algebraMap ℚ ℂ))) = ⊤ := by
  cases isEmpty_or_nonempty n with
  | inl h => exact top_unique fun M _ => (show (0 : Matrix n n ℂ) = M from Subsingleton.elim ..) ▸
      Submodule.zero_mem _
  | inr h =>
    exact (W.packetH1 b D u v hi hd p).matrix_span (W.rescale b D u v hi hd p)
      (W.deckAmbient b D u v hi) e A rep

end JSP1045.Prym.BranchSystem
#print axioms JSP1045.Prym.BranchSystem.span
