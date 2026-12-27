import JSP1045.PrymDivTransfer
import JSP1045.PrymNode

/-! Local coordinate replacement for the smoothing. The determinant
condition is exactly invertibility of two and the smoothing coefficient.
The proof uses equality of the two generated ideals at a node. -/
noncomputable section
set_option maxHeartbeats 60000
namespace JSP1045.Prym.Quad
open AlgebraicGeometry CategoryTheory Limits Scheme
open OAI.NumberTheory.Transcendence

variable {R : Type} [CommRing R] {s t h v w : R}

lemma quad_sing [IsLocalRing R] (ht : ¬ IsUnit t) (hs : ¬ IsUnit s) :
    ¬ IsUnit (s ^ 2 - t * h - t ^ 2 * v) := by
  let I := IsLocalRing.maximalIdeal R
  have a : t ∈ I := ht
  have b : s ∈ I := hs
  exact I.sub_mem (I.sub_mem (I.pow_mem_of_mem b 2 (by decide)) (I.mul_mem_right h a))
    (I.mul_mem_right v (I.pow_mem_of_mem a 2 (by decide)))

lemma triple_proper [IsLocalRing R] (ht : ¬ IsUnit t) (hs : ¬ IsUnit s) (hw : ¬ IsUnit w) :
    Ideal.span (Set.range (Sum.elim (pair t s) (oneCoord w))) ≠ ⊤ := by
  have h : Ideal.span (Set.range (Sum.elim (pair t s) (oneCoord w))) ≤
      IsLocalRing.maximalIdeal R := by
    rw [Ideal.span_le,Set.range_subset_iff]
    rintro ((_ | _) | _)
    · exact ht
    · exact hs
    · exact hw
  exact ne_top_of_le_ne_top (Ideal.IsMaximal.ne_top (IsLocalRing.maximalIdeal.isMaximal R)) h

lemma node_switch (h2 : IsUnit (2 : R)) (hu : IsUnit (h + t * v)) (s w : R) :
    Ideal.span (Set.range (Sum.elim (oneCoord (w^2 - (s^2 - t*h - t^2*v)))
      (pair (w-s) (w+s)))) =
    Ideal.span (Set.range (Sum.elim (pair t s) (oneCoord w))) := by
  let F := w^2 - (s^2 - t*h - t^2*v)
  have e : F = (w-s)*(w+s) + t*(h+t*v) := by dsimp [F]; ring
  apply le_antisymm
  · let I := Ideal.span (Set.range (Sum.elim (pair t s) (oneCoord w)))
    have ht : t ∈ I := Ideal.subset_span ⟨Sum.inl (Sum.inl ()),rfl⟩
    have hs : s ∈ I := Ideal.subset_span ⟨Sum.inl (Sum.inr ()),rfl⟩
    have hw : w ∈ I := Ideal.subset_span ⟨Sum.inr (),rfl⟩
    rw [Ideal.span_le,Set.range_subset_iff]
    rintro (_ | (_ | _))
    · change F ∈ I
      rw [e]
      exact I.add_mem (I.mul_mem_right _ (I.sub_mem hw hs)) (I.mul_mem_right _ ht)
    · exact I.sub_mem hw hs
    · exact I.add_mem hw hs
  · let I := Ideal.span (Set.range (Sum.elim (oneCoord F) (pair (w-s) (w+s))))
    have hf : F ∈ I := Ideal.subset_span ⟨Sum.inl (),rfl⟩
    have ha : w-s ∈ I := Ideal.subset_span ⟨Sum.inr (Sum.inl ()),rfl⟩
    have hb : w+s ∈ I := Ideal.subset_span ⟨Sum.inr (Sum.inr ()),rfl⟩
    rw [Ideal.span_le,Set.range_subset_iff]
    rintro ((_ | _) | _)
    · change t ∈ I
      apply (I.mul_unit_mem_iff_mem hu).mp
      rw [← add_sub_cancel_left ((w-s)*(w+s)) (t*(h+t*v)),← e]
      exact I.sub_mem hf (I.mul_mem_right _ ha)
    · change s ∈ I
      apply (I.unit_mul_mem_iff_mem h2).mp
      rw [show 2*s = (w+s)-(w-s) by ring]
      exact I.sub_mem hb ha
    · change w ∈ I
      apply (I.unit_mul_mem_iff_mem h2).mp
      rw [show 2*w = (w+s)+(w-s) by ring]
      exact I.add_mem hb ha

end JSP1045.Prym.Quad
#print axioms JSP1045.Prym.Quad.node_switch
