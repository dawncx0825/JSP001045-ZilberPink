import JSP1045.GroupGeometry

/-! A finite addition test for the dimension of a containing torsion coset. -/
noncomputable section
namespace JSP1045
open AlgebraicGeometry Set OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG

variable {G : AGp (Sp ℂ)} (d : G.SemiData)
variable {S A : Set (Points d)}

theorem dim_translate (S : Set (Points d)) (x : Points d) :
    dimZ ((fun a => a + x) '' S) = dimZ S := by
  have h := dimZ_image_le (translate_morph d (-x)) ((fun a => a + x) '' S)
  rw [image_image] at h
  have e : (fun a : Points d => a + x + -x) = id := by ext; simp
  rw [e, image_id] at h
  exact (dimZ_image_le (translate_morph d x) _).antisymm h

theorem closed_translate (h : ZC S) (x : Points d) : ZC ((fun a => a + x) '' S) := by
  have e : (fun a => a + x) '' S = (fun a => a + -x) ⁻¹' S := by
    ext y
    constructor
    · rintro ⟨u,hu,rfl⟩
      simpa using hu
    · intro hy
      exact ⟨y + -x,hy,by simp⟩
  rw [e]
  exact h.preimage (translate_morph d (-x))

/-- No inversion assumption is needed for a closed irreducible submonoid. -/
theorem subgroup_of_add (hi : ZI S) (hc : ZC S) (hz : 0 ∈ S)
    (ha : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) :
    ∃ K : AddSubgroup (Points d), (K : Set (Points d)) = S := by
  have hn : ∀ x ∈ S, -x ∈ S := by
    intro x hx
    have e := hi.eq_of_dimZ (hi.nonempty.image (fun y => y + x))
      (closed_translate d hc x) (image_subset_iff.mpr fun y hy => ha y hy x hx)
      (dim_translate d S x).ge
    obtain ⟨y,hy,he⟩ := (show 0 ∈ (fun y => y + x) '' S by rw [e]; exact hz)
    have : y = -x := eq_neg_of_add_eq_zero_left he
    exact this ▸ hy
  exact ⟨{ carrier := S, zero_mem' := hz,
           add_mem' := fun {x y} hx hy => ha x hx y hy, neg_mem' := fun {x} => hn x },rfl⟩

/-- Raw sums, with no Zariski closure in the recursion. -/
def sums (H : AddSubgroup (Points d)) (A : Set (Points d)) : ℕ → Set (Points d)
  | 0 => H
  | n+1 => sumImage d (sums H A n) A

variable (H : AddSubgroup (Points d))

theorem sums_step {n : ℕ} {x y : Points d} (hx : x ∈ sums d H A n) (hy : y ∈ A) :
    x + y ∈ sums d H A (n+1) := ⟨(x,y),⟨hx,hy⟩,rfl⟩

theorem sums_mono (h0 : 0 ∈ A) : Monotone (sums d H A) := by
  apply monotone_nat_of_le_succ
  intro n x hx
  simpa using sums_step d H hx h0

theorem sums_base (h0 : 0 ∈ A) (n : ℕ) : (↑H : Set (Points d)) ⊆ sums d H A n :=
  sums_mono d H h0 (Nat.zero_le n)

theorem sums_irreducible (hi : ZI (H : Set (Points d))) (hA : ZI A) (n : ℕ) :
    ZI (sums d H A n) := by
  induction n with
  | zero => exact hi
  | succ n ih => exact sum_zi d ih hA

theorem sums_add_mem {n : ℕ} {x h : Points d} (hx : x ∈ sums d H A n) (hh : h ∈ H) :
    x + h ∈ sums d H A n := by
  induction n generalizing x with
  | zero => exact H.add_mem hx hh
  | succ n ih =>
    obtain ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩ := hx
    change a + b + h ∈ _
    rw [add_right_comm]
    exact sums_step d H (ih ha) hb

theorem stable_sum_subgroup {n : ℕ} (hi : ZI (H : Set (Points d))) (hA : ZI A)
    (h0 : 0 ∈ A) (he : sums d H A (n+1) ⊆ zcl (sums d H A n)) :
    ∃ K : AddSubgroup (Points d), (K : Set (Points d)) = zcl (sums d H A n) := by
  let L := sums d H A n
  have step : ∀ y ∈ A, ∀ x ∈ zcl L, x + y ∈ zcl L := by
    intro y hy
    exact zcl_minimal (show L ⊆ (fun a => a + y) ⁻¹' zcl L from
      fun _ hx => he (sums_step d H hx hy)) (zc_zcl.preimage (translate_morph d y))
  have aux : ∀ m, ∀ y ∈ sums d H A m, ∀ x ∈ zcl L, x + y ∈ zcl L := by
    intro m
    induction m with
    | zero =>
      intro y hy
      exact zcl_minimal (show L ⊆ (fun a => a + y) ⁻¹' zcl L from
        fun _ hx => subset_zcl (sums_add_mem d H hx hy)) (zc_zcl.preimage (translate_morph d y))
    | succ m ih =>
      rintro _ ⟨⟨b,c⟩,⟨hb,hc⟩,rfl⟩ x hx
      change x + (b + c) ∈ _
      rw [← add_assoc]
      exact step c hc _ (ih b hb x hx)
  refine subgroup_of_add d (sums_irreducible d H hi hA n).zcl zc_zcl
    (subset_zcl (sums_base d H h0 n H.zero_mem)) ?_
  intro x hx y hy
  rw [add_comm]
  exact zcl_minimal (show L ⊆ (fun a => a + x) ⁻¹' zcl L from
    fun a ha => by change a + x ∈ zcl L; rw [add_comm]; exact aux n a ha x hx)
    (zc_zcl.preimage (translate_morph d x)) hy

/-- A plateau occurs by the ambient dimension, even for a zero-dimensional group. -/
theorem sums_plateau (A : Set (Points d)) :
    ∃ n ≤ dimZ (univ : Set (Points d)),
      dimZ (sums d H A (n+1)) ≤ dimZ (sums d H A n) := by
  let N := dimZ (univ : Set (Points d))
  by_contra! h
  have inc (m : ℕ) (hm : m ≤ N + 1) : m ≤ dimZ (sums d H A m) := by
    induction m with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have le : k ≤ N := Nat.le_of_succ_le_succ hm
      exact (ih (le.trans (Nat.le_succ _))).trans_lt (h k le)
  exact Nat.not_succ_le_self N ((inc (N+1) le_rfl).trans (dimZ_mono (subset_univ _)))

/-- There is an algebraic connected subgroup containing all the generators,
of dimension bounded by a *single*, explicitly bounded sum image. -/
theorem sums_hull (hi : ZI (H : Set (Points d))) (hA : ZI A) (h0 : 0 ∈ A) :
    ∃ K : AddSubgroup (Points d), ZC (K : Set (Points d)) ∧
      ZI (K : Set (Points d)) ∧ H ≤ K ∧ A ⊆ (K : Set (Points d)) ∧
      dimZ (K : Set (Points d)) ≤ dimZ (sums d H A (dimZ (univ : Set (Points d)))) := by
  obtain ⟨n,hn,hp⟩ := sums_plateau d H A
  have eq : zcl (sums d H A n) = zcl (sums d H A (n+1)) := by
    apply (sums_irreducible d H hi hA (n+1)).zcl.eq_of_dimZ
      ((sums_irreducible d H hi hA n).nonempty.mono subset_zcl) zc_zcl
      (zcl_mono (sums_mono d H h0 (Nat.le_succ _)))
    simpa only [dimZ_zcl] using hp
  have he : sums d H A (n+1) ⊆ zcl (sums d H A n) := by rw [eq]; exact subset_zcl
  obtain ⟨K,hK⟩ := stable_sum_subgroup d H hi hA h0 he
  refine ⟨K, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hK]; exact zc_zcl
  · rw [hK]; exact (sums_irreducible d H hi hA n).zcl
  · change (↑H : Set (Points d)) ⊆ ↑K
    rw [hK]
    exact (sums_base d H h0 n).trans subset_zcl
  · rw [hK]
    intro x hx
    apply he
    simpa using sums_step d H (sums_base d H h0 n H.zero_mem) hx
  · rw [hK, dimZ_zcl]
    exact dimZ_mono (sums_mono d H h0 hn)

def centered (U : Set (Points d)) (w : Points d) : Set (Points d) :=
  (fun x => x + -w) '' U

/-- For any torsion translate of H meeting U, a dimension bound on the indicated
sum image suffices to bound the minimum torsion-coset dimension of U. -/
theorem cosetDim_le_sum {U : Set (Points d)} (hu : ZI U)
    (hc : ZC (H : Set (Points d))) (hk : @IsConnected _ (zar (Points d)) (H : Set (Points d)))
    {t w : Points d} (ht : ∃ n : ℕ, 0 < n ∧ n • t = 0) (hw : w ∈ U)
    (ha : w ∈ (fun x => x + t) '' (H : Set (Points d))) :
    cosetDim d U ≤ dimZ (sums d H (centered d U w) (dimZ (univ : Set (Points d)))) := by
  have he : 0 ∈ centered d U w := ⟨w,hw,by simp⟩
  obtain ⟨K,ck,ik,le,sub,bound⟩ := sums_hull d H (connected_subgroup_zi d H hc hk)
    (hu.image (translate_morph d (-w))) he
  have kc : @IsConnected _ (zar (Points d)) (K : Set (Points d)) := by
    let : TopologicalSpace (Points d) := zar (Points d)
    have v : IsIrreducible (K : Set (Points d)) := ik
    exact v.isConnected
  have tk : torsionCoset d ((fun x => x + t) '' (K : Set (Points d))) :=
    ⟨K,ck,kc,t,ht,rfl⟩
  refine (cosetDim_le d tk ?_).trans ((dim_translate d _ _).le.trans bound)
  obtain ⟨b,hb,rfl⟩ := ha
  intro x hx
  have hK : x + -(b + t) ∈ K := sub ⟨x,hx,rfl⟩
  exact ⟨_,K.add_mem hK (le hb),by simp only [add_assoc, neg_add_cancel, add_zero]⟩

end JSP1045
