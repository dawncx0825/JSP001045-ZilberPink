import JSP1045.PrymDivZeroForm
import JSP1045.SpreadEmbedding
import JSP1045.PrymFilPotential
import JSP1045.PrymNearSheets
import JSP1045.PrymDivCentralCart

/-! A fixed list of global functions on one affine window separates
the geometric nodes in that window, for every field embedding. -/
noncomputable section
set_option maxHeartbeats 155000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Scheme Set Function
open OAI.NumberTheory.Transcendence

lemma raw_extend {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j] (f : X.Raw)
    (h : X.RegOn ⊤ f) :
    ∃ g : Y.Raw, Y.RegOn j.opensRange g ∧ j.rawMap g = f := by
  obtain ⟨s,hs⟩ := Scheme.RegOn.exists_section (U := ⊤) h
  obtain ⟨u,hu⟩ := open_lift j s
  refine ⟨Y.rawOf _ u,Y.regOn_rawOf _ u,?_⟩
  funext x
  have e : j x ∈ j.opensRange := ⟨x,rfl⟩
  rw [j.rawMap_apply,Y.rawOf_apply u e,hu x]
  exact hs x trivial

lemma separate_raw {X Y S : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j]
    (p : Y ⟶ S) [IsAffine X] [IsAffine S] [LocallyOfFiniteType p] :
    ∃ (I : Type) (_ : Fintype I) (g : I → Y.Raw),
      (∀ i, Y.RegOn j.opensRange (g i)) ∧
      ∀ (x y : Y.pt ℂ), x.support ∈ j.opensRange → y.support ∈ j.opensRange →
        p.pt x = p.pt y → (∀ i, x.eval (g i) = y.eval (g i)) → x = y := by
  classical
  obtain ⟨I,fi,a,h,ha⟩ := exists_isClosedImmersion_affineSpace (j ≫ p)
  let f (i : I) := a.rawMap (AffineSpace.raw S i)
  have r (i : I) : X.RegOn ⊤ (f i) := fun x _ => (AffineSpace.regAt_raw _ _).map a x
  choose g hg e using fun i => raw_extend j (f i) (r i)
  refine ⟨I,Fintype.ofFinite _,g,hg,?_⟩
  intro x y hx hy t q
  obtain ⟨v,rfl⟩ := (pt.mem_range_pt_iff j x).mpr hx
  obtain ⟨w,rfl⟩ := (pt.mem_range_pt_iff j y).mpr hy
  apply congrArg j.pt
  apply a.pt_injective
  apply AffineSpace.pt_ext_raw
  · rw [← pt.pt_comp,← pt.pt_comp,h,pt.pt_comp,pt.pt_comp]
    exact t
  intro i
  have b := q i
  rw [pt.eval_pt,pt.eval_pt,e] at b
  rw [pt.eval_pt,pt.eval_pt]
  exact b

theorem window_coordinates {K : Type} [Field K] (X : SchFT K)
    (V : X.X.Opens) (h : IsAffineOpen V) :
    ∃ (I : Type) (_ : Fintype I) (g : I → X.X.Raw),
      (∀ i, X.X.RegOn V (g i)) ∧
      ∀ (x y : X.X.pt ℂ), x.support ∈ V → y.support ∈ V →
        X.π.pt x = X.π.pt y → (∀ i, x.eval (g i) = y.eval (g i)) → x = y := by
  let : IsAffine V := h
  simpa only [Scheme.Opens.opensRange_ι] using separate_raw V.ι X.π

def words {R I : Type} [CommRing R] (g : I → R) (n : ℕ) (w : Fin n → Option I) : R :=
  ∏ i, (w i).elim 1 g

lemma words_eval {R I : Type} [CommRing R] (g : I → R) (n : ℕ) (w : Fin n → Option I)
    (f : R →+* ℂ) : f (words g n w) = words (f ∘ g) n w := by
  rw [words,words,map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases w i with
  | none => exact map_one f
  | some _ => rfl

lemma words_regular {Y : Scheme.{0}} {V : Y.Opens} {I : Type}
    (g : I → Y.Raw) (h : ∀ i, Y.RegOn V (g i))
    (n : ℕ) (w : Fin n → Option I) : Y.RegOn V (words g n w) := by
  classical
  unfold words
  generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty];exact Y.regOn_one _
  | @insert x t e ih =>
    rw [Finset.prod_insert e]
    apply Scheme.RegOn.mul _ ih
    cases w x with
    | none => exact Y.regOn_one _
    | some i => exact h i

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.window_coordinates
#print axioms JSP1045.Prym.Graph.words_regular
end

/-! Bounded degree interpolation at nonsplit geometric points.
The functions are chosen over the original field, and only the
linear coefficients of their combinations depend on the embedding. -/
noncomputable section
set_option maxHeartbeats 175000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Scheme Set Function
open OAI.NumberTheory.Transcendence

section
variable {X I : Type} (g : X → I → ℂ) (m : X → ℂ)

def sample (n : ℕ) (w : Fin n → Option I) : X → ℂ :=
  fun x => m x * words (g x) n w
def sampled (n : ℕ) := Submodule.span ℂ (Set.range (sample g m n))

lemma sampled.mul {n : ℕ} {u : X → ℂ} (hu : u ∈ sampled g m n) (j : Option I) :
    (fun x => j.elim 1 (g x) * u x) ∈ sampled g m (n+1) := by
  let f := LinearMap.mulLeft ℂ (fun x => j.elim 1 (g x))
  have h : sampled g m n ≤ (sampled g m (n+1)).comap f := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨w,rfl⟩
    apply Submodule.mem_comap.mpr
    apply Submodule.subset_span
    refine ⟨Fin.cons j w,?_⟩
    funext x
    change m x * words (g x) _ _ = j.elim 1 (g x) * (m x * words (g x) n w)
    simp only [words,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,mul_left_comm (m x)]
  exact h hu

lemma sampled.seed (n : ℕ) : m ∈ sampled g m n := by
  exact Submodule.subset_span ⟨fun _ => none,by ext; simp [sample,words]⟩

lemma sampled.up {n : ℕ} {u : X → ℂ} (hu : u ∈ sampled g m n) :
    u ∈ sampled g m (n+1) := by
  simpa using sampled.mul g m hu none

lemma separate_product (sep : ∀ x y, m x ≠ 0 → m y ≠ 0 → x ≠ y → ∃ j, g x j ≠ g y j)
    (x : X) (hx : m x ≠ 0) (s : Finset X) :
    ∃ v : X → ℂ, v ∈ sampled g m s.card ∧ v x ≠ 0 ∧ ∀ y ∈ s, y ≠ x → v y = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨m,sampled.seed g m _,hx,by simp⟩
  | @insert y s e ih =>
    rw [Finset.card_insert_of_notMem e]
    obtain ⟨v,hv,u,h⟩ := ih
    by_cases ey : y = x
    · subst y
      exact ⟨v,sampled.up g m hv,u,by simpa using h⟩
    by_cases k : m y = 0
    · have hy : v y = 0 := by
        have l : sampled g m s.card ≤ LinearMap.ker (LinearMap.proj y : (X → ℂ) →ₗ[ℂ] ℂ) := by
          refine Submodule.span_le.mpr ?_
          rintro _ ⟨w,rfl⟩
          exact LinearMap.mem_ker.mpr (by simp [sample,k])
        exact l hv
      refine ⟨v,sampled.up g m hv,u,?_⟩
      intro z hz ne
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact hy
      exact h _ hz ne
    obtain ⟨j,hj⟩ := sep x y hx k (Ne.symm ey)
    refine ⟨(fun z => g z j * v z) - g y j • v,
      (sampled g m _).sub_mem (sampled.mul g m hv (some j))
        ((sampled g m _).smul_mem _ (sampled.up g m hv)),?_,?_⟩
    · change g x j * v x - g y j * v x ≠ 0
      rw [← sub_mul]
      exact mul_ne_zero (sub_ne_zero.mpr hj) u
    intro z hz ne
    change g z j * v z - g y j * v z = 0
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact sub_self _
    rw [h _ hz ne,mul_zero,mul_zero,sub_zero]

theorem sampled_all [Finite X] (n : ℕ) (card : Nat.card X ≤ n)
    (sep : ∀ x y, m x ≠ 0 → m y ≠ 0 → x ≠ y → ∃ j, g x j ≠ g y j)
    (f : X → ℂ) (zero : ∀ x, m x = 0 → f x = 0) :
    f ∈ sampled g m n := by
  classical
  let := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card] at card
  have decomp : f = ∑ x, fun z => if z = x then f x else (0:ℂ) := by
    funext z
    simp [Finset.sum_apply]
  rw [decomp]
  refine Submodule.sum_mem _ fun x _ => ?_
  by_cases hx : m x = 0
  · simp only [zero x hx,ite_self]
    exact (sampled g m n).zero_mem
  obtain ⟨v,hv,u,h⟩ := separate_product g m sep x hx Finset.univ
  rw [Finset.card_univ] at hv
  have h' : v ∈ sampled g m n := by
    induction card with
    | refl => exact hv
    | step e ih => exact sampled.up g m ih
  have eq : (fun z => if z = x then f x else (0:ℂ)) = (f x / v x) • v := by
    funext y
    by_cases e : y = x
    · subst y
      simp [u]
    simp [e,h y (Finset.mem_univ _) e]
  rw [eq]
  exact (sampled g m n).smul_mem _ h'

end

theorem window_samples {K : Type} [Field K] (X : SchFT K)
    (V : X.X.Opens) (h : IsAffineOpen V) (n : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (g : I → X.X.Raw),
      (∀ i, X.X.RegOn V (g i)) ∧
      ∀ {N : Type} [Finite N], Nat.card N ≤ n →
      ∀ {b : (Sp K).pt ℂ} (p : N → X.pt b), Injective p →
      ∀ (m : N → ℂ), (∀ x, m x ≠ 0 → (p x).val.support ∈ V) →
      ∀ f : N → ℂ, (∀ x, m x = 0 → f x = 0) →
      f ∈ Submodule.span ℂ (range (fun i x => m x * (p x).val.eval (g i))) := by
  classical
  obtain ⟨I,fi,g,r,sep⟩ := window_coordinates X V h
  refine ⟨Fin n → Option I,inferInstance,words g n,words_regular g r n,?_⟩
  intro N _ card b p inj m t f z
  let G (x : N) : I → ℂ := (p x).val.eval ∘ g
  have eq : (fun i x => m x * (p x).val.eval (words g n i)) = sample G m n := by
    funext i x
    exact congrArg (m x * ·) (words_eval g n i (p x).val.eval)
  rw [eq]
  apply sampled_all G m n card _ f z
  intro x y hx hy ne
  by_contra! e
  exact ne (inj (Subtype.ext (sep _ _ (t x hx) (t y hy) ((p x).prop.trans (p y).prop.symm) e)))

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.window_samples
end

/-! The sampled sections supported at infinity vanish on the
interior nodes and realize all functions that vanish there. -/
noncomputable section
set_option maxHeartbeats 220000
namespace JSP1045.Prym.Central
open AlgebraicGeometry CategoryTheory Scheme SFT Set Function
open OAI.NumberTheory.Transcendence
open Graph
open scoped Classical

variable {T : Scheme.{0}} {X Y : SFT T} {L : Y.X.Line} {s : Y.X.Raw}
    (D : DoubleCover L (s^2)) (hs : L.Reg s) (t : T.pt ℂ)
    (i : X ⟶ Y) (E : DoubleCover (i.hom.lineMap L) ((i.hom.rawMap s)^2))
    {j : total (X := X) E (hs.pull i.hom) ⟶ total (X := Y) D hs}
    (h : Over D hs i.hom E j.hom)

set_option quotPrecheck false
local notation "N" => (nodes (X := Y) D hs).pt t
local notation "N₀" => (nodes (X := X) E (hs.pull i.hom)).pt t
local notation "J" => (glue (X := Y) D hs).an t
local notation "J₀" => (glue (X := X) E (hs.pull i.hom)).an t

lemma node_glue_injective : Injective ((glue (X := Y) D hs).an t) := by
  have := (excision D hs).closed
  have : IsClosedImmersion (node D hs) :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) (square D hs) inferInstance
  exact fun _ _ e => Subtype.ext ((node D hs).pt_injective (congrArg Subtype.val e))

include h in
lemma node_lift [IsOpenImmersion j.hom] (z : N) (x : X.pt t) (e : J z = i.an t x) :
    ∃ y : N₀, J z = i.an t (J₀ y) := by
  have hl : i ≫ left D hs = left E (hs.pull i.hom) ≫ j := SFT.Hom.ext' _ _ h.minus.symm
  have hr : i ≫ right D hs = right E (hs.pull i.hom) ≫ j := SFT.Hom.ext' _ _ h.plus.symm
  have eq : (left E (hs.pull i.hom)).an t x = (right E (hs.pull i.hom)).an t x := by
    have inj : Injective (j.an t) :=
      fun _ _ e => Subtype.ext (j.hom.pt_injective (congrArg Subtype.val e))
    apply inj
    have l : j.an t ((left E _).an t x) = (left D hs).an t (i.an t x) :=
      DFunLike.congr_fun (SFT.Hom.anSquare t hl) x
    have r : j.an t ((right E _).an t x) = (right D hs).an t (i.an t x) :=
      DFunLike.congr_fun (SFT.Hom.anSquare t hr) x
    rw [l,r,← e]
    exact DFunLike.congr_fun (SFT.an_comm t (aligned D hs)) z
  obtain ⟨y,hy⟩ := same_at_node E _ t x eq
  exact ⟨y,by rw [hy,e]⟩

variable {K : Type} [Field K] {P : SNC K} {φ : Sp K ⟶ T}
    {b : (Sp K).pt ℂ} (a : Cart φ P.bar Y)
    (u : Cart φ P.U X) (sq : u.Comm a P.j i) (hb : φ.pt b = t)

def nodeProjection (z : N) : P.bar.pt b := (a.ptHomeo hb).symm (J z)

def removed (z : N) : ℂ :=
  if (nodeProjection D hs t a hb z).val.support ∈ range P.j.hom then 0 else -2

include h sq in
lemma removed_zero [IsOpenImmersion j.hom] (z : N)
    (e : removed D hs t a hb z = 0) :
    ∃ y : N₀, J z = i.an t (J₀ y) := by
  have hp : (nodeProjection D hs t a hb z).val.support ∈ range P.j.hom := by
    by_contra m
    simp [removed,m] at e
  obtain ⟨x,hx⟩ := (P.j.ac_mem_range _).mpr hp
  apply node_lift D hs t i E h z (u.an hb x)
  exact (((a.ptHomeo hb).apply_symm_apply (J z)).symm.trans
    (congrArg (a.ptHomeo hb) hx.symm)).trans (DFunLike.congr_fun (sq.an hb) x)

lemma node_support (z : N) :
    ¬ IsUnit (a.hom.rawMap s (nodeProjection D hs t a hb z).val.support) := by
  let x := (left D hs).an t (J z)
  have r := (on_right D hs x).mp ⟨J z,(DFunLike.congr_fun (SFT.an_comm t (aligned D hs)) z).symm⟩
  have l := (on_left D hs x).mp ⟨J z,rfl⟩
  have e : (D.p.pt x.val).eval s = 0 := by
    have q : (D.p.pt x.val).eval s = -(D.p.pt x.val).eval s := r.symm.trans l
    linear_combination q / 2
  have p : D.p.pt x.val = (J z).val := by
    change D.p.pt ((bottom D hs).pt _) = _
    rw [← pt.pt_comp,bottom_p,pt.pt_id]
  rw [p] at e
  intro m
  let w := nodeProjection D hs t a hb z
  have q : a.hom.pt w.val = (J z).val :=
    congrArg Subtype.val ((a.ptHomeo hb).apply_symm_apply _)
  have h : w.val.eval (a.hom.rawMap s) = 0 := by rw [← pt.eval_pt,q,e]
  exact ((m.map w.val.evalOs).ne_zero) h

include h sq in
theorem removed_samples [Finite ((nodes (X := Y) D hs).pt t)] [IsOpenImmersion j.hom]
    (n : ℕ) (card : Nat.card N ≤ n)
    {V : P.bar.X.Opens} (cov : (Set.range P.j.hom)ᶜ ⊆ V)
    {I : Type} (g : I → P.bar.X.Raw)
    (generate : ∀ {N' : Type} [Finite N'], Nat.card N' ≤ n →
      ∀ {b : (Sp K).pt ℂ} (p : N' → P.bar.pt b), Injective p →
      ∀ (m : N' → ℂ), (∀ x, m x ≠ 0 → (p x).val.support ∈ V) →
      ∀ f : N' → ℂ, (∀ x, m x = 0 → f x = 0) →
      f ∈ Submodule.span ℂ (range (fun i x => m x * (p x).val.eval (g i)))) :
    ∀ χ : N → ℚ, (∀ z y, J z = i.an t (J₀ y) → χ z = 0) →
      algebraMap ℚ ℂ ∘ χ ∈ Submodule.span ℂ
        (range (fun w z => removed D hs t a hb z * (nodeProjection D hs t a hb z).val.eval (g w))) := by
  intro χ zero
  have mono : Injective (nodeProjection D hs t a hb) :=
    (a.ptHomeo hb).symm.injective.comp (node_glue_injective D hs t)
  refine generate card _ mono (removed D hs t a hb) (fun z hz => cov ?_) _ ?_
  · intro m
    exact hz (by simp [removed,m])
  intro z hz
  obtain ⟨y,hy⟩ := removed_zero D hs t i E h a u sq hb z hz
  exact (congrArg (algebraMap ℚ ℂ) (zero z y hy)).trans (map_zero _)

end JSP1045.Prym.Central
#print axioms JSP1045.Prym.Central.removed_samples
end

