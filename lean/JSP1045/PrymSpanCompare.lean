import JSP1045.PrymSpanSlice
import JSP1045.PrymNearNatural
import JSP1045.PrymNearbyMinus

/-! In actual comparison coordinates the span of Sees is the graph
of an epimorphism with the two required kernel bounds. -/
noncomputable section
set_option maxHeartbeats 320000
namespace JSP1045.Prym.Near.Corners.Comparison
open Matrix Function Set
open OAI.NumberTheory.Transcendence Betti
local notation "L" => ℚ_[2]
local notation "ρ" => algebraMap ℚ L

variable {X : Type} [TopologicalSpace X] [T2Space X] {p : C(X,ℂ)} {d : C(X,X)}
    {D N : Set X} {ε : ℝ} {V : Set ℂ} {C : Corners p d D N}
    (B : C.Comparison V ε) (hd : Involutive d) (e : ∀ x, p (d x) = p x)
    {m n k : Type} [Fintype m] [Fintype n] [Fintype k]
    (u : (m → ℚ) ≃ₗ[ℚ] minusSpace d e ε)
    (j : (n → ℚ) →ₗ[ℚ] partH p D) (inj : Injective j)
    (r : ∀ y, y ∈ Set.range j ↔ C.tau hd e y = -y)
    {g : (m → ℚ) → (n → ℚ) → Prop}
    (eq : ∀ v w, g v w ↔ B.Rel (u v).val (j w))

include eq r inj in
lemma graph_function :
    ∃ f : (Submodule.comap u.toLinearMap (B.portion e)) →ₗ[ℚ] (n → ℚ), Surjective f ∧
      ∀ v w, g v w ↔ ∃ x, x.val = v ∧ f x = w := by
  obtain ⟨a,ha⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have left (x) : a (j x) = x := DFunLike.congr_fun ha x
  let U := (B.portion e).comap u.toLinearMap
  let q : U →ₗ[ℚ] B.portion e :=
    (u.toLinearMap.comp U.subtype).codRestrict _ fun x => x.prop
  let f := a.comp ((B.readCut hd e).comp q)
  refine ⟨f,?_,?_⟩
  · intro w
    obtain ⟨x,hx⟩ := B.read_onto hd e (j w) ((r _).mp ⟨w,rfl⟩)
    obtain ⟨y,hy⟩ := u.surjective x.val
    let z : U := ⟨y,show u y ∈ B.portion e from hy.symm ▸ x.prop⟩
    have hz : q z = x := Subtype.ext hy
    exact ⟨z,by change a (B.readCut hd e (q z)) = w; rw [hz,hx,left]⟩
  intro v w
  rw [eq,B.rel_iff hd e]
  constructor
  · rintro ⟨h,hw⟩
    exact ⟨⟨v,h⟩,rfl,(congrArg a hw).trans (left w)⟩
  rintro ⟨x,rfl,rfl⟩
  refine ⟨x.prop,?_⟩
  change B.readCut hd e (q x) = j (a (B.readCut hd e (q x)))
  obtain ⟨w,hw⟩ := (r _).mpr (B.read_anti hd e (q x))
  rw [← hw,left]

include eq r inj in
theorem graph_span {R : Matrix m m ℚ} {Γ : Matrix m k ℚ}
    (log : ∀ v, u (R *ᵥ v) = B.logMinus e (u v))
    (sub : (B.logMinus e).ker ≤ B.portion e)
    (var : (B.logMinus e).range ≤ (Γ.mulVecLin.range).map u.toLinearMap)
    (ker : ∀ x : B.portion e, B.readCut hd e x = 0 →
      x.val ∈ Γ.mulVecLin.range.map u.toLinearMap) :
    ∃ (A : Submodule L (m → L)) (β : Matrix n m L),
      (∀ v w, (v,w) ∈ spanGraph g ↔ v ∈ A ∧ β *ᵥ v = w) ∧
      (∀ w, ∃ v ∈ A, β *ᵥ v = w) ∧
      (R.map ρ).mulVecLin.ker ≤ A ∧
      (R.map ρ).mulVecLin.range ≤ (Γ.map ρ).mulVecLin.range ∧
      (∀ v ∈ A, β *ᵥ v = 0 → v ∈ (Γ.map ρ).mulVecLin.range) := by
  obtain ⟨f,sur,w⟩ := B.graph_function hd e u j inj r eq
  refine spanGraph.slice f sur w ?_ ?_ ?_
  · intro v hv
    apply sub
    change B.logMinus e (u v) = 0
    rw [← log,show R *ᵥ v = 0 from hv,map_zero]
  · rintro _ ⟨v,rfl⟩
    obtain ⟨x,hx,h⟩ := var (show u (R *ᵥ v) ∈ (B.logMinus e).range from ⟨u v,(log v).symm⟩)
    change R *ᵥ v ∈ Γ.mulVecLin.range
    exact u.injective h ▸ hx
  intro v hv
  obtain ⟨h,k⟩ := (B.rel_iff hd e _ _).mp ((eq v 0).mp hv)
  rw [map_zero] at k
  obtain ⟨x,hx,w⟩ := ker ⟨u v,h⟩ k
  exact u.injective w ▸ hx

end JSP1045.Prym.Near.Corners.Comparison
#print axioms JSP1045.Prym.Near.Corners.Comparison.graph_span
