import JSP1045.PrymNodeSpecialize

/-! A punctured parametrization carries an actual differential.
Its numerator is read on the disk where only the projection extends. -/
noncomputable section
set_option maxHeartbeats 340000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Scheme Filter Topology
open OAI.NumberTheory.Transcendence LogFam LogSch Analytic
local notation "D" => ℂ × ℂ
variable {K R : Type} [Field K] [CommRing R] {P : SNC K}
    {ι : Type} [Fintype ι] {X Y : SchFT R} {φ : K →+* R}
    (q : SFT.Cart (Sp.map φ) X P.bar) (t : R) (c : ι → R) (p : Y ⟶ X)
    (y : Y.X.Raw) (m : (omega Y).Raw)
    (A H : (omega P.bar).Raw) (B : ι → (omega P.bar).Raw)
    (G : D → P.bar.X.pt ℂ) (g : D → Y.X.pt ℂ) (τ : D → ℂ)
    (β : ℂ → (Sp R).pt ℂ) (C : ι → D → ℂ)

structure PencilRead : Prop where
  equation : y • m = (differential p).rawMap (pencilForm (P := P) (X := X) q.over t c A H B)
  extendsTo : HolAt G 0
  valid : ∀ᶠ z in 𝓝 (0:D), τ z ≠ 0 →
    HolAt g z ∧ Y.π.pt (g z) = β (τ z) ∧
    q.hom.pt (p.hom.pt (g z)) = G z ∧
    (β (τ z)).toRingHom t = τ z ∧
    (∀ i, (β (τ z)).toRingHom (c i) = C i z) ∧
    (omega Y).RegAt (g z).support m

def polyValue (a d : D → ℂ) (b : ι → D → ℂ) : D → ℂ :=
  a - τ*d - τ^2 * ∑ i, C i * b i

variable {q t c p y m A H B G g τ β C} {v s a d : P.bar.X.Raw} {b : ι → P.bar.X.Raw}
local notation "E" => reading (P := P) G
local notation "L" => fun r => p.hom.rawMap (q.hom.rawMap r)

theorem PencilRead.expansion (h : PencilRead (P := P) q t c p y m A H B G g τ β C)
    (hs : P.bar.X.RegAt (G 0).support s)
    (e : ∀ᶠ u in 𝓝 (G 0).support, InBasis P.bar v s A a u ∧ InBasis P.bar v s H d u ∧
      ∀ i, InBasis P.bar v s (B i) (b i) u) :
    ∀ᶠ z in 𝓝 (0:D), τ z ≠ 0 →
      HolAt g z ∧ Y.π.pt (g z) = β (τ z) ∧
      polyValue τ C (E a) (E d) (fun i => E (b i)) z =
        (g z).eval (p.hom.rawMap (scalarPencil (P := P) t c X q.hom a d b)) ∧
      E s z = (g z).eval (L s) ∧ Y.X.RegAt (g z).support (L s) ∧
      (omega Y).RegAt (g z).support m ∧
      InBasis Y (L v * y) (L s) m
        (p.hom.rawMap (scalarPencil (P := P) t c X q.hom a d b)) (g z).support := by
  have at0 := (pt.continuous_support.tendsto _).comp h.extendsTo.continuousAt.tendsto
  filter_upwards [h.valid,at0.eventually (hs.eventually.and e)] with z hz he nz
  obtain ⟨hol,base,proj,tm,co,rm⟩ := hz nz
  simp only [Function.comp_apply] at he
  rw [← proj] at he
  obtain ⟨rs,ea,ed,eb⟩ := he
  refine ⟨hol,base,?_,?_,(rs.map q.hom _).map p.hom _,rm,?_⟩
  · symm
    have eq := eval_scalarPencil (P := P) q t c p (g z) a d b (G z)
      proj (τ z) (fun i => C i z) (by rw [base,tm]) (by intro i;rw [base,co i])
    simpa only [polyValue,reading,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply,Finset.sum_apply] using eq
  · unfold reading
    rw [← proj,pt.eval_pt,pt.eval_pt]
  · exact pencil_basis (P := P) q.over t c p h.equation _ ea ed eb

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.PencilRead.expansion
