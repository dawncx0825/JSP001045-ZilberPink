import JSP1045.PrymRayTransport

/-! Extend rational graph equations along the coefficient embedding. -/
noncomputable section
namespace JSP1045.Prym.Near
open Matrix Function Set
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
local notation "L" => ℚ_[2]
local notation "ρ" => algebraMap ℚ L

variable {m n : Type}

def spanGraph (g : (m → ℚ) → (n → ℚ) → Prop) : Submodule L ((m → L) × (n → L)) :=
  Submodule.span L {p | ∃ v w, g v w ∧ p = (ρ ∘ v,ρ ∘ w)}

lemma spanGraph.mono {g h : (m → ℚ) → (n → ℚ) → Prop}
    (e : ∀ v w, g v w → h v w) : spanGraph g ≤ spanGraph h := by
  apply Submodule.span_mono
  rintro _ ⟨v,w,eq,rfl⟩
  exact ⟨v,w,e v w eq,rfl⟩

variable [Fintype m] [Fintype n]

lemma spanGraph.move {g h : (m → ℚ) → (n → ℚ) → Prop}
    {S : Matrix m m ℚ} {T : Matrix n n ℚ}
    (e : ∀ v w, g v w → h (S *ᵥ v) (T *ᵥ w))
    {v : m → L} {w : n → L} (k : (v,w) ∈ spanGraph g) :
    (S.map ρ *ᵥ v,T.map ρ *ᵥ w) ∈ spanGraph h := by
  let f := (S.map ρ).mulVecLin.prodMap (T.map ρ).mulVecLin
  have l : spanGraph g ≤ (spanGraph h).comap f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,b,r,rfl⟩
    refine Submodule.subset_span (s := {p | ∃ v w, h v w ∧ p = (ρ ∘ v,ρ ∘ w)})
      (R := L) (a := f (ρ ∘ a,ρ ∘ b)) ⟨_,_,e a b r,?_⟩
    exact Prod.ext (funext ((ρ).map_mulVec S a)).symm (funext ((ρ).map_mulVec T b)).symm
  exact l k

variable [DecidableEq m] [DecidableEq n] {H U : Hall}
    (B : ArithmeticSystem 2 U m) (Q : ArithmeticSystem 2 H n)

lemma spanGraph.sail {g h : (m → ℚ) → (n → ℚ) → Prop}
    {s t : U.Mark} {u v : H.Mark} (q : Path (U.loc s) (U.loc t)) (p : Path (H.loc u) (H.loc v))
    (e : ∀ x y, g x y → h ((B.betti s t (.mk q)).val *ᵥ x) ((Q.betti u v (.mk p)).val *ᵥ y))
    {x : m → L} {y : n → L} (k : (x,y) ∈ spanGraph g) :
    ((B.tr s t (U.sail (.mk q))).val *ᵥ x,(Q.tr u v (H.sail (.mk p))).val *ᵥ y) ∈ spanGraph h := by
  rw [← ArithmeticSystem.map_betti,← ArithmeticSystem.map_betti]
  exact move e k

end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.spanGraph.sail
