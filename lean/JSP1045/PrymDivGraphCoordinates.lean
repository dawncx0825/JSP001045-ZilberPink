import JSP1045.PrymDivGraphPanel
import JSP1045.PrymSpanCoordinates

/-! From the rational graph in Prym coordinates to a common presentation
in the arithmetic systems. Shear invariance is used only on pairs
satisfying this relation. -/
noncomputable section
namespace JSP1045.Prym.Graph
open Matrix Function Near OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
local notation "K" => ℚ_[2]
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]
variable {H : Hall} {n m k l : Type} [Fintype m] [Fintype n] [Fintype l] [Fintype k]
    {G : (l → ℚ) → (n → ℚ) → Prop}

theorem coordinates {D : Submodule ℚ (l → ℚ)}
    (f : D →ₗ[ℚ] (n → ℚ)) (epi : Surjective f)
    (eq : ∀ v w, G v w ↔ ∃ x : D, x.val = v ∧ f x = w) :
    ∃ (r : ℕ) (i : Matrix l (Fin r) ℚ) (j : Matrix n (Fin r) ℚ),
      Injective i.mulVec ∧ Surjective j.mulVec ∧
      (∀ v w, G v w ↔ ∃ x, i *ᵥ x = v ∧ j *ᵥ x = w) := by
  obtain ⟨r,i,hi,e⟩ := rational_columns D
  let u := i.mulVecLin.codRestrict D (fun x => by rw [← e]; exact ⟨x,rfl⟩)
  have s : Surjective u := by
    intro v
    obtain ⟨x,hx⟩ := e.ge v.prop
    exact ⟨x,Subtype.ext hx⟩
  let j := LinearMap.toMatrix' (f.comp u)
  have val (x) : j *ᵥ x = f (u x) := LinearMap.toMatrix'_mulVec _ _
  refine ⟨r,i,j,hi,?_,?_⟩
  · intro w
    obtain ⟨x,hx⟩ := epi.comp s w
    exact ⟨x,(val x).trans hx⟩
  intro v w
  rw [eq]
  constructor
  · rintro ⟨y,rfl,rfl⟩
    obtain ⟨x,rfl⟩ := s y
    exact ⟨x,rfl,val x⟩
  · rintro ⟨x,rfl,rfl⟩
    exact ⟨u x,rfl,(val x).symm⟩

variable {i : Matrix l k ℚ} {j : Matrix n k ℚ} {L : Matrix m l ℚ}
    (eq : ∀ v w, G v w ↔ ∃ x, i *ᵥ x = v ∧ j *ᵥ x = w)

include eq in
lemma transfer (A N : Matrix l l K) (T : Matrix m m K) (R : Matrix n n K)
    (shear : ∀ x y, (x,y) ∈ spanGraph G → ∀ a : K, (x + a • (N *ᵥ x),y) ∈ spanGraph G)
    (act : ∃ a : K, ∀ x, T *ᵥ (L.map ρ *ᵥ x) = L.map ρ *ᵥ (A *ᵥ x + a • (N *ᵥ (A *ᵥ x))))
    (ar : ∀ x y, (x,y) ∈ spanGraph G → (A *ᵥ x,R *ᵥ y) ∈ spanGraph G)
    (x : k → K) :
    ∃ y, (L * i).map ρ *ᵥ y = T *ᵥ ((L * i).map ρ *ᵥ x) ∧
      j.map ρ *ᵥ y = R *ᵥ (j.map ρ *ᵥ x) := by
  obtain ⟨a,h⟩ := act
  have t := ar _ _ ((spanGraph.columns eq _ _).mpr ⟨x,rfl,rfl⟩)
  obtain ⟨y,e,f⟩ := (spanGraph.columns eq _ _).mp (shear _ _ t a)
  exact ⟨y,by rw [Matrix.map_mul,← mulVec_mulVec,← mulVec_mulVec,h,e],f⟩

variable [DecidableEq m] [DecidableEq k] [DecidableEq n]

include eq in
theorem from_shears (X : Panel 2 H m) (Y : Panel 2 H n)
    (mono : Injective i.mulVec) (epi : Surjective j.mulVec) (lift : Injective L.mulVec)
    (s : H.Mark) (A : H.Route (H.loc s) (H.loc s) → Matrix l l K) (N : Matrix l l K)
    (shear : ∀ x y, (x,y) ∈ spanGraph G → ∀ a : K, (x + a • (N *ᵥ x),y) ∈ spanGraph G)
    (act : ∀ p, ∃ a : K, ∀ x, (X.tr s s p).val *ᵥ (L.map ρ *ᵥ x) =
      L.map ρ *ᵥ (A p *ᵥ x + a • (N *ᵥ (A p *ᵥ x))))
    (ar : ∀ p x y, (x,y) ∈ spanGraph G →
      (A p *ᵥ x,(Y.tr s s p).val *ᵥ y) ∈ spanGraph G)
    (hodge : ∀ t, ((X.sum Y).fiber t).IsSub ((fromRows (L*i) j).map η).mulVecLin.range)
    (M : Matrix (m ⊕ n) k H.A) (hm : ∀ t, Injective (M.map (H.eval t)).mulVec)
    (em : ∀ t, (((X.sum Y).P t).val * M.map (H.eval t)).mulVecLin.range ≤
      ((fromRows (L*i) j).map η).mulVecLin.range) :
    ∃ (Z : Panel 2 H k) (a : Z.Map X) (c : Z.Map Y),
      a.Mono ∧ c.Epi ∧ a.β = L*i ∧ c.β = j :=
  panel X Y _ _ (minj_mul lift mono) epi s
    (fun p => transfer eq (A p) N _ _ shear (act p) (ar p)) hodge M hm em

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.from_shears
