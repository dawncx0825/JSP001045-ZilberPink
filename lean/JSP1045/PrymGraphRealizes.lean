import JSP1045.PrymGraphFamily
import JSP1045.PrymDivGraphCoordinates
import JSP1045.PrymGraphCarry

/-! The algebraic columns are chosen on the original chart. They
suffice for the subquotient on a pointed arithmetic refinement. -/
noncomputable section
set_option maxHeartbeats 390000
namespace JSP1045.Prym.Graph
open Matrix Function Near OAI.NumberTheory.Transcendence Groups PeriodBounds.MarkedSystems
local notation "K" => ℚ_[2]
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ K
variable {T U : Hall} {m n l k : Type} [Fintype m] [Fintype n] [Fintype l] [Fintype k]
    [DecidableEq m] [DecidableEq l] [DecidableEq k]
    {X : Panel 2 T m} {Y : Panel 2 T l} {i : Matrix n k ℚ} {j : Matrix l k ℚ}
    {L : Matrix m n ℚ}

def Realizes (X : Panel 2 T m) (Y : Panel 2 T l) (a : Matrix m k ℚ) (j : Matrix l k ℚ) : Prop :=
  ∃ M : Matrix (m ⊕ l) k T.A, (∀ t, Injective (M.map (T.eval t)).mulVec) ∧
    subspace (X.sum Y) M T.zero = ((fromRows a j).map η).mulVecLin.range ∧
    ∀ t, ∃ B : Matrix (m ⊕ l) k ℚ, Injective B.mulVec ∧
      (B.map η).mulVecLin.range = subspace (X.sum Y) M t ∧
      ((X.sum Y).fiber t).IsSub (B.map η).mulVecLin.range

omit [Fintype k] [DecidableEq k] in
lemma eval_cols {b : Type} (M : Matrix b k T.A) (g : Pass U T) (s : U.Mark) :
    (M.map g.ψ).map (U.eval s) = M.map (T.eval (g.lift s)) := by
  rw [g.eval_lift]
  rfl

theorem Realizes.cover {a : Matrix m k ℚ} (h : Realizes X Y a j)
    (g : Pass U T) (pg : g.Pointed) : Realizes (X.pull g) (Y.pull g) a j := by
  obtain ⟨M,hm,e,t⟩ := h
  have eq (s) : subspace ((X.pull g).sum (Y.pull g)) (M.map g.ψ) s =
      subspace (X.sum Y) M (g.lift s) := by
    unfold subspace
    rw [eval_cols]
    rfl
  refine ⟨M.map g.ψ,fun s => ?_,?_,fun s => ?_⟩
  · rw [eval_cols]; exact hm _
  · rw [eq,show g.lift U.zero = T.zero from pg,e]
  rw [eq]
  exact t _

theorem common [HorizontalClosure] (sx : X.Sound) (sy : Y.Sound)
    {G : (n → ℚ) → (l → ℚ) → Prop}
    (e : ∀ v w, G v w ↔ ∃ x, i *ᵥ x = v ∧ j *ᵥ x = w)
    (inj : Injective i.mulVec) (sur : Surjective j.mulVec) (lift : Injective L.mulVec)
    (A : T.Anchor → Matrix n n K) (N : Matrix n n K)
    (sh : ∀ x y, (x,y) ∈ spanGraph G → ∀ a : K, (x + a • (N *ᵥ x),y) ∈ spanGraph G)
    (act : ∀ p : T.Anchor, ∃ a : K, ∀ x, (X.onAnchor p).val *ᵥ (L.map ρ *ᵥ x) =
      L.map ρ *ᵥ (A p *ᵥ x + a • (N *ᵥ (A p *ᵥ x))))
    (h : Realizes X Y (L*i) j)
    (g : Pass U T) (pg : g.Pointed)
    (ar : ∀ (q : U.Anchor) x y, (x,y) ∈ spanGraph G →
      (A (Ray.based g pg q) *ᵥ x,(Y.onAnchor (Ray.based g pg q)).val *ᵥ y) ∈ spanGraph G) :
    ∃ (Z : Panel 2 U k) (a : Z.Map (X.pull g)) (c : Z.Map (Y.pull g)), a.Mono ∧ c.Epi := by
  obtain ⟨M,hm,base,test⟩ := h.cover g pg
  have d (q : U.Anchor) := transfer e _ N _ _ sh (act (Ray.based g pg q)) (ar q)
  have ar' (q : U.Anchor) := by
    have p := d q
    change ∀ x, ∃ y, _ = (X.tr _ _ (Ray.based g pg q)).val *ᵥ _ ∧
      _ = (Y.tr _ _ (Ray.based g pg q)).val *ᵥ _ at p
    erw [tr_based X.toArithmeticSystem g pg q,tr_based Y.toArithmeticSystem g pg q] at p
    exact p
  obtain ⟨Z,a,c,ha,hc,_⟩ := family (X.pull g) (Y.pull g) (L*i) j
    (minj_mul lift inj) sur U.zero ar' ((sx.pull g).sum (sy.pull g)).cont M hm base test
  exact ⟨Z,a,c,ha,hc⟩

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.common
