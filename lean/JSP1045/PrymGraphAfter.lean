import JSP1045.PrymGraphAssemble

/-! The graph coordinates may be realized after refining the arithmetic
cover. The clock formulas are applied on the original frame. -/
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

theorem common_after [HorizontalClosure] (sx : X.Sound) (sy : Y.Sound)
    {G : (n → ℚ) → (l → ℚ) → Prop}
    (e : ∀ v w, G v w ↔ ∃ x, i *ᵥ x = v ∧ j *ᵥ x = w)
    (inj : Injective i.mulVec) (sur : Surjective j.mulVec) (lift : Injective L.mulVec)
    (A : T.Anchor → Matrix n n K) (N : Matrix n n K)
    (sh : ∀ x y, (x,y) ∈ spanGraph G → ∀ a : K, (x + a • (N *ᵥ x),y) ∈ spanGraph G)
    (act : ∀ p : T.Anchor, ∃ a : K, ∀ x, (X.onAnchor p).val *ᵥ (L.map ρ *ᵥ x) =
      L.map ρ *ᵥ (A p *ᵥ x + a • (N *ᵥ (A p *ᵥ x))))
    (g : Pass U T) (pg : g.Pointed)
    (h : Realizes (X.pull g) (Y.pull g) (L*i) j)
    (ar : ∀ (q : U.Anchor) x y, (x,y) ∈ spanGraph G →
      (A (Ray.based g pg q) *ᵥ x,(Y.onAnchor (Ray.based g pg q)).val *ᵥ y) ∈ spanGraph G) :
    ∃ (Z : Panel 2 U k) (a : Z.Map (X.pull g)) (c : Z.Map (Y.pull g)), a.Mono ∧ c.Epi := by
  obtain ⟨M,hm,base,test⟩ := h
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
#print axioms JSP1045.Prym.Graph.common_after
