import JSP1045.PrymAntiArithmetic
import JSP1045.PrymDivMarkAction
import JSP1045.PrymPointFixed
import JSP1045.MarkIntegral

/-! The entire smooth projective star has an integral arithmetic
system on its anti-invariant H¹. Both the full marking and the
inclusion are fixed once and for all, including for paths with
distinct endpoints. -/
noncomputable section
set_option maxHeartbeats 420000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Matrix Function Module
open OAI.NumberTheory.Transcendence Cell PeriodBounds GeometricFamilies MarkedSystems
  FrobWeight Arith.Local JSP1045.BettiFrame.Family
local notation "K" => ℚ_[2]
local notation "ρ" => algebraMap ℚ K

section
open scoped unitInterval
variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n]
    {X : Cell (SchFT H.A)} {i : ℤ} {m : Marking H n X i}
    {R : ArithmeticSystem 2 H n}

private lemma end_remark {f : C(I, (Sp H.A).pt ℂ)} {y z : H.Pt}
    (t : I) (a : f t = H.seat y) (e : y = z) (u : X.probeB f ℚ i) :
    X.evB ℚ i f t (a.trans (congrArg H.seat e)) u =
      Marking.remark e (X.evB ℚ i f t a u) := by cases e; rfl

theorem frame_path (h : X.Stiff (SFT.anOver _) H.seat)
    (frame : m.DefinesArithmeticTransport R) (s y : H.Mark)
    (q : Path (H.loc s) (H.loc y)) :
    Expresses (R.betti s y (.mk q)).val (h.tr ℚ i (.mk q) ∘ m.b s) (m.b y) := by
  let l := H.covering.liftPath q s q.source
  have hl (t : I) : H.loc (l t) = q t :=
    congrFun (H.covering.liftPath_lifts q s q.source) t
  have a : l 0 = s := H.covering.liftPath_zero ..
  have b : H.loc (l 1) = H.loc y := (hl 1).trans q.target
  let f := (H.seat.comp H.loc).comp l
  constructor
  intro j
  obtain ⟨u,hu⟩ := m.flat l j
  have hs : X.evB ℚ i f 0 (congrArg (H.seat.comp H.loc) a) u = m.b s j := by
    have t (z) (e : l 0 = z) :
        X.evB ℚ i f 0 (congrArg (H.seat.comp H.loc) e) u = m.b z j := by
      subst z
      exact hu 0
    exact t s a
  have ht : X.evB ℚ i f 1 (congrArg H.seat b) u = Marking.remark b (m.b (l 1) j) :=
    (end_remark (X := X) (i := i) (f := f) 1 rfl b u).trans (congrArg (Marking.remark b) (hu 1))
  exact (congrArg (h.tr ℚ i (.mk q)) hs.symm).trans
    ((h.tr_ev ℚ i q f (.id I) (fun t => congrArg H.seat (hl t)) rfl rfl
      (e₀ := congrArg (H.seat.comp H.loc) a) (e₁ := congrArg H.seat b) u).trans
        (ht.trans (frame.shift _ _ b j)))

end

variable {H : Hall} {X : SchFT H.A} {j : X ⟶ X}
    {n k : Type} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    {m : Marking H n (single X) 1} {R : ArithmeticSystem 2 H n} {τ : Matrix n n ℚ}

private lemma commute_anchor [BettiMarkingLaws] [ConnectingMapLaws]
    (fr : m.DefinesArithmeticTransport R) (hτ : Expresses τ
      (pullB (H.seat (H.loc H.zero)) ℚ 1 (singleMap j) ∘ m.b H.zero) (m.b H.zero))
    (r : H.Anchor) :
    (τ + 1).map ρ * (R.onAnchor r).val = (R.onAnchor r).val * (τ + 1).map ρ := by
  have h := pull_loop (f := singleMap j) (s := H.zero) fr fr hτ r
  have e : τ.map ρ * (R.onAnchor r).val = (R.onAnchor r).val * τ.map ρ := by
    apply Matrix.map_injective (stdEmb 2).injective
    have E : (τ.map ρ).map (stdEmb 2) = τ.map (algebraMap ℚ ℂ) := by
      change τ.map ((stdEmb 2).comp ρ) = _
      rw [show (stdEmb 2).comp ρ = algebraMap ℚ ℂ from Subsingleton.elim ..]
    simp only [Matrix.map_mul,E]
    exact h
  have eq : (τ + 1).map ρ = τ.map ρ + 1 := by
    ext a b
    simp only [Matrix.map_apply,Matrix.add_apply,map_add,Matrix.one_apply]
    split <;> simp
  rw [eq,Matrix.add_mul,Matrix.mul_add,e,Matrix.one_mul,Matrix.mul_one]

structure AntiMarking (X : SchFT H.A) (j : X ⟶ X) (B : ArithmeticSystem 2 H k) where
  l : ℕ
  full : ArithmeticSystem 2 H (Fin l)
  mark : Marking H (Fin l) (single X) 1
  lattice : mark.Lattice
  frame : mark.DefinesArithmeticTransport full
  deck : Matrix (Fin l) (Fin l) ℚ
  represents : ∀ x, Expresses deck
    (pullB (H.seat (H.loc x)) ℚ 1 (singleMap j) ∘ mark.b x) (mark.b x)
  i : Matrix (Fin l) k ℚ
  inj : Function.Injective i.mulVec
  image : i.mulVecLin.range = (deck + 1).mulVecLin.ker
  tr : SubTransport full B i

variable {B : ArithmeticSystem 2 H k} (A : AntiMarking X j B)

theorem AntiMarking.coordinates (x : H.Mark) :
    ∃ d : (k → ℚ) ≃ₗ[ℚ] LinearMap.ker (pullB (H.seat (H.loc x)) ℚ 1 (singleMap j) + 1),
      ∀ v, (d v).val = Fintype.linearCombination ℚ (A.mark.b x) (A.i *ᵥ v) :=
  eigen_basis (T := pullB (H.seat (H.loc x)) ℚ 1 (singleMap j)) (b := A.mark.b x)
    (A.represents x) A.inj A.image

def AntiMarking.coord (x : H.Mark) :
    (k → ℚ) ≃ₗ[ℚ] LinearMap.ker (pullB (H.seat (H.loc x)) ℚ 1 (singleMap j) + 1) :=
  (A.coordinates x).choose

theorem AntiMarking.coord_tr (h : (single X).Stiff (SFT.anOver _) H.seat)
    (x y : H.Mark) (q : Path (H.loc x) (H.loc y)) (v : k → ℚ) :
    h.tr ℚ 1 (.mk q) (A.coord x v).val =
      (A.coord y ((B.betti x y (.mk q)).val *ᵥ v)).val := by
  have ht := frame_path h A.frame x y q
  rw [AntiMarking.coord,AntiMarking.coord,(A.coordinates x).choose_spec,
    (A.coordinates y).choose_spec]
  have eq := ht.mulVec (A.i *ᵥ v)
  rw [mulVec_mulVec _ _ A.i,A.tr.arch,← mulVec_mulVec] at eq
  simpa only [Fintype.linearCombination_apply,map_sum,map_smul,Function.comp_apply] using eq

include A in
theorem AntiMarking.action : MinusAction H X j B := by
  intro h x
  exact ⟨A.coord x,A.coord_tr h x x⟩

theorem anti_arithmetic (X : SchFT H.A) [Smooth X.π] [IsProjective X.π] (j : X ⟶ X) :
    ∃ (k : ℕ) (Y : ArithmeticSystem 2 H (Fin k)),
      Nonempty (AntiMarking X j Y) ∧ Y.Integral ∧ Y.BettiIntegral ∧ MinusAction H X j Y := by
  let := MarkArtin.laws
  let := MarkArtin.maps
  have c : Compatible (single X) := Compatible.single (SnPair.compact X)
  have h := BettiMarkingLaws.solid c
  obtain ⟨l,m,lat⟩ := BettiMarkingLaws.lattice H h 1
  obtain ⟨R,fr,_⟩ := BettiMarkingLaws.rod 2 h m
  obtain ⟨int,bet⟩ := BettiMarkingLaws.integral fr lat
  obtain ⟨τ,t⟩ := pull_flat c c m m (singleMap j)
  obtain ⟨k,Y,i,inj,eq,tr,a,b⟩ := arithmetic_kernel R (τ + 1) int bet
    (commute_anchor (j := j) fr (t H.zero))
  let A : AntiMarking X j Y := ⟨l,R,m,lat,fr,τ,t,i,inj,eq,tr⟩
  exact ⟨k,Y,⟨A⟩,a,b,A.action⟩

end JSP1045.Prym
#print axioms JSP1045.Prym.anti_arithmetic
#print axioms JSP1045.Prym.AntiMarking.coord_tr
