import JSP1045.ArcSupply

/-! A criterion using single paths. The test locus is obtained by
descending local constancy from the marked cover and does not impose
any semialgebraicity assumption on periods or monodromy. -/
noncomputable section
namespace JSP1045.PanelGrowth.ArcSupply

open AlgebraicGeometry CategoryTheory Matrix Module Set Opposite _root_.Topology Filter
open OAI.NumberTheory.Transcendence Geo Cell
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink.Coefficients
open OAI.AlgebraicGeometry.ZilberPink.Jacobi.GrowthData

variable {H : Hall} {n : Type} {X : Cell (SchFT H.A)} {d : n → X.HN 1}
    {A : Type} [SACoord A] [TopologicalSpace A] [SASpace univ A]
    [Fintype n] [DecidableEq n] [Geo.Comparison]
    (u : ArcSupply H A d) {q : Marking H n X 1} {P : H.Mark → GL n ℂ}

local notation "J" => Fin (Fintype.card n)
local notation "T" => H.Pt × (Fin (Fintype.card n) → A)
local notation "g" => Prod.map H.loc (id : (Fin (Fintype.card n) → A) → _)
local notation "pt" s:arg => H.seat (H.loc s)

set_option maxHeartbeats 500000 in
omit [SASpace univ A] in
lemma tests_continuous (hp : ∀ s, FitsPeriod (pt s) (q.b s) d (P s)) (cp : Continuous P) :
    Continuous (u.tests q) := by
  let R := g ⁻¹' u.allowed
  let f (i : J) (z : R) := (H.loc z.val.1,z.val.2 i)
  have cf (i) : Continuous (f i) := by unfold f; fun_prop
  let M (z : R) : Matrix J n ℂ := .of fun i r => (u.p r).period 0 (f i z)
  have cm : Continuous M := continuous_matrix fun i r =>
    (u.p r).continuous_period (cf i) (fun z => z.prop i r) 0
  have ci : Continuous (fun z : R => ((P z.val.1)⁻¹).val) := by fun_prop
  apply (cm.matrix_mul ci).congr
  intro z
  have eq : M z = u.tests q z * (P z.val.1).val := by
    ext i r
    let a := u.path (u.allowed.restrictPreimage g z) i
    let L : X.HB (Sp.pt (H.eval z.val.1)) ℂ 1 →ₗ[ℂ] ℂ := a.test
    have ht := FitsPeriod.expresses (s := H.eval z.val.1) (hp z.val.1)
    have t := (ht.map L).eq r
    have hi : L (X.periodN (H.eval z.val.1) 1 (d r)) = (u.p r).period 0 (f i z) :=
      a.integral (u.forms (f i z) (z.prop i) r)
    refine hi.symm.trans ?_
    change _ = ∑ j, L (X.castB (Sp.pt (H.eval z.val.1)) 1 ℚ ℂ (q.b z.val.1 j)) *
      (P z.val.1).val j r
    simpa only [Function.comp_apply,smul_eq_mul,mul_comm] using! t
  change M z * _ = u.tests q z
  rw [eq,Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one]

theorem full_regular (hp : ∀ s, FitsPeriod (pt s) (q.b s) d (P s)) (cp : Continuous P) :
    IsOpen u.full ∧ SA univ (fun z => z ∈ u.full) :=
  good_choice u.allowed_open u.allowed_sa u.good (u.tests q) (u.tests_continuous hp cp)
    (fun z i j => (u.path (u.allowed.restrictPreimage g z) i).rat (q.b z.val.1 j))
    (u.test_injective q)

omit [SASpace univ A] [DecidableEq n] [Geo.Comparison] in
lemma full_mem (z : T) (h : z ∈ u.full) : ∃ hz : z ∈ u.allowed, u.good ⟨z,hz⟩ := by
  obtain ⟨⟨z,hz⟩,h,rfl⟩ := h
  exact ⟨hz,h⟩

variable [Nonempty n]

def family (hp : ∀ s, FitsPeriod (pt s) (q.b s) d (P s)) (cp : Continuous P) (j : n) :
    PathFamily H (J → A) (Fintype.card n) where
  ok z := z ∈ u.full
  sa := (u.full_regular hp cp).2
  opens := (u.full_regular hp cp).1
  covers := u.covers q
  integrand i z := (u.p j).integrand 0 ((z.1.1,z.1.2 i),z.2)
  correction i z := (u.p j).correction 0 (z.1,z.2 i)
  sa_integrand i := ((u.p j).sa_integrand 0).comp
    (show SA univ (fun z : T × ℝ => ((z.1.1,z.1.2 i),z.2)) from by sadef)
  sa_correction i := ((u.p j).sa_correction 0).comp
    (show SA univ (fun z : T => (z.1,z.2 i)) from by sadef)
  cont_integrand i z hz t := ((u.p j).cont_integrand 0 _ ((u.full_mem z hz).choose i j) t).comp
    (f := fun z : T × ℝ => ((z.1.1,z.1.2 i),z.2)) (by fun_prop)
  cont_correction i z hz := ((u.p j).cont_correction 0 _ ((u.full_mem z hz).choose i j)).comp
    (f := fun z : T => (z.1,z.2 i)) (by fun_prop)

def paths (hp : ∀ s, FitsPeriod (pt s) (q.b s) d (P s)) (cp : Continuous P) :
    AlgebraicPaths H (J → A) (Fintype.card n) d where
  p := u.family hp cp
  same _ _ _ h := h
  arc z h i := u.path ⟨z,(u.full_mem z h.choose_spec).choose⟩ i
  separates z h := (u.full_mem z h.choose_spec).choose_spec
  forms z h i j := u.forms (z.1,z.2 i) ((u.full_mem z h.choose_spec).choose i) j

include u in
omit [Nonempty n] in
theorem upper (hp : ∀ s, FitsPeriod (pt s) (q.b s) d (P s)) (cp : Continuous P) :
    Upper P := by
  cases isEmpty_or_nonempty n with
  | inl h =>
    intro S _ _ _ x c sa b hb i
    exact isEmptyElim i
  | inr h => exact (u.paths hp cp).upper hp cp

end JSP1045.PanelGrowth.ArcSupply
#print axioms JSP1045.PanelGrowth.ArcSupply.upper
