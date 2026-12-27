import JSP1045.PrymPuncture

/-! A family of branch equations over an arbitrary smooth base.
At each zero of s, the auxiliary section h must be a unit. -/
noncomputable section
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence LineBundle
open OAI.AlgebraicGeometry.ZilberPink Jacobi

structure Transverse {T X : Scheme.{0}} (π : X ⟶ T) (L : X.Line) (s h : X.Raw) : Prop where
  ample : L.IsVeryAmple π
  sr : L.Reg s
  hr : (L^2).Reg h
  simple (x : X) : ¬ IsUnit (s x) → IsUnit (h x) ∧ π.Coord x (fun _ : Unit => s x)

lemma BranchData.transverse {k : Type} [Field k] {X : SchFT k} (b : BranchData X)
    (hd : ∀ x, X.π.rdim x = 1) : Transverse X.π b.L b.s b.h₀ where
  ample := b.veryAmple
  sr := b.branch.reg
  hr := b.auxiliary.reg
  simple x n := by
    have hx := not_not.mp (mt (b.branch.unit x).mpr n)
    exact ⟨b.avoids x hx,(b.branch.chart hd hx).coord⟩

lemma Transverse.pull {T X T' X' : Scheme.{0}} {π : X ⟶ T} {L : X.Line} {s h : X.Raw}
    (b : Transverse π L s h) {a : X' ⟶ X} {f : X' ⟶ T'} {g : T' ⟶ T}
    (sq : IsPullback a f π g) :
    Transverse f (a.lineMap L) (a.rawMap s) (a.rawMap h) where
  ample := b.ample.baseChange sq
  sr := b.sr.pull a
  hr := by simpa using b.hr.pull a
  simple x n := by
    obtain ⟨hu,c⟩ := b.simple (a x) (fun u => n (u.map (a.mapOs x)))
    exact ⟨hu.map (a.mapOs x),c.baseChange sq⟩

namespace FreeBase
variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {S : AffineChart E} {α : Type} [Fintype α] (B : FreeBase S α)
    {X : Scheme.{0}} (π : X ⟶ Sp B.Y.A) {L : X.Line} {s h : X.Raw}

def combine (c : α → B.Y.A) (w : α → X.Raw) : X.Raw :=
  ∑ i, π.spCoord (c i) * w i

lemma combine_reg (c : α → B.Y.A) {w : α → X.Raw} (hw : ∀ i, L.Reg (w i)) :
    L.Reg (combine B π c w) :=
  reg_sum fun i _ => (hw i).left_mul fun x => (π.regAt_spCoord _ x).to𝒪

lemma branch_expansion (c h : α → S.A) (w : α → X.Raw) :
    combine B π (B.branch c h) w =
      combine B π (B.x.ψ ∘ c) w - π.spCoord B.t * combine B π (B.x.ψ ∘ h) w -
        (π.spCoord B.t)^2 * combine B π B.k w := by
  simp only [combine,Finset.mul_sum,← Finset.sum_sub_distrib,branch,map_sub,map_mul,map_pow,
    Function.comp_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

def family (s h : X.Raw) (w : α → X.Raw) :=
  Node.disc s h (π.spCoord B.t) (combine B π B.k w)

lemma family_reg (b : Transverse π L s h) {w : α → X.Raw} (hw : ∀ i, (L^2).Reg (w i)) :
    (L^2).Reg (family B π s h w) :=
  Node.reg b.sr b.hr (fun x => (π.regAt_spCoord B.t x).to𝒪) (combine_reg B π _ hw)

theorem family_cover (b : Transverse π L s h) {w : α → X.Raw} (hw : ∀ i, (L^2).Reg (w i)) :
    ∃ D : DoubleCover L (family B π s h w),
      IsFinite D.p ∧ Flat D.p ∧ Surjective D.p ∧ ∀ x, D.p.finrank x = 2 := by
  have hd := family_reg B π b hw
  obtain ⟨D⟩ := doubleCover b.ample hd
  obtain ⟨hf,hfl⟩ := D.universal.finite_flat hd
  exact ⟨D,hf,hfl,D.universal.surjective hd,D.universal.rank hd⟩

end FreeBase
end JSP1045.Prym
#print axioms JSP1045.Prym.Transverse.pull
#print axioms JSP1045.Prym.FreeBase.family_cover
#print axioms JSP1045.Prym.FreeBase.branch_expansion
