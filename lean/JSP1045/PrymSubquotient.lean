module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.Comparison
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.ComparisonMap

/-! Transfer of uniform realization cost through a marked subquotient.
The data are the nonstandard readings of the ordinary curve maps,
together with the rationality and field-of-definition tests on their
entries. The comparison-level arrows and the pinning data are derived. -/
@[expose] public section
noncomputable section
namespace JSP1045.Prym

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open OAI.AlgebraicGeometry.ZilberPink FlagGeneration FlagRealization
open Period Availability Nonstandard Transport Function

section
variable [M : World] [Arith M] [AutWorld M] [TwoAdic M]
  {S : Scale} {X : InternalSystem} (g : JumpContext S X) (t : Test S X)
  {i j : Ix} [Finite i.E] [Finite j.E]

/-- The grade, weight and connection can be read in the chosen field.
Validity tests the corresponding ordinary logarithm-free panel. -/
structure Reading (P : TangentFamily S i) where
  U : InternalLogPanel X i.E
  valid (p D) : ☆(Valid U ⬡(g.j p) ⬡(t D) ⬡(P p D))
  data : ∃ b w A, CompatibleData i.E P b w A

variable {g t} {P : TangentFamily S i} {Q : TangentFamily S j}

structure Arrow (u : Reading g t P) (v : Reading g t Q)
    (kind : iMat ℚ j.E i.E → Prop) : Prop where
  exists_map : ∃ (b : iMat ℚ j.E i.E) (R : internalMatrix X j.E i.E),
    ☆((⬡(u.U)).LogPanelMap ⬡(v.U) b R) ∧ kind b ∧
    Plains j.E i.E b ∧ AcceptedMatrix (I := i.E) (J := j.E) g t R

def Inj (b : iMat ℚ j.E i.E) : Prop := ☆(Injective b.mulVec)
def Surj (b : iMat ℚ j.E i.E) : Prop := ☆(Surjective b.mulVec)
end

set_option maxHeartbeats 350000 in
theorem subquotient : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] [IndexWorld M]
    {S : Scale} [LocalComparison S.twist] {X : InternalSystem}
    {g : JumpContext S X} {t : Test S X} {Ω : RealizationRules S.diagram}
    {l : Set S.Pick} {d : ℕ} {i j k : Ix} [Finite i.E] [Finite j.E] [Finite k.E]
    {P : TangentFamily S i} {Q : TangentFamily S j} {R : TangentFamily S k}
    (u : Reading g t P) (v : Reading g t Q) (w : Reading g t R) (_ : S.Pick),
    Through g.x t → Arrow v u (Inj (i := j) (j := i)) → Arrow v w (Surj (i := j) (j := k)) →
    RealizableFamily Ω l d P → RealizableFamily Ω l d R := by
  eventually M =>
  rintro _ _ _ S _ X g t Ω l d i j k _ _ _ P Q R u v w p th
    ⟨a,A,ma,ia,pa,ha⟩ ⟨b,B,mb,sb,pb,hb⟩ ⟨_,f,z,C,r,h⟩
  obtain ⟨gq,wq,D,rq⟩ := v.data
  obtain ⟨gr,wr,E,rr⟩ := w.data
  have hu := ‡records_compatiblePanel (I := i.E) (X := X) (g := g) (t := t) (P := P) (U := u.U) p (B := panelData P f z C) ⟨_,_,_,r,rfl⟩ u.valid
  have hv := ‡records_compatiblePanel (I := j.E) (X := X) (g := g) (t := t) (P := Q) (U := v.U) p (B := panelData Q gq wq D) ⟨_,_,_,rq,rfl⟩ v.valid
  have hw := ‡records_compatiblePanel (I := k.E) (X := X) (g := g) (t := t) (P := R) (U := w.U) p (B := panelData R gr wr E) ⟨_,_,_,rr,rfl⟩ w.valid
  unfold Inj at ia
  unfold Surj at sb
  obtain ⟨_,inc⟩ := ‡link_mono (I := j.E) (J := i.E) (U := v.U) (Y := u.U) (b := a) (R := A) p th hv.acts hu.acts hv.full hu.full
    (by transfer [ma,ia]; exact ⟨ma,ia⟩) pa ha
  obtain ⟨_,_,_,pr⟩ := ‡link_epi (I := j.E) (J := k.E) (U := v.U) (Y := w.U) (b := b) (R := B) p th hv.acts hw.acts
    (by transfer [mb,sb]; exact ⟨mb,sb⟩) pb hb
  exact ⟨inferInstance,_,_,_,rr,(h.of_mono inc hv.still).of_epi (pr hv.full hw.full) hw.still⟩

end JSP1045.Prym
#print axioms JSP1045.Prym.subquotient
