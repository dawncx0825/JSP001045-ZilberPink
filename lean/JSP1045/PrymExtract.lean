module

public import JSP1045.PrymTate
public import OAI.AlgebraicGeometry.ZilberPink.Tangent.Transport

/-! A subquotient and an independent Tate line inside tensor constructions
on one ambient panel. WeightCondition need only be checked in one frame. -/

@[expose] public section
noncomputable section
namespace JSP1045.Prym

open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink FlagGeneration FlagRealization
open Period DegreeEstimates Jacobi.PeriodGeneration Availability

variable {H : Hall} {i m n k : FI}
    {Y : Panel 2 H m} {Q : Panel 2 H n} {V : Panel 2 H k}

structure Extract (Y : Panel 2 H m) (V : Panel 2 H k) : Prop where
  target : Prepared V
  cut : ∃ (n : FI) (Q : Panel 2 H n), Prepared Q ∧
    ∃ (e : TensorExpr) (f : Q.Map (pan Y e)) (h : Q.Map V), f.Mono ∧ h.Epi
  tate : ∃ (e : TensorExpr) (u : (Panel.tate _ _ 1).Map (pan Y e)), u.Mono

section
variable [Tangent.Current]

theorem extract_tate (b : Box i Y) (good : b.X.Good) (real : Native RealizableData b.X)
    (hi : Complex.I ∈ H.E) (e : TensorExpr) (u : (Panel.tate _ _ 1).Map (pan Y e))
    (inj : u.Mono) : Native RealizableData (line ⟨i,b.X⟩).data.X := by
  let X : SystemData := (line ⟨i,b.X⟩).data
  let P : Companion X := ⟨m,Y,b.weight,b.grade,b.ω,b.bud⟩
  have g : X.X.Good := good_line (X := ⟨i,b.X⟩) good hi
  exact native_subquotient (P.expr e) (primary X) g (good.tensorSystem e) g
    u inj (.id _) Panel.Map.epi_id (native_tensor e real)

set_option maxHeartbeats 400000 in
theorem Extract.apply (a : Extract Y V) (b : Box i Y) (good : b.X.Good)
    (real : Native RealizableData b.X) (hi : Complex.I ∈ H.E) :
    ∃ c : Box i V, c.coord = b.coord ∧ c.X.Good ∧ Native RealizableData c.X.plusTate := by
  obtain ⟨n,Q,middle,e,f,h,inj,sur⟩ := a.cut
  obtain ⟨t,u,m⟩ := a.tate
  obtain ⟨w,d,ω,l,A⟩ := a.target.shared b.coord b.c good.adjoin
  obtain ⟨w',d',ω',l',B⟩ := middle.shared b.coord b.c good.adjoin
  let c := pack V b.coord b.c w d ω l
  let X : SystemData := ⟨i,c.X⟩
  let P : Companion X := ⟨_,Y,b.weight,b.grade,b.ω,b.bud⟩
  let R : Companion X := ⟨n,Q,w',d',ω',l'⟩
  refine ⟨c,rfl,A,native_plus ?_ (extract_tate b good real hi t u m)⟩
  exact native_subquotient (P.expr e) R A (good.tensorSystem e) B
    f inj h sur (native_tensor e real)

end

attribute [local instance] Tangent.Edge.current

def Weight (V : Panel 2 H k) : Prop :=
  ∃ (i : FI) (b : Box i V), MumfordTate.WeightCondition b.X.plusTate

def Source (Y : Panel 2 H m) : Prop :=
  ∀ (i : FI) (ρ : i → H.A), Algebra.adjoin H.E (Set.range ρ) = ⊤ →
    ∃ b : Box i Y, b.coord = ρ ∧ b.X.Good ∧ Native RealizableData b.X

theorem Extract.measured (a : Extract Y V) (hi : Complex.I ∈ H.E) (src : Source Y) (w : Weight V) :
    ∀ (i : FI) (ρ : i → H.A), Algebra.adjoin H.E (Set.range ρ) = ⊤ →
      ∃ b : Box i V, b.coord = ρ ∧ b.X.Good ∧
        MumfordTate.WeightCondition b.X.plusTate ∧ Native RealizableData b.X.plusTate := by
  obtain ⟨j,d,weight⟩ := w
  intro i ρ gen
  obtain ⟨b,eq,good,r⟩ := src i ρ gen
  obtain ⟨c,p,g,t⟩ := a.apply b good r hi
  exact ⟨c,p.trans eq,g,weight,t⟩

end JSP1045.Prym
#print axioms JSP1045.Prym.Extract.measured
