import JSP1045.PrymDivClockBridge
import JSP1045.PrymDivClockRows

/-! The comparison at equal clock radius converts the loop statement
into the arithmetic identity between arbitrary points of the face. -/
noncomputable section
set_option maxHeartbeats 365000
namespace JSP1045.Prym.Cusp
open Matrix OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart Filter _root_.Topology LegendreFamily FlagGeneration.CurveDetection
open scoped unitInterval
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ ℚ_[2]
variable [Current] {S D : Hall} {b : CurveInduction S} {o : Hom D b.Y.H}
    {z : o.ψ b.t = 0} {s t : D.Mark}
    {V : Coeff (H b) Ix}

def Across {S D : Hall} {b : CurveInduction S} (o : Hom D b.Y.H) (z : o.ψ b.t = 0)
    (s t : D.Mark) {V : Coeff (H b) Ix}
    (R : Bank.ImageAt b (o.pt (D.loc s)) V (tatePeriod • row))
    (T : Bank.ImageAt b (o.pt (D.loc t)) V (tatePeriod • row)) : Prop :=
  ∀ (v : Bank.Arc b o z (D.loc s)) (w : Bank.Arc b o z (D.loc t))
    (q : D.Route (D.loc s) (D.loc t)),
    ((Panel.tate 2 D (-1)).tr s t q).val * (R.row v).map ρ =
      (T.row w).map ρ * (V.tr _ _ (v.up w q)).val

lemma across_of_path (good : V.Good)
    (R : Bank.ImageAt b (o.pt (D.loc s)) V (tatePeriod • row))
    (T : Bank.ImageAt b (o.pt (D.loc t)) V (tatePeriod • row))
    (close : ClosedRows o z s R)
    (a : Bank.Arc b o z (D.loc s)) (d : Bank.Arc b o z (D.loc t))
    (p : Path (D.loc s) (D.loc t))
    (h : (T.row d).map ρ * (V.tr _ _ (a.up d (D.sail (.mk p)))).val = (R.row a).map ρ) :
    Across o z s t R T := by
  intro v w q
  refine R.move good.P_eq T a v d w q _ ?_
  let k := D.sail (.mk p)
  let l := q.trans k.symm
  have e : l.trans k = q := by
    unfold l
    rw [Site.FPath.trans_assoc,Site.FPath.symm_trans,Site.FPath.trans_refl]
  have u : (Panel.tate 2 D (-1)).tr s t k = 1 := by
    change scalarPadic Unit (D.chi 2 (D.sail (.mk p)) ^ (-1:ℤ)) = 1
    rw [Hall.chi_sail,_root_.one_zpow,map_one]
  have c := (Panel.tate 2 D (-1)).tr_trans s s t l k
  have d' := a.tr_trans a V.toArithmeticSystem d l k
  rw [e,u,one_mul] at c
  rw [e] at d'
  rw [c,close a a l,d',Units.val_mul,← Matrix.mul_assoc,h]

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {W : Coeff (LegendreFamily.line E).H Ix}

theorem across (good : W.Good) (p : Pass (H b) (LegendreFamily.line E).H)
    (time : p.ψ ((LegendreFamily.line E).X ()) = b.star.loc.ψ b.t)
    (le : E ≤ S.E) (g : Pass D S) (r : b.x.comp o = g.toHom) (F : Factor S)
    (R : Bank.ImageAt b (o.pt (D.loc s))
      ((F.pull (b.x.comp b.star.loc)).coeff (W.pull p)) (tatePeriod • row))
    (T : Bank.ImageAt b (o.pt (D.loc t))
      ((F.pull (b.x.comp b.star.loc)).coeff (W.pull p)) (tatePeriod • row))
    (close : ClosedRows o z s R) : Across o z s t R T := by
  let f := b.x.comp b.star.loc
  let L := (F.pull f).coeff (W.pull p)
  obtain ⟨A⟩ := clock_map (b := b) p time le o z
  obtain ⟨r₁,h₁,l₁⟩ := Bank.basic_radial o z (D.loc s)
  obtain ⟨r₂,h₂,l₂⟩ := Bank.basic_radial o z (D.loc t)
  obtain ⟨a,ha⟩ := l₁ _ (lt_min h₁ h₂) (min_le_left ..)
  obtain ⟨d,hd⟩ := l₂ _ (lt_min h₁ h₂) (min_le_right ..)
  let v := Bank.basicArc r a
  let w := Bank.basicArc r d
  let q := PathConnectedSpace.somePath (D.loc s) (D.loc t)
  refine across_of_path ((F.pull f).good (good.pull p)) R T close v w q ?_
  have h := A.same a A d ha hd
  let l := A.same_loc a A d h 1 zero_lt_one
  let M := W.shift _ _ l
  have cmp : T.row w = R.row v * M.val := by
    refine T.unique w _ ((R.cmp v).congr' ?_)
    filter_upwards [eventually_mem_nhdsWithin] with i hi
    change (R.row v).map η * ((W.pull p).P (a.lift i)).val = _
    rw [A.shift_period a A d h good l i hi,Matrix.map_mul,Matrix.mul_assoc]
    rfl
  have scalar : (F.pull f).tr (a.up d (D.sail (.mk q))) = 1 := by
    have face : (Bank.basicEdge b o z).base.comp b.x.ψ = g.ψ := congrArg Hom.ψ r
    rw [F.edge_up g.toHom f b.x.ψ face rfl a d]
    exact (F.pull g.toHom).sail _
  have tr : M.val.map ρ * (L.tr _ _ (v.up w (D.sail (.mk q)))).val = 1 := by
    change M.val.map ρ * (((F.pull f).system (W.toArithmeticSystem.pull p)).tr _ _
      ((Bank.basicArc r a).up (Bank.basicArc r d) (D.sail (.mk q)))).val = 1
    rw [Bank.basic_up]
    change M.val.map ρ * (((F.pull f).system (W.toArithmeticSystem.pull p)).tr
      (a.lift 1) (d.lift 1) (a.up d (D.sail (.mk q)))).val = 1
    rw [Factor.system_val,scalar,Units.val_one,map_one,one_smul]
    exact congrArg Units.val (A.bridge a d q h l W.toArithmeticSystem)
  rw [cmp,Matrix.map_mul,Matrix.mul_assoc,tr,Matrix.mul_one]

end JSP1045.Prym.Cusp
#print axioms JSP1045.Prym.Cusp.across
