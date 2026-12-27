import JSP1045.PrymFilGeneric
import JSP1045.PrymGraphActors

/-! Near-identity fixation at a pointed mark supplies an actual unit
after a pointed finite étale base change. -/
noncomputable section
set_option maxHeartbeats 420000
namespace JSP1045.Prym.Graph
open Matrix Filter Topology Function HallTile OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
variable {H T : Hall}

lemma inj_of_dense {f : Pass H T} (hf : DenseFinite f) : Injective f.ψ := by
  obtain ⟨t,it⟩ := T.dense_loc_injective.nonempty
  obtain ⟨b,nb,cover⟩ := hf.dominant
  obtain ⟨v,hv⟩ := cover (show T.loc t ∈ {s : T.Pt | s b ≠ 0} from
    (map_ne_zero_iff _ it).mpr nb)
  intro a c e
  apply it
  change T.loc t a = T.loc t c
  rw [← hv]
  exact congrArg v e

lemma finite_fixed (P : H.Anchor → Prop) (h : ∀ᶠ r in 𝓝 1, P r) :
    ∃ (T : Hall) (f : Pass T H) (pf : f.Pointed), DenseFinite f ∧ f.ψ.Etale ∧
      ∀ r : T.Anchor, P (Ray.based f pf r) := by
  obtain ⟨T,f,et,fin,pt,sur,all⟩ := Ray.shrink H.zero P h (Pass.id H)
  rw [Pass.id_comp] at all
  refine ⟨T,f,pt,.cover fin sur,et,fun r => ?_⟩
  have eq (s : H.Mark) (e : f.lift T.zero = s) :
      Ray.close s (f.sendLift T.zero T.zero r) = Ray.based f e r := by
    subst s
    rw [Ray.close,Ray.track_self,Site.FPath.refl_trans,Site.FPath.trans_refl]
    rfl
  rw [← eq H.zero pt]
  exact all T.zero T.zero r
end JSP1045.Prym.Graph
namespace JSP1045.Prym.TwoStep
open HallTile Filter Topology Matrix Function OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart LegendreFamily FlagGeneration.CurveDetection Cusp
open scoped Kronecker
local notation "K" => ℚ_[2]
local notation "η" => algebraMap ℚ ℂ
local notation "ρ" => algebraMap ℚ K
variable [Current] {S D U : Hall} {b : CurveInduction S} {o : Hom D b.Y.H}
    {g : Pass D S} {W : Coeff (H b) Ix}
    {n m : Type} [DecidableEq n] [Fintype n] [Fintype m] [DecidableEq m]
    {V : Coeff (H b) n} (R : Model b V)
    {A : D.Mark → Matrix m (n × Ix) ℂ}
    (G : Bank.Rows (b := b) o (R.pair W) A)
    (r : b.x.comp o = g.toHom) (Z : ClockRows b o G.zero W)
    {s : D.Mark}
    (v : MarkedRay (H b) (Bank.basicEdge b o G.zero) (D.loc s).toRingHom)

variable (j : Pass U D) (d : n → U.A)

variable (F : G.Frame) (gv : V.Good)
    (short : ∀ t, (F.fiber t).F 0 = ⊤ ∧ (F.fiber t).F 2 = ⊥)

include Z gv short in
theorem unit_near
    (rat : ∀ t : U.Mark, Injective (U.eval t) → ∃ a : MarkedRay (H b) (Bank.basicEdge b o G.zero)
        (D.loc (j.lift t)).toRingHom, ∃ P x, MarkValue R G r a P x (U.eval t ∘ d))
    (a : MarkedRay (H b) (Bank.basicEdge b o G.zero) (D.loc (j.lift U.zero)).toRingHom)
    {P : Matrix n n ℚ} {x : n → ℚ} (h : MarkValue R G r a P x (U.eval U.zero ∘ d))
    (nz : x ≠ 0) (im : x ∈ P.mulVecLin.range)
    (ar : ∀ᶠ q in 𝓝 (1 : U.Anchor),
      (V.tr _ _ (a.up a (j.sendLift U.zero U.zero q))).val *ᵥ (ρ ∘ x) = ρ ∘ x) :
    ∃ (T : Hall) (f : Pass T U), DenseFinite f ∧ f.ψ.Etale ∧
      HasUnit (m := FI.of m) (F.panel.pull (j.comp f)) := by
  obtain ⟨T,f,pf,df,et,fix⟩ := Graph.finite_fixed _ ar
  have move (t : T.Mark) : T.eval t ∘ (f.ψ ∘ d) = U.eval (f.lift t) ∘ d := by
    change T.loc t ∘ (f.ψ ∘ d) = U.loc (f.lift t) ∘ d
    rw [f.loc_lift]
    rfl
  refine ⟨T,f,df,et,?_⟩
  have at_pt (s : U.Mark) (e : f.lift T.zero = s)
      (b' : MarkedRay (H b) (Bank.basicEdge b o G.zero) (D.loc (j.lift s)).toRingHom)
      (mark : MarkValue R G r b' P x (U.eval s ∘ d))
      (fixed : ∀ q : T.Anchor,
        (V.tr _ _ (b'.up b' (j.sendLift s s (Ray.based f e q)))).val *ᵥ (ρ ∘ x) = ρ ∘ x) :
      HasUnit (m := FI.of m) (F.panel.pull (j.comp f)) := by
    subst s
    refine unit_generic R G r Z (j.comp f) (f.ψ ∘ d) F gv short ?_ b' ?_ nz im ?_
    · intro t it
      rw [move]
      apply rat
      change Injective (U.loc (f.lift t))
      rw [f.loc_lift]
      exact it.comp (Graph.inj_of_dense df)
    · rw [move]
      exact mark
    · intro q
      rw [Pass.comp_sendLift]
      exact fixed q
  exact at_pt U.zero pf a h fix

end JSP1045.Prym.TwoStep
#print axioms JSP1045.Prym.TwoStep.unit_near
