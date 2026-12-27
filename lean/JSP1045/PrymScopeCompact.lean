import JSP1045.PrymCompactMatrix
import JSP1045.PrymCompactCut
import JSP1045.PrymStarMinus
import JSP1045.PrymScopeSpin
import JSP1045.PrymNearAt
import JSP1045.PrymNearRead

/-! One concrete face, small positive radius, and radial marking suffice
to recognize exactly the compact betti test on the big smoothing. -/
noncomputable section
set_option maxHeartbeats 680000
namespace JSP1045.Prym.MarkedSmoothing.Scope
open AlgebraicGeometry CategoryTheory Scheme Function Set Filter Topology Matrix
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems Betti
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent
open Near WholeCover Central
local notation "L₂" => ℚ_[2]
local notation "ρ" => algebraMap ℚ L₂
local notation "Paths" => Path.Homotopic.Quotient

variable {K D : Hall} {X : SNC K.A} {ι : Type} {z : ι → (SFT.base (Sp K.A) ⟶ X.U)}
    {N : ℕ} {Z : MarkedSmoothing X z N} {F : WholeCover Z.W Z.u Z.C} {E : Z.Split}
    {o : Hom D Z.C.Y.H} {f : C(D.Pt,(Sp Z.B.A).pt ℂ)} {x : D.Pt}

lemma compact_cut (A : Z.Scope F E o f x) (all : Set.range X.j.hom = Set.univ) : Z.deleted F A.axis.a = ∅ := by
  have full : Set.range Z.Z.j.hom = Set.univ := by
    rw [SnPair.range_pullback Z.a.comm.pb,all,Set.preimage_univ]
  apply Set.eq_empty_of_forall_notMem
  intro u hu
  apply hu.2
  rw [Z.retained_iff,full]
  exact Set.mem_univ _

variable [Current] [StiffGeometry] {s : D.Mark}
    (c : SFT.Cart (Sp.map Z.C.star.loc.ψ) Z.cov.curve F.curve)
    (hc : c.Comm c Z.cov.flip F.flip)
    {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {B : ArithmeticSystem 2 Z.C.star.U.H m}
    (M : AntiMarking Z.cov.curve Z.cov.flip B)
    (A : Z.Scope F E o f (D.loc s))
    (η : (n → ℚ) ≃ₗ[ℚ] Z.relAt E (f (D.loc s)))
    (Q : ArithmeticSystem 2 D n)

include hc in
theorem compact_test (dim : ∀ x, X.U.π.rdim x = 1)
    (pc : PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero))))
    (all : Set.range X.j.hom = Set.univ) (zero : o.ψ Z.C.t = 0) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (L : A.Test ε) (a : AtRay Z.C o zero (D.loc s))
      (ha : A.RunsAt ε a),
      (∀ p : Paths (D.loc s) (D.loc s), ∃ q : Paths (Z.finish a) (Z.finish a),
        a.up a (D.sail p) = Z.C.star.U.H.sail q) →
      (∀ p : Paths (D.loc s) (D.loc s), ∀ v w, (v,w) ∈ A.fiberGraph c M η L ha →
        ((B.tr _ _ (a.up a (D.sail p))).val *ᵥ v,(Q.tr s s (D.sail p)).val *ᵥ w) ∈
        A.fiberGraph c M η L ha) →
      ∃ (j : Matrix m n ℚ) (N : Matrix m m ℚ), JSP1045.Prym.Ray.Test B Q s a j N ∧
        ∀ v w, (v,w) ∈ A.fiberGraph c M η L ha ↔ j.map ρ *ᵥ w = v := by
  have nod := F.nodal A.axis.a (Z.bar_dim dim)
  have sw := F.exchange_chart A.axis.a (Z.bar_dim dim)
  have two := Z.two_at F A.axis.a dim pc A.center
  filter_upwards [A.spin_path (zero := zero),nod.range_eq_ker sw two A.hv] with ε sp ex
  intro L a ha lift tr
  obtain ⟨q,eq,hr⟩ := sp a ha
  obtain ⟨i,inj,im,rel⟩ := compact_rel E Z.reg (f (D.loc s)) A.g (A.compact_cut all)
    (F.exchange_proj A.axis.a) A.deck L (ex L.S L.spec L.T L.tr)
  let u := F.markedMinus (P := Z.cov) (t := a.lift 1) (ε := ε) A.axis.a c M (A.end_time ha) hc
  let j := i.comp η.toLinearMap
  have range : j.range = (L.logMinus (F.exchange_proj A.axis.a)).ker := by
    rw [show j = i.comp η.toLinearMap from rfl,
      LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr η.surjective),im]
  have r : (B.tr _ _ a.inertia).val = (B.betti (a.lift 1) (a.lift 1) (.mk q)).val.map ρ := by
    rw [eq,← ArithmeticSystem.map_betti]
    rfl
  have l := F.log_marked (P := Z.cov) (t := a.lift 1) (ε := ε)
    A.axis.a c hc M (A.end_time ha) L q hr
  obtain ⟨b,R,h,_,e⟩ := test_from_graph (B := B) (X := Q) (s := s) a u j
    (inj.comp η.injective) _ (L.log_sq _) range _ l r
    (A.rational c M η L ha) (fun v w => rel (u v) (η w)) lift tr
  exact ⟨b,R,h,e⟩

end JSP1045.Prym.MarkedSmoothing.Scope
#print axioms JSP1045.Prym.MarkedSmoothing.Scope.compact_test
