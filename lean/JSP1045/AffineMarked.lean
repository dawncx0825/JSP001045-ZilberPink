import JSP1045.SpreadEmbedding

/-! Moderate growth for periods of relative first cohomology of smooth
affine families with nonempty finite sets of sections. -/
noncomputable section
namespace JSP1045.PanelGrowth

open AlgebraicGeometry CategoryTheory Module Opposite SFT Set Filter _root_.Topology
open OAI.NumberTheory.Transcendence Geo Cell Betti Analytic Effective
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Jacobi.GrowthData Coefficients

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into Geo.toForm
  LogFam.space LogFam.Map.space LogFam.spaceScalar dRforms
attribute [local implicit_reducible] SFT.baseChangeFunctor

variable {H : Hall} {X : SchFT H.A}

lemma fiber_eval_hol (t : H.Pt) (a : Γ(X.X,⊤)) (z) :
    HolAt (fun y => (fiberPt t X y).val.evalΓ a) z := by
  have h : HolAt (fun y => (fiberPt t X y).val) z :=
    ((X.cart (Sp.map t.toRingHom)).hom.regAt_pt _).comp regAt_subtype_val
  refine ((Scheme.pt.regAt_eval (X.X.regOn_rawOf ⊤ a _ trivial)).comp h).congr ?_
  exact .of_forall fun y => (fiberPt t X y).val.eval_rawOf_top a

set_option maxHeartbeats 450000 in
theorem fiber_cost (X : SchFT H.A) [Smooth X.π] [IsAffine X.X] :
    HasFiberCost (H := H) X := by
  classical
  obtain ⟨J,_,F,c,s,hf⟩ := spread_embedding (H := H) X
  intro a
  obtain ⟨l,h,rfl⟩ := NForms.mk_surj X a
  let S := (l.flatMap Prod.snd).toFinset
  let G := fun z : TotalSpace H X => Sum.elim (F z) (fun i : S => z.val.evalΓ i.val)
  have cg : Continuous G := by
    refine continuous_pi fun i => ?_
    cases i with
    | inl j => exact (continuous_apply j).comp c
    | inr j => exact (Scheme.pt.continuous_evalΓ j.val).comp continuous_subtype_val
  have sg : SA univ G := by
    refine SA.pi fun i => ?_
    cases i with
    | inl j => exact SA.pi_iff.mp s j
    | inr j => exact eval_sa SA.self.val j.val
  have hg : ∀ t, HolImmersion (G ∘ fiberPt t X) := by
    intro t z
    refine HolImmersionAt.of_comp (g := fun (v : (J ⊕ S) → ℂ) j => v (Sum.inl j)) ?_ ?_ (hf t z)
    · exact regAt_pi.mpr fun j => regAt_apply (Sum.inl j : J ⊕ S)
    · refine regAt_pi.mpr fun i => ?_
      cases i with
      | inl j => exact (hf t z).holAt.apply j
      | inr j => exact fiber_eval_hol t j.val _
  have hd : ∀ b ∈ l.flatMap Prod.snd, ∃ j, ∀ z, G z j = z.val.evalΓ b :=
    fun b hb => ⟨.inr ⟨b,List.mem_toFinset.mpr hb⟩, fun _ => rfl⟩
  exact ⟨(J ⊕ S) × Bool,inferInstance,realCoord G,word_chart l h G cg sg hg hd⟩

variable [Geo.Comparison] [Smooth X.π]
    {A : Type} [Finite A] {y : A → (base (Sp H.A) ⟶ X)}

theorem affine_marked_moderate [IsAffine X.X] {n : Type} [Fintype n] [DecidableEq n]
    {W : Panel 2 H n} (q : Marking H n (Cell.pair (markMap y)) 1)
    (d : n → (Cell.pair (markMap y)).HN 1)
    (hp : ∀ s, FitsPeriod (X := Cell.pair (markMap y)) (i := 1) (H.seat (H.loc s))
      (q.b s) d (W.P s))
    (hv : W.Sound) (hi : W.BettiIntegral)
    (pc : ∀ t, PathConnectedSpace (X.pt (H.seat t))) (o : A) :
    Moderate W.P := by
  have := mark_affine (A := H.A) A
  intro S _ _ _ x cx sx k hk
  exact affine_moderate (W := W) (H := H) (y := y) q d hp hv hi pc o (fiber_cost X)
    (value_cost _) x cx sx k hk

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.fiber_cost
#print axioms JSP1045.PanelGrowth.affine_marked_moderate
