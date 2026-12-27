import JSP1045.AffineMarked
import JSP1045.PrymPureMoving
import JSP1045.PrymPureAffine
import JSP1045.PrymPureForms

/-! Moderate growth for absolute H¹ on every smooth quasi-projective
family with a sound, Betti integral comparison panel. -/
noncomputable section
namespace JSP1045.PanelGrowth
open Set _root_.Topology Filter Matrix AlgebraicGeometry CategoryTheory Module SFT
open scoped unitInterval
open OAI.NumberTheory.Transcendence Geo Cell Betti
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Jacobi.GrowthData Coefficients

variable {H : Hall} {X Y : SchFT H.A} {n : Type} {V : Set H.Pt} {m : ℕ}
  [Geo.Comparison]

theorem loop_tests_exist [Smooth X.π] [IsAffine X.X] (f : X ⟶ Y)
    (q : Marking H n (single Y) 1) (d : n → (single Y).HN 1)
    (hf : ∀ t, Function.Injective (pullB (H.seat t) ℂ 1 (singleMap f)))
    (x : (t : V) → Fin m → X.pt (H.seat t.val)) (p : ∀ t i, Path (x t i) (x t i))
    (sp : ∀ i, SA univ (fun z : V × I => (p z.1 i z.2).val))
    (cp : ∀ i, Continuous (fun z : V × I => (p z.1 i z.2).val))
    (sep : ∀ t : V, Function.Injective (fun c : cohom ℂ (X.pt (H.seat t.val)) 1 =>
      fun i => loopValue (p t i) c)) :
    Nonempty (PieceTests V q d m) := by
  refine ⟨{
    read := fun t => LinearMap.pi fun i => loop_read f t.val (p t i)
    separates := fun t _ _ e => hf t.val ((singleB (H.seat t.val) ℂ 1 X).injective (sep t e))
    flat := ?_
    maj := ?_ }⟩
  · intro r i j
    let w : C(I,H.Mark) := ⟨_,continuous_subtype_val.comp r.continuous⟩
    let z (t : I) : V := ⟨H.loc (w t),(r t).prop⟩
    have cz : Continuous z := (H.loc.continuous.comp w.continuous).subtype_mk _
    exact loop_flat f q w j (fun t => x (z t) i) (fun t => p (z t) i)
      ((cp i).comp ((cz.comp continuous_fst).prodMk continuous_snd))
  · intro i j
    let v := pullN 1 (singleMap f) (d j)
    suffices h : Maj (fun t : V => loopValue (p t i) (rawN X t.val.toRingHom 1 v)) by
      have h' (t : V) : rawN X t.val.toRingHom 1 v =
          singleB (H.seat t.val) ℂ 1 X (pullB _ ℂ 1 (singleMap f)
            ((single Y).periodN t.val.toRingHom 1 (d j))) :=
        congrArg (singleB (H.seat t.val) ℂ 1 X) (period_pull (singleMap f) t.val.toRingHom (d j))
      simp only [h'] at h
      exact h
    obtain ⟨a,ha,e⟩ := global_single (X := X) v
    obtain ⟨J,_,F,R,c⟩ := fiber_cost (H := H) X a
    rw [e]
    exact loop_maj ha c (fun t => x t i) (fun t => p t i) (sp i) (cp i)

variable [Fintype n] [DecidableEq n] {W : Panel 2 H n}

theorem single_moderate [Smooth Y.π] [IsQuasiProjective Y.π] (q : Marking H n (single Y) 1)
    (d : n → (single Y).HN 1)
    (hp : ∀ s, FitsPeriod (X := single Y) (i := 1) (H.seat (H.loc s)) (q.b s) d (W.P s))
    (hv : W.Sound) (hi : W.BettiIntegral) : Moderate W.P := by
  have : IsNoetherianRing H.A := Algebra.FiniteType.isNoetherianRing H.E _
  obtain ⟨X,f,_,_,hf⟩ := affine_projection Y
  have := total_space H X
  have : SASpace univ H.Pt := SASpace.of_embedding (bar_sa H) (bar_emb H).isEmbedding
  obtain ⟨A,_,P,sp,cov,hp'⟩ := joint_loops _ (totalFiber_sa H X)
  intro S _ _ _ z cz sz k hk
  refine PieceTests.moderate (H := H) (W := W) (q := q) (d := d)
    hv hi hp sp cov (fun a => ?_) z cz sz k hk
  obtain ⟨m,x,p,sa,cp,inj⟩ := hp' a
  let E (t : P a) := (totalEquiv H X t.val).symm
  refine ⟨m,loop_tests_exist f q d (fun t => hf (H.seat t))
    (fun t i => E t (x t i)) (fun t i => (p t i).map (E t).continuous)
    (fun i => (sa i).val) (fun i => continuous_subtype_val.comp (cp i)) ?_⟩
  exact fun t => loop_transport (E t) (p t) (inj t)

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.single_moderate
