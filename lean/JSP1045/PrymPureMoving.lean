import JSP1045.PrymPureLoops
import JSP1045.MarkedModerate

/-! Absolute periods can be tested after pullback to an auxiliary
family. Flatness follows by evaluating on the cylinder swept out by
each loop. -/
noncomputable section
namespace JSP1045.PanelGrowth
open Set _root_.Topology Filter Matrix AlgebraicGeometry CategoryTheory Module SFT
open scoped unitInterval
open OAI.NumberTheory.Transcendence Geo Cell Betti
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Jacobi.GrowthData Coefficients
attribute [local instance] Betti.contractible_interval

theorem loop_square {X : Type} [TopologicalSpace X] (x : I → X)
    (p : ∀ t, Path (x t) (x t)) (cp : Continuous (fun z : I × I => p z.1 z.2))
    (a : cohom ℂ X 1) : loopValue (p 0) a = loopValue (p 1) a := by
  obtain ⟨c,h,rfl⟩ := Cx.cl_surj a
  let F := (⟨_,cp⟩ : C(I × I,X))
  obtain ⟨b,hb⟩ := (Cx.exact_iff.mp (cohom_subsingleton_contractible (by decide)) _
    (h.map (pull ℂ F))).exists_d_eq (i := 0) (by decide)
  let v := evalZero b
  have edge {z w} (q : Path z w) (r : I → I × I) (cr : Continuous r)
      (eq : ∀ t, F (r t) = q t) :
      pathEval q c = v (r 1) - v (r 0) := by
    let R : Path (r 0) (r 1) := ⟨⟨r,cr⟩,rfl,rfl⟩
    rw [← pathEval_congr (p := R.map F.continuous) (q := q) eq,← pathEval_pull,← hb,pathEval_d]
  have cx : Continuous x := (cp.comp (continuous_id.prodMk
    (continuous_const (y := (0 : I))))).congr (fun t => (p t).source)
  let r : Path (x 0) (x 1) := ⟨⟨x,cx⟩,rfl,rfl⟩
  have he := (edge r (fun t => (t,0)) (by fun_prop) (fun t => (p t).source)).symm.trans
    (edge r (fun t => (t,1)) (by fun_prop) (fun t => (p t).target))
  rw [loopValue_cl _ h,loopValue_cl _ h,edge (p 0) (fun t => (0,t)) (by fun_prop) (fun _ => rfl),
    edge (p 1) (fun t => (1,t)) (by fun_prop) (fun _ => rfl)]
  rw [sub_eq_iff_eq_add.mp he]
  abel

theorem probe_loop {S : Scheme.{0}} (X : SFT S) (e : C(I,S.pt ℂ))
    (x : (t : I) → X.pt (e t)) (p : ∀ t, Path (x t) (x t))
    (cp : Continuous (fun z : I × I => (p z.1 z.2).val)) (v : (single X).probeB e ℂ 1) :
    let w (t : I) := loopValue (p t) (singleB (e t) ℂ 1 X ((single X).evB ℂ 1 e t rfl v))
    w 0 = w 1 := by
  have h (t) : loopValue (p t) (singleB (e t) ℂ 1 X ((single X).evB ℂ 1 e t rfl v)) =
      loopValue ((p t).map (intoProbe e X t).continuous)
        (singleS (SFT.anProbe e) ℂ 1 X v) := by
    let τ := Functor.whiskerLeft (SFT.anOver S) (SpaceOver.ev e t rfl)
    exact (congrArg (loopValue (p t)) (singleS_natS (A := X) (i := 1) _ ℂ τ v)).trans
      (loopValue_pull (intoProbe e X t) (p t) _)
  dsimp only
  rw [h,h]
  exact loop_square (fun t => intoProbe e X t (x t))
    (fun t => (p t).map (intoProbe e X t).continuous)
    ((cp.prodMk continuous_fst).subtype_mk _) _

variable {H : Hall} {X Y : SchFT H.A} {n : Type} {V : Set H.Pt} {m : ℕ}

def loop_read (f : X ⟶ Y) (t : H.Pt) {x : X.pt (H.seat t)} (p : Path x x) :
    Module.Dual ℂ ((single Y).HB (H.seat t) ℂ 1) where
  toFun c := loopValue p (singleB (H.seat t) ℂ 1 X (pullB _ ℂ 1 (singleMap f) c))
  map_add' _ _ := by rw [map_add,map_add,map_add]
  map_smul' _ _ := by rw [map_smul,map_smul,loopValue_smul]; rfl

theorem loop_flat (f : X ⟶ Y) (q : Marking H n (single Y) 1) (w : C(I,H.Mark)) (j : n)
    (x : (t : I) → X.pt (H.seat (H.loc (w t)))) (p : ∀ t, Path (x t) (x t))
    (cp : Continuous (fun z : I × I => (p z.1 z.2).val)) :
    let v (t : I) := loop_read f (H.loc (w t)) (p t)
      ((single Y).castB (H.seat (H.loc (w t))) 1 ℚ ℂ (q.b (w t) j))
    v 0 = v 1 := by
  let e := (H.seat.comp H.loc).comp w
  obtain ⟨b,hb⟩ := q.flat w j
  let a := (algebraMap ℚ ℂ).toAddMonoidHom
  let c := (single Y).postS (SFT.anProbe e) 1 a b
  have eq (t) : (single Y).castB (H.seat (H.loc (w t))) 1 ℚ ℂ (q.b (w t) j) =
      (single Y).evB ℂ 1 e t rfl c := by
    rw [← hb t,castB_apply]
    exact (single Y).postS_evB ℚ 1 e a t rfl b
  dsimp only
  rw [eq,eq]
  have a (t) : loop_read f (H.loc (w t)) (p t) ((single Y).evB ℂ 1 e t rfl c) =
      loopValue (p t) (singleB (e t) ℂ 1 X ((single X).evB ℂ 1 e t rfl
        (pullS (SFT.anProbe e) ℂ 1 (singleMap f) c))) :=
    congrArg (fun z => loopValue (p t) (singleB (e t) ℂ 1 X z))
      (pullS_evB ℂ 1 e (singleMap f) t rfl c)
  rw [a,a]
  exact probe_loop X e x p cp _

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.loop_flat
