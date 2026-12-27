import JSP1045.PrymFilCircleRows
import JSP1045.PrymDivTargetList
import JSP1045.PrymDivRelMap
import JSP1045.PrymDivWindowOpen
import JSP1045.AffineDetect
import OAI.NumberTheory.Transcendence.Geo.Analytic.PeriodIntegration
import JSP1045.PrymDivReadOpen

/-! The rational functional of a relative path in the marked
normalization, read through the Cartesian period chart. -/
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 225000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Matrix Function Module SFT
open OAI.NumberTheory.Transcendence Betti Cell PeriodBounds GeometricFamilies MarkedSystems
local notation "η" => algebraMap ℚ ℂ

variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n]
    {X : Cell (SchFT H.A)} {k : Type} [Field k]
    {U D : SchFT k} {i : D ⟶ U} {t : k →+* ℂ} {s : H.Mark}
    {φ : H.A →+* k} {f : Cell.Along (Cell.pair i) X (Sp.map φ)}
    {m : Marking H n X 1}
    {e : (Sp.map φ).pt (Sp.pt t) = H.seat (H.loc s)}
    {x y : D.pt (Sp.pt t)} (p : Path (i.an (Sp.pt t) x) (i.an (Sp.pt t) y))

theorem path_row (b : n → ℚ)
    (eval : ∀ u, b ⬝ᵥ u = 2 * relValue (i.an (Sp.pt t)) p
      (pairB (Sp.pt t) ℚ 1 i (f.pullB ℚ 1 e ((m.b s).equivFun.symm u)))) (v : n → ℂ) :
    (η ∘ b) ⬝ᵥ v = 2 * relValue (i.an (Sp.pt t)) p
      (pairB (Sp.pt t) ℂ 1 i (f.pullB ℂ 1 e (betti (m.b s) v))) := by
  let w := fun u => relValue (i.an (Sp.pt t)) p
      (pairB (Sp.pt t) ℂ 1 i (f.pullB ℂ 1 e (betti (m.b s) u)))
  let L : (n → ℂ) →ₗ[ℂ] ℂ := {
    toFun := fun u => 2 * w u
    map_add' := by intros; unfold w; rw [map_add,map_add,map_add,map_add,mul_add]
    map_smul' := by intros; unfold w; rw [map_smul,map_smul,map_smul,relValue_smul,
      RingHom.id_apply,smul_eq_mul,smul_eq_mul,mul_left_comm]
  }
  refine AntiMarking.row_dot_eval _ L (fun j => ?_) v
  let u := Pi.basisFun ℚ n j
  have eq : Pi.basisFun ℂ n j = η ∘ u := by
    funext a
    simp [u,Pi.basisFun_apply,Pi.single_apply,apply_ite]
  have bet : betti (m.b s) (η ∘ u) =
      X.coeffB (H.seat (H.loc s)) 1 η ((m.b s).equivFun.symm u) := by
    simp only [betti,Fintype.linearCombination_apply,Basis.equivFun_symm_apply,map_sum,
      LinearMap.map_smulₛₗ]
    rfl
  let z := f.pullB ℚ 1 e ((m.b s).equivFun.symm u)
  have coef : pairB _ ℂ 1 i ((Cell.pair i).coeffB (Sp.pt t) 1 η z) =
      (relPost _ (algebraMap ℚ ℂ).toAddMonoidHom).H 1 (pairB _ ℚ 1 i z) :=
    pairS_postS (SFT.anFunctor _) ℚ i (algebraMap ℚ ℂ).toAddMonoidHom z
  have val : b j = 2 * relValue (i.an (Sp.pt t)) p (pairB _ ℚ 1 i z) :=
    (show b j = b ⬝ᵥ u by unfold u; rw [Pi.basisFun_apply,dotProduct_single,mul_one]).trans (eval u)
  change 2 * w (Pi.basisFun ℂ n j) = η (b j)
  unfold w
  rw [eq,bet,← f.coeffB_pullB 1 e η,coef,relValue_post,val,map_mul,map_ofNat]
  rfl

theorem target_row {z : (Cell.pair i).HD 1} {v : n → k} {Q : Panel 2 H n}
    (read : ReadsTarget f m Q z v)
    (b : n → ℚ)
    (eval : ∀ u, b ⬝ᵥ u = 2 * relValue (i.an (Sp.pt t)) p
      (pairB (Sp.pt t) ℚ 1 i (f.pullB ℚ 1 e ((m.b s).equivFun.symm u)))) :
    (η ∘ b) ⬝ᵥ ((Q.P s).val *ᵥ (t ∘ ((2:k) • v))) =
      2 * (2 * relValue (i.an (Sp.pt t)) p
        (pairB (Sp.pt t) ℂ 1 i ((Cell.pair i).period t 1 z))) := by
  have q : t ∘ ((2:k) • v) = (2:ℂ) • (t ∘ v) := by
    funext j
    simp [smul_eq_mul,map_ofNat]
  rw [q,Matrix.mulVec_smul,dotProduct_smul,smul_eq_mul,path_row p b eval,read s t e]

section RelCart
variable {S T : Scheme.{0}} {A B : SFT S} {U D : SFT T}
    {i : A ⟶ B} {j : D ⟶ U} {g : S ⟶ T}
    {q : Cart g A D} {l : Cart g B U}
    (hq : q.Comm l i j) {a : S.pt ℂ} {b : T.pt ℂ} (h : g.pt a = b)

include hq in
theorem lift_cart_path {x y : D.pt b} (p : Path (j.an b x) (j.an b y)) :
    ∃ (x' y' : A.pt a) (γ : Path (i.an a x') (i.an a y')),
      (∀ t, l.an h (γ t) = p t) ∧
      ∀ v, relValue (i.an a) γ
        (pairB a ℚ 1 i ((Cell.Along.pairCart i j q l hq).pullB ℚ 1 h v)) =
          relValue (j.an b) p (pairB b ℚ 1 j v) := by
  obtain ⟨x',rfl⟩ := (q.ptHomeo h).surjective x
  obtain ⟨y',rfl⟩ := (q.ptHomeo h).surjective y
  let F := l.ptHomeo h
  have r (u) : i.an a u = F.symm (j.an b (q.ptHomeo h u)) :=
    F.eq_symm_apply.mpr (DFunLike.congr_fun (hq.an h) u)
  let γ := (p.map F.symm.continuous).cast (r x') (r y')
  have eq (t) : l.an h (γ t) = p t := F.apply_symm_apply _
  refine ⟨x',y',γ,eq,fun v => ?_⟩
  rw [Cell.Along.pairB_pullB_cart]
  exact relValue_pull _ _ (l.an h) (q.an h) (hq.an h) γ p eq _

variable {J : Hall} {k : Type} [Field k] {m : Type} [Fintype m] [DecidableEq m]
    {V W : SchFT J.A} {j₀ : W ⟶ V} {C F : SchFT k} {f : F ⟶ C}
    {u : Sp J.A ⟶ T} {φ : J.A →+* k}
    {r : Cart u W D} {s : Cart u V U} (hr : r.Comm s j₀ j)
    {d : Cart (Sp.map φ) F W} {c : Cart (Sp.map φ) C V}
    (hd : d.Comm c f j₀)
    {σ : k →+* ℂ} {ξ : J.Mark} (e : u.pt (J.seat (J.loc ξ)) = b)
    (w : (Sp.map φ).pt (Sp.pt σ) = J.seat (J.loc ξ))
    {N : Marking J m (Cell.pair j₀) 1}
    {Q : Panel 2 J m} {z : (Cell.pair f).HD 1} {v : m → k}
    (read : ReadsTarget (Cell.Along.pairCart _ _ _ _ hd) N Q z v)
    (θ : (m → ℚ) ≃ₗ[ℚ] (Cell.pair j).HB b ℚ 1)
    (rev : ∀ k, (Cell.Along.pairCart _ _ _ _ hr).pullB ℚ 1 e (θ k) = (N.b ξ).equivFun.symm k)

include hr hd rev read in
theorem lift_target_path {x y : D.pt b} (p : Path (j.an b x) (j.an b y)) :
    ∃ (x' y' : F.pt (Sp.pt σ)) (γ : Path (f.an (Sp.pt σ) x') (f.an (Sp.pt σ) y')),
      (∀ t, s.an e (c.an w (γ t)) = p t) ∧
      ∀ B : m → ℚ, (∀ x, B ⬝ᵥ x = 2 * relValue (j.an b) p (pairB b ℚ 1 j (θ x))) →
      (η ∘ B) ⬝ᵥ ((Q.P ξ).val *ᵥ (σ ∘ ((2:k) • v))) =
        2 * (2 * relValue (f.an (Sp.pt σ)) γ
          (pairB (Sp.pt σ) ℂ 1 f ((Cell.pair f).period σ 1 z))) := by
  obtain ⟨_,_,p',ep,vp⟩ := lift_cart_path hr e p
  obtain ⟨_,_,γ,ec,vc⟩ := lift_cart_path hd w p'
  refine ⟨_,_,γ,fun t => (congrArg (s.an e) (ec t)).trans (ep t),?_⟩
  intro B eval
  apply target_row (e := w) γ read B
  intro x
  rw [eval,vc,← rev,vp]

end RelCart

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.lift_target_path
#print axioms JSP1045.Prym.Graph.path_row
#print axioms JSP1045.Prym.Graph.target_row
end

/-! A relative class represented by a global form on the open curve
is read by a single ordinary cochain on that curve. Its endpoint
correction is zero, even for a nonsmooth path. -/
noncomputable section
set_option maxHeartbeats 160000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Function TopologicalSpace Opposite
open OAI.NumberTheory.Transcendence LogSch LogFam Geo Analytic Betti Cell Cx
variable {K : Type} [Field K] {X D : SchFT K} [Smooth X.π] [Etale D.π]
    (f : D ⟶ X) (σ : K →+* ℂ)
    {a : ((NΓ K).obj (op X)).E 1} {m : (omega X).Raw}

theorem relative_path [Geo.Comparison]
    (hg : ∀ p, algFormGerm a p = (algDiffStalk p).ι (m p))
    (ha : ((NΓ K).obj (op X)).Cycle a) :
    ∃ c : (cochain ℂ (X.pt (Sp.pt σ))).E 1,
      (cochain ℂ (X.pt (Sp.pt σ))).Cycle c ∧
      (∀ x, LocalPrimitive X (Sp.pt σ) c m x) ∧
      ∀ {x y : D.pt (Sp.pt σ)} (p : Path (f.an (Sp.pt σ) x) (f.an (Sp.pt σ) y)),
        pathEval p c = relValue (f.an (Sp.pt σ)) p (pairB (Sp.pt σ) ℂ 1 f
          ((pair f).period σ 1 (pairForm f 1 a 0))) := by
  have h := pairFormCycle_one f ha
  obtain ⟨c,hc,e,ec,eb⟩ := exists_relIntegral_rep (asForm_closed σ ha) (h.pull_asForm σ)
    (relRestrictSmooth_period_pairForm σ h)
  have ca := (rel_cycle_one_iff.mp hc).1
  refine ⟨_,ca,local_calculus σ hg ha ca ec,?_⟩
  intro x y p
  change (restrictSmooth ℂ _).f 0 (relCorrection (f.an (Sp.pt σ)) c) =
    Form.integralCochain 0 (asForm σ (0 : ((NΓ K).obj (op D)).E 0)) at eb
  rw [← e,relValue_cl p hc,evalZero_of_integral eb,evalZero_of_integral eb,map_zero]
  simp [Form.value]

variable (P : SNC K)
def openDiff (l : (logOmega P).Raw) : (omega P.U).Raw :=
  fun x => (P.logJ.allows x).omegaMap (l (P.j.hom x))

lemma openDiff_eq {l : (logOmega P).Raw} (h : (logOmega P).RegOn (leftOpen P) l) (x : P.U.X) :
    algFormGerm (X := P.U) (onOpen P h) x = (algDiffStalk x).ι (openDiff P l x) := by
  let t := P.logJ.allows x
  change t.map.f ((P.family.diff.stalk _).ι (l (P.j.hom x))) = _
  erw [t.map_ι]
  rfl

lemma openDiff_dx {l : (logOmega P).Raw} (x : P.U.X)
    (a r : P.bar.X.Raw)
    (h : l (P.j.hom x) = r (P.j.hom x) • (P.family.diff.stalk _).dx (a (P.j.hom x))) :
    openDiff P l x = P.j.hom.rawMap r x • ((od P.U).stalk x).dx (P.j.hom.rawMap a x) := by
  unfold openDiff
  rw [h]
  erw [map_smulₛₗ (P.logJ.allows x).omegaMap,(P.logJ.allows x).omegaMap_dx]
  all_goals rfl

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.relative_path
#print axioms JSP1045.Prym.Graph.openDiff_eq
#print axioms JSP1045.Prym.Graph.openDiff_dx
end

/-! A relative representative determines a central cochain with both
sheet values prescribed. Every open across-loop is evaluated on this
same cochain, with no adjustment of its endpoint values. -/
noncomputable section
set_option maxHeartbeats 245000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Matrix Function Module SFT
open OAI.NumberTheory.Transcendence Betti Cell PeriodBounds GeometricFamilies MarkedSystems Geo
open Central
local notation "η" => algebraMap ℚ ℂ

variable {T : Scheme.{0}} {U : SFT T} {L : U.X.Line} {a : U.X.Raw}
    (D : DoubleCover L (a^2)) (ha : L.Reg a) {b : T.pt ℂ}
    {J : Hall} {k : Type} [Field k] {m : Type} [Fintype m] [DecidableEq m]
    {V W : SchFT J.A} {j₀ : W ⟶ V} {P : SNC k} {E : SchFT k} {f : E ⟶ P.U}
    {u : Sp J.A ⟶ T} {φ : J.A →+* k}
    {r : Cart u W (nodes (X := U) D ha)} {s : Cart u V U}
    (hr : r.Comm s j₀ (Central.glue D ha))
    {d : Cart (Sp.map φ) E W} {c : Cart (Sp.map φ) P.U V}
    (hd : d.Comm c f j₀)
    {σ : k →+* ℂ} {ξ : J.Mark} (e : u.pt (J.seat (J.loc ξ)) = b)
    (w : (Sp.map φ).pt (Sp.pt σ) = J.seat (J.loc ξ))
    {N : Marking J m (Cell.pair j₀) 1}
    {Q : Panel 2 J m} {v : m → k}
    (θ : (m → ℚ) ≃ₗ[ℚ] (Cell.pair (Central.glue (X := U) D ha)).HB b ℚ 1)
    (rev : ∀ y, (Cell.Along.pairCart _ _ _ _ hr).pullB ℚ 1 e (θ y) = (N.b ξ).equivFun.symm y)

set_option quotPrecheck false
local notation "O" => (total (X := U) D ha).pt b
local notation "G" => (Central.glue (X := U) D ha).an b
local notation "R" => (Central.right (X := U) D ha).an b
local notation "S" => (Central.left (X := U) D ha).an b
local notation "τ" => (switch (X := U) D ha).an b

include rev in
theorem representative [Geo.Comparison] [Etale E.π]
    [DiscreteTopology ((nodes (X := U) D ha).pt b)]
    (dim : ∀ x, P.U.π.rdim x = 1)
    {l : (logOmega P).Raw} (reg : (logOmega P).RegOn (leftOpen P) l)
    (read : ReadsTarget (Cell.Along.pairCart _ _ _ _ hd) N Q
      (pairForm f 1 (onOpen P reg) 0) v) :
    let B := (c.ptHomeo w).trans (s.ptHomeo e)
    ∃ (c₀ : (cochain ℂ (P.U.pt (Sp.pt σ))).E 1) (A : (cochain ℂ O).E 1),
      (cochain ℂ (P.U.pt (Sp.pt σ))).Cycle c₀ ∧ (cochain ℂ O).Cycle A ∧
      (∀ x, LocalPrimitive P.U (Sp.pt σ) c₀ (openDiff P l) x) ∧
      (∀ {x y : P.U.pt (Sp.pt σ)} (p : Path x y),
        pathEval (p.map ((R).comp (⟨B,B.continuous⟩ : C(P.U.pt (Sp.pt σ),U.pt b))).continuous) A = pathEval p c₀ ∧
        pathEval (p.map ((S).comp (⟨B,B.continuous⟩ : C(P.U.pt (Sp.pt σ),U.pt b))).continuous) A = -pathEval p c₀) ∧
      ∀ {x y : (nodes (X := U) D ha).pt b} (p : Path (G x) (G y)),
      ∀ β : m → ℚ, (∀ u, β ⬝ᵥ u = 2 * relValue (G) p (pairB b ℚ 1 (Central.glue D ha) (θ u))) →
        (η ∘ β) ⬝ᵥ ((Q.P ξ).val *ᵥ (σ ∘ ((2:k) • v))) =
          pathEval (across D ha b p) A - pathEval ((across D ha b p).map (τ).continuous) A := by
  intro B
  have sub := NΓ_subsingleton_high P.U (i := 2) (fun x => by rw [dim];decide)
  obtain ⟨c₀,h₀,hc,eq⟩ := relative_path f σ (openDiff_eq P reg)
    ((Cx.cycle_iff (show (1:ℤ)+1=2 from rfl) _).mpr (sub.elim ..))
  obtain ⟨A,hA,h⟩ := sheet_cocycle_via D ha b B h₀
  refine ⟨c₀,A,h₀,hA,hc,h,?_⟩
  intro x y p β eval
  obtain ⟨_,_,γ,tr,hγ⟩ := lift_target_path hr hd e w read θ rev p
  rw [hγ β eval,← eq γ]
  symm
  apply sheet_across D ha b hA p
  obtain ⟨r₀,l₀⟩ := h γ
  exact ⟨(DFunLike.congr_fun (pathEval_congr (A := ℂ)
    (p := p.map (R).continuous)
    (q := γ.map ((R).comp (⟨B,B.continuous⟩ : C(P.U.pt (Sp.pt σ),U.pt b))).continuous)
    (fun t => congrArg (R) (tr t).symm)) A).trans r₀,
    (DFunLike.congr_fun (pathEval_congr (A := ℂ)
      (p := p.map (S).continuous)
      (q := γ.map ((S).comp (⟨B,B.continuous⟩ : C(P.U.pt (Sp.pt σ),U.pt b))).continuous)
      (fun t => congrArg (S) (tr t).symm)) A).trans l₀⟩

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.representative
end






