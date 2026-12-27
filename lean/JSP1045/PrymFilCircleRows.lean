import JSP1045.PrymFilSlow
import JSP1045.PrymStarMinus
import JSP1045.PrymAntiCart
import OAI.NumberTheory.Transcendence.Lefschetz.StiffGeometry
import JSP1045.PrymDivComplexRead
import JSP1045.PrymLoopCenter
import JSP1045.PrymFilStrip
import JSP1045.PrymLoopNeck
import JSP1045.PrymDivAnnulus
import JSP1045.PrymNearEndAxis
import JSP1045.PrymFilJoin
import JSP1045.PrymFilReady
import JSP1045.PrymFilDirect
import JSP1045.PrymDivRayObserve
import JSP1045.PrymRelayAxial



/-! Evaluation after moving a closed path through the two disks. -/
noncomputable section
set_option maxHeartbeats 300000
namespace JSP1045.Prym.WholeCover
open AlgebraicGeometry CategoryTheory Scheme Function Set Matrix
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems Betti
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Central Near
open scoped unitInterval

variable {K J : Hall} {X : SchFT K.A} {L : X.X.Line} {s h : X.X.Raw}
    {W : BranchSystem L s h X.π} {u : Pass J K} {C : FreeBase (hallChart J) W.ι}
    (F : WholeCover W u C) {P : InteriorCover W u C}
    (c : SFT.Cart (Sp.map C.star.loc.ψ) P.curve F.curve)
    (hc : c.Comm c P.flip F.flip)
    {b : (Sp (MvPolynomial C.ι J.E)).pt ℂ} {y : C.forget.An b} (a : SectionAt (W := W) y)
    {m : Type} [Fintype m] [DecidableEq m]
    {B : ArithmeticSystem 2 C.star.U.H m}
    (M : AntiMarking P.curve P.flip B)
    {x t : C.star.U.H.Mark} {ε : ℝ}
    (e : (Sp.map C.star.loc.ψ).pt (C.star.U.H.seat (C.star.U.H.loc x)) = (a.j ε).val)
    {z : fiber (F.proj a) ε} {w : P.curve.pt (C.star.U.H.seat (C.star.U.H.loc t))}

theorem read_shift [StiffGeometry]
    (γ : Path z z) (δ : Path w w) (p : Path (C.star.U.H.loc x) (C.star.U.H.loc t))
    (f : C(I × I,F.curve.X.pt ℂ))
    (hf : ∀ q, F.curve.π.pt (f q) = (Sp.map C.star.loc.ψ).pt (C.star.U.H.seat (p q.1)))
    (left : ∀ i, f (0,i) = F.above a (γ i).val)
    (right : ∀ i, f (1,i) = c.hom.pt (δ i).val)
    (edge : ∀ i, f (i,0) = f (i,1))
    (T : GL m ℚ) (tr : B.betti x t (.mk p) * T = 1) (v : m → ℚ) :
    loopValue γ (F.markedMinus (P := P) (t := x) (ε := ε) a c M e hc (T.val *ᵥ v)).val =
      M.evalLoop (s := t) δ v := by
  let g := fromView (F.starView (P := P) (x := C.star.U.H.loc x) (t := (ε:ℂ)) c a e)
  have val := Central.loop_through c C.star.U.H.seat p P.stiff (γ.map g.continuous) δ f hf
    (fun i => (left i).trans (F.star_loc (P := P) (x := C.star.U.H.loc x) (t := (ε:ℂ))
      c a e (γ i)).symm) right edge (M.coord x (T.val *ᵥ v)).val
  have tm : (B.betti x t (.mk p)).val *ᵥ T.val *ᵥ v = v := by
    rw [mulVec_mulVec,← Units.val_mul,tr,Units.val_one,one_mulVec]
  have move := M.coord_tr P.stiff x t p (T.val *ᵥ v)
  have act := move.trans (congrArg (fun u => (M.coord t u).val) tm)
  have read := val.trans (congrArg (fun u => loopValue δ
    (singleB (C.star.U.H.seat (C.star.U.H.loc t)) ℚ 1 P.curve u)) act)
  change loopValue γ (pullH ℚ g 1 (singleB _ ℚ 1 P.curve (M.coord x (T.val *ᵥ v)).val)) = _
  rw [pullH_apply,loopValue_pull]
  exact read
end JSP1045.Prym.WholeCover
#print axioms JSP1045.Prym.WholeCover.read_shift
end




/-! One comparison of marked coordinates fixes the comparison
of every loop along the new axis. -/
noncomputable section
set_option maxHeartbeats 240000
namespace JSP1045.Prym.AntiMarking
open AlgebraicGeometry CategoryTheory Matrix Function Module SFT
open OAI.NumberTheory.Transcendence Betti Cell PeriodBounds GeometricFamilies MarkedSystems
variable {H J : Hall} {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {X : SchFT H.A} {j : X ⟶ X} {Y : SchFT J.A} {k : Y ⟶ Y}
    {R : ArithmeticSystem 2 H n} {S : ArithmeticSystem 2 J m}
    (M : AntiMarking X j R) (N : AntiMarking Y k S)
    (f : Pass J H) (a : Cart (Sp.map f.ψ) Y X)
    (C : Matrix n m ℚ) {s : J.Mark}
    (co : ∀ x, M.pulledCoord f a s (C *ᵥ x) = (N.coord s x).val)
    [Smooth Y.π] [IsProjective Y.π] (ha : a.Comm a k j)

include co ha in
lemma match_all [StiffGeometry] (t : J.Mark) (x : m → ℚ) :
    M.pulledCoord f a t (C *ᵥ x) = (N.coord t x).val := by
  have h : (single Y).Stiff (SFT.anOver _) J.seat :=
    Cell.stiff_of_smooth _ _ (fun _ => IsProjective.isProper Y.π)
      (fun _ => inferInstanceAs (Smooth Y.π))
  obtain ⟨L,e⟩ := M.cart f a ha
  let q := PathConnectedSpace.somePath s t
  rw [← e,← L.marked_tr h s t q,← N.marked_tr h s t q,e,co]

include co ha in
theorem read_cart [StiffGeometry] (t : J.Mark)
    {y : Y.pt (J.seat (J.loc t))} (γ : Path y y) (x : m → ℚ) :
    M.evalLoop (s := f.lift t)
        (γ.map (a.an (f.seatOfEq (f.loc_lift t).symm)).continuous) (C *ᵥ x) =
      N.evalLoop (s := t) γ x := by
  let e := f.seatOfEq (f.loc_lift t).symm
  change _ = loopValue γ (singleB _ ℚ 1 Y (N.coord t x).val)
  rw [← M.match_all N f a C co ha t x]
  change _ = loopValue γ (singleB _ ℚ 1 Y
    ((Along.singleCart a).pullB ℚ 1 e (M.coord (f.lift t) (C *ᵥ x)).val))
  rw [Along.singleB_pullB_cart,pullH_apply,loopValue_pull]
  rfl

end JSP1045.Prym.AntiMarking
#print axioms JSP1045.Prym.AntiMarking.read_cart
end



/-! The complex row of a moving cycle is the scalar extension of
its rational row in the anti-invariant marking. -/
noncomputable section
set_option maxHeartbeats 230000
namespace JSP1045.Prym.AntiMarking
open AlgebraicGeometry CategoryTheory Matrix Function Module SFT
open OAI.NumberTheory.Transcendence Betti Cell PeriodBounds GeometricFamilies MarkedSystems
local notation "η" => algebraMap ℚ ℂ

variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n]
    {X : SchFT H.A} {j : X ⟶ X} {R : ArithmeticSystem 2 H n}
    (M : AntiMarking X j R) {s : H.Mark} {x : X.pt (H.seat (H.loc s))}
    (γ : Path x x)

def loopRow : n → ℚ := fun i => M.evalLoop (s := s) γ (Pi.basisFun ℚ n i)

theorem row_dot_eval {K : Type} [Field K] (u : n → K)
    (L : (n → K) →ₗ[K] K) (e : ∀ i, L (Pi.basisFun K n i) = u i)
    (v : n → K) : u ⬝ᵥ v = L v := by
  let f : (n → K) →ₗ[K] K := {
    toFun := fun x => u ⬝ᵥ x
    map_add' := fun _ _ => dotProduct_add ..
    map_smul' := fun _ _ => dotProduct_smul ..
  }
  have eq : f = L := by
    apply (Pi.basisFun K n).ext
    intro i
    rw [e]
    change u ⬝ᵥ (Pi.basisFun K n i) = _
    rw [Pi.basisFun_apply,dotProduct_single,mul_one]
  exact DFunLike.congr_fun eq v

theorem loopRow_rat (v : n → ℚ) :
    M.loopRow (s := s) γ ⬝ᵥ v = M.evalLoop (s := s) γ v :=
  row_dot_eval _ _ (fun _ => rfl) v

theorem loopRow_complex (v : n → ℂ) :
    (η ∘ M.loopRow (s := s) γ) ⬝ᵥ v =
      loopValue γ (singleB (H.seat (H.loc s)) ℂ 1 X (M.readC s v)) := by
  let L : (n → ℂ) →ₗ[ℂ] ℂ := {
    toFun := fun w => loopValue γ (singleB _ ℂ 1 X (M.readC s w))
    map_add' := by intros;rw [map_add,map_add,map_add]
    map_smul' := by intros;rw [map_smul,map_smul,loopValue_smul,RingHom.id_apply]
  }
  refine row_dot_eval _ L (fun i => ?_) v
  have eq : Pi.basisFun ℂ n i = η ∘ (Pi.basisFun ℚ n i) := by
    funext j
    simp [Pi.basisFun_apply,Pi.single_apply,apply_ite]
  change loopValue γ (singleB _ ℂ 1 X (M.readC s (Pi.basisFun ℂ n i))) = _
  rw [eq,M.readC_rat]
  let w := (M.coord s (Pi.basisFun ℚ n i)).val
  have e : singleB _ ℂ 1 X ((single X).coeffB (H.seat (H.loc s)) 1 η w) =
      (Betti.post _ (algebraMap ℚ ℂ).toAddMonoidHom).H 1 (singleB _ ℚ 1 X w) :=
    singleS_postS (SFT.anFunctor _) ℚ (algebraMap ℚ ℂ).toAddMonoidHom w
  rw [e,loopValue_post]
  rfl
end JSP1045.Prym.AntiMarking
#print axioms JSP1045.Prym.AntiMarking.loopRow_complex
end


/-! A loop in the total space determines one rational row along
every connected interval on which the marks vary continuously. -/
noncomputable section
set_option maxHeartbeats 250000
namespace JSP1045.Prym.AntiMarking
open AlgebraicGeometry CategoryTheory Function SFT
open OAI.NumberTheory.Transcendence Betti Cell PeriodBounds.MarkedSystems
open scoped unitInterval
variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n]
    {X : SchFT H.A} {j : X ⟶ X} {R : ArithmeticSystem 2 H n}
    (M : AntiMarking X j R)
    {S : Scheme.{0}} {Y : SFT S} {e : Sp H.A ⟶ S} (c : Cart e X Y)
    {s : H.Mark}

theorem lift_loop (g : C(I,Y.X.pt ℂ)) (closed : g 0 = g 1)
    (p : ∀ i, Y.π.pt (g i) = e.pt (H.seat (H.loc s))) :
    ∃ (x : X.pt (H.seat (H.loc s))) (γ : Path x x), ∀ i, c.hom.pt (γ i).val = g i := by
  let h := c.ptHomeo (s := H.seat (H.loc s)) rfl
  let f (i : I) := h.symm ⟨g i,p i⟩
  have cf : Continuous f := h.symm.continuous.comp (g.continuous.subtype_mk p)
  have ed : f 1 = f 0 := congrArg h.symm (Subtype.ext closed.symm)
  refine ⟨f 0,⟨⟨f,cf⟩,rfl,ed⟩,fun i => ?_⟩
  exact congrArg Subtype.val (h.apply_symm_apply ⟨g i,p i⟩)

theorem read_family (st : (single X).Stiff (SFT.anOver _) H.seat)
    {T : Type} [TopologicalSpace T] [PathConnectedSpace T]
    (a : C(T,H.Mark)) (g : C(T × I,Y.X.pt ℂ))
    (closed : ∀ t, g (t,0) = g (t,1))
    (p : ∀ z, Y.π.pt (g z) = e.pt (H.seat (H.loc (a z.1)))) :
    ∃ l : (n → ℚ) →ₗ[ℚ] ℚ, ∀ t : T, ∃ (x : X.pt (H.seat (H.loc (a t)))) (γ : Path x x),
      (∀ i, c.hom.pt (γ i).val = g (t,i)) ∧ M.evalLoop (s := a t) γ = l := by
  obtain ⟨t₀⟩ := (inferInstance : Nonempty T)
  have h (t : T) := lift_loop c (s := a t)
    (⟨fun i => g (t,i),by fun_prop⟩ : C(I,Y.X.pt ℂ)) (closed t) (fun i => p (t,i))
  obtain ⟨x₀,γ₀,e₀⟩ := h t₀
  refine ⟨M.evalLoop (s := a t₀) γ₀,fun t => ?_⟩
  obtain ⟨x,γ,v⟩ := h t
  let j := PathConnectedSpace.somePath t t₀
  let f : C(I × I,Y.X.pt ℂ) := ⟨fun z => g (j z.1,z.2),by fun_prop⟩
  refine ⟨x,γ,v,M.evalLoop_eq c st (j.map a.continuous) γ γ₀ f
    (fun z => p (j z.1,z.2)) (fun i => ?_) (fun i => ?_) (fun i => closed (j i))⟩
  · change g (j 0,i) = _
    rw [j.source];exact (v i).symm
  · change g (j 1,i) = _
    rw [j.target];exact (e₀ i).symm
end JSP1045.Prym.AntiMarking
#print axioms JSP1045.Prym.AntiMarking.read_family
end




/-! The top edge of a family of loops has a single rational row.
The endpoint parameters may be specified on a punctured germ only. -/
noncomputable section
set_option maxHeartbeats 260000
namespace JSP1045.Prym.AntiMarking
open AlgebraicGeometry CategoryTheory Function SFT Filter _root_.Topology Set
open OAI.NumberTheory.Transcendence Betti Cell PeriodBounds.MarkedSystems
open scoped unitInterval
local notation "𝓕" => 𝓝[>] (0:ℝ)

variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n]
    {X : SchFT H.A} {j : X ⟶ X} {R : ArithmeticSystem 2 H n}
    (M : AntiMarking X j R)
    {S : Scheme.{0}} {Y : SFT S} {e : Sp H.A ⟶ S} (c : Cart e X Y)
    {p : C(Y.X.pt ℂ,ℂ)} {q : ℂ × I → S.pt ℂ}
    (L : Near.Vary.Loop p Y.π.pt q)
    {a : ℝ → H.Mark} (ca : ∀ᶠ ε : ℝ in 𝓕, ContinuousAt a ε)
    (endpt : ∀ᶠ ε : ℝ in 𝓕, q ((ε:ℂ)^2,1) = e.pt (H.seat (H.loc (a ε))))

include ca endpt in
theorem read_near (st : (single X).Stiff (SFT.anOver _) H.seat) :
    ∃ l : n → ℚ, ∀ᶠ ε : ℝ in 𝓕, ∃ g : ε ∈ Ico 0 L.r,
      ∃ (x : X.pt (H.seat (H.loc (a ε)))) (γ : Path x x),
      (∀ i, c.hom.pt (γ i).val = L.f ((⟨ε,g⟩,1),i)) ∧ M.loopRow (s := a ε) γ = l := by
  obtain ⟨r,pos,h⟩ := (nhdsGT_basis_Ioc_of_exists_gt ⟨(1:ℝ),zero_lt_one⟩).mem_iff.mp
    (ca.and (endpt.and (Ioo_mem_nhdsGT L.pos : ∀ᶠ ε : ℝ in 𝓕, ε ∈ Ioo 0 L.r)))
  let T := Ioo (0:ℝ) r
  have : PathConnectedSpace T := isPathConnected_iff_pathConnectedSpace.mp
    (isOpen_Ioo.isConnected_iff_isPathConnected.mp (isConnected_Ioo pos))
  have ok (ε : T) := h (Ioo_subset_Ioc_self ε.prop)
  let f : C(T,H.Mark) := ⟨_,(show ContinuousOn a T from
    fun i hi => (ok ⟨i,hi⟩).1.continuousWithinAt).domRestrict⟩
  let z (ε : T) : Ico (0:ℝ) L.r := ⟨ε.val,(ok ε).2.2.1.le,(ok ε).2.2.2⟩
  let g : C(T × I,Y.X.pt ℂ) := ⟨fun w => L.f ((z w.1,1),w.2),by unfold z;fun_prop⟩
  have b (w : T × I) : Y.π.pt (g w) = e.pt (H.seat (H.loc (f w.1))) :=
    (L.project (z w.1,1) w.2).trans (ok w.1).2.1
  obtain ⟨u,hu⟩ := M.read_family c st f g (fun t => L.edge (z t,1)) b
  refine ⟨fun i => u (Pi.basisFun ℚ n i),?_⟩
  filter_upwards [Ioo_mem_nhdsGT pos] with ε he
  obtain ⟨x,γ,eq,t⟩ := hu ⟨ε,he⟩
  exact ⟨(z ⟨ε,he⟩).prop,x,γ,eq,funext fun i => DFunLike.congr_fun t _⟩

lemma continuous_positive_index {r : ℝ} (hr : 0 < r) {i : ℝ → I}
    (e : ∀ᶠ ε : ℝ in 𝓕, (i ε:ℝ)*r = ε^2) :
    ∀ᶠ ε : ℝ in 𝓕, ContinuousAt i ε := by
  have m : ∀ᶠ ε : ℝ in 𝓕, ∀ᶠ t in 𝓝 ε, (i t:ℝ)*r = t^2 := by
    filter_upwards [eventually_eventually_nhdsWithin.mpr e,self_mem_nhdsWithin] with ε h he
    rwa [nhdsWithin_eq_nhds.mpr (isOpen_Ioi.mem_nhds he)] at h
  filter_upwards [m] with ε he
  apply IsInducing.subtypeVal.continuousAt_iff.mpr
  exact ((continuous_id.pow 2).div_const r).continuousAt.congr
    (he.mono fun t ht => ((eq_div_iff hr.ne').mpr ht).symm)
end JSP1045.Prym.AntiMarking
#print axioms JSP1045.Prym.AntiMarking.read_near
end




/-! The rational test row on the moving disk evaluates the class
in the proper frozen disk, in the coordinates from the reference mark. -/
noncomputable section
set_option maxHeartbeats 310000
namespace JSP1045.Prym.WholeCover
open AlgebraicGeometry CategoryTheory Scheme Function Set Matrix SFT Filter _root_.Topology
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems Betti
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Near
open scoped unitInterval

variable {K J H : Hall} {X : SchFT K.A} {L : X.X.Line} {s h : X.X.Raw}
    {W : BranchSystem L s h X.π} {u : Pass J K} {C : FreeBase (hallChart J) W.ι}
    (F : WholeCover W u C) {P : InteriorCover W u C}
    (c : SFT.Cart (Sp.map C.star.loc.ψ) P.curve F.curve)
    (hc : c.Comm c P.flip F.flip)
    {b : (Sp (MvPolynomial C.ι J.E)).pt ℂ} {y : C.forget.An b} (a : SectionAt (W := W) y)
    {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {B : ArithmeticSystem 2 C.star.U.H m}
    (M : AntiMarking P.curve P.flip B)
    {Y : SchFT H.A} {j : Y ⟶ Y} {R : ArithmeticSystem 2 H n}
    (N : AntiMarking Y j R) (v : Pass H C.star.U.H) (k : Cart (Sp.map v.ψ) Y P.curve)
    (D : Matrix m n ℚ) {s₀ : H.Mark}
    (co : ∀ x, M.pulledCoord v k s₀ (D *ᵥ x) = (N.coord s₀ x).val)
    [Smooth Y.π] [IsProjective Y.π] (hk : k.Comm k j P.flip)
    {p : C(F.curve.X.pt ℂ,ℂ)} {q : ℂ × I → (Sp C.Y.A).pt ℂ}
    (L₀ : Vary.Loop p F.curve.π.pt q) (l : LiftedLoop (F.proj a))
    {x : C.star.U.H.Mark} {t : H.Mark} {ε : ℝ}
    (e : (Sp.map C.star.loc.ψ).pt (C.star.U.H.seat (C.star.U.H.loc x)) = (a.j (ε^2:ℝ)).val)
    {z : Y.pt (H.seat (H.loc t))}

include co hk in
theorem measured_loop [StiffGeometry] (g : ε ∈ Ico 0 l.r) (g₁ : ε ∈ Ico 0 L₀.r)
    (left : ∀ i, F.above a (l.f (⟨ε,g⟩,i)) = L₀.f ((⟨ε,g₁⟩,0),i))
    (δ : Path z z)
    (right : ∀ i, (k.comp c).hom.pt (δ i).val = L₀.f ((⟨ε,g₁⟩,1),i))
    (γ : Path (C.star.U.H.loc x) (C.star.U.H.loc (v.lift t)))
    (proj : ∀ h, (Sp.map C.star.loc.ψ).pt (C.star.U.H.seat (γ h)) = q ((ε:ℂ)^2,h))
    (T : GL m ℚ) (tr : B.betti x (v.lift t) (.mk γ) * T = 1) (w : n → ℚ) :
    N.loopRow (s := t) δ ⬝ᵥ w =
      loopValue (l.nearby g) (F.markedMinus (P := P) (t := x) (ε := ε^2)
        a c M e hc (T.val *ᵥ D *ᵥ w)).val := by
  let f : C(I × I,F.curve.X.pt ℂ) :=
    ⟨fun z => L₀.f ((⟨ε,g₁⟩,z.1),z.2),by fun_prop⟩
  let r := k.an (v.seatOfEq (v.loc_lift t).symm)
  have he (i : I) : f (1,i) = c.hom.pt ((δ.map r.continuous) i).val := by
    have a := (right i).symm
    change _ = (k.hom ≫ c.hom).pt (δ i).val at a
    rw [Scheme.pt.pt_comp] at a
    exact a
  rw [N.loopRow_rat,← M.read_cart N v k D co hk t δ w]
  exact (F.read_shift (P := P) (x := x) (t := v.lift t) (ε := ε^2) c hc a M e
    (l.nearby g) (δ.map r.continuous) γ f
    (fun z => (L₀.project (⟨ε,g₁⟩,z.1) z.2).trans (proj z.1).symm)
    (fun i => (left i).symm) he (fun i => L₀.edge (⟨ε,g₁⟩,i)) T tr (D *ᵥ w)).symm

end JSP1045.Prym.WholeCover
#print axioms JSP1045.Prym.WholeCover.measured_loop
end




/-! Read a local smoothing through the positive meridian. The restriction
to a small open neighborhood factors through its annulus. -/
noncomputable section
set_option maxHeartbeats 220000
namespace JSP1045.Prym.Near
open Set Function Filter _root_.Topology Metric
open OAI.NumberTheory.Transcendence Betti
open scoped unitInterval

variable {X : Type} [TopologicalSpace X] {ε R : ℝ} {A : Set ℂ}

lemma ring_mid (h : RingBand.Radial A ε) (t : I) :
    (h.back (genLoop t)).val = (Neck.mid ε (2 * Real.pi * (t:ℝ))).1 := by
  change (ε / ‖(genLoop t:ℂ)‖) • (genLoop t:ℂ) = circleMap 0 ε _
  rw [genLoop_apply,coe_cexp,circleMap_zero,Complex.real_smul]
  have e : (2 * (Real.pi:ℂ) * Complex.I) * (t:ℝ) =
      ((2 * Real.pi * (t:ℝ):ℝ):ℂ) * Complex.I := by push_cast;ring
  rw [e,Complex.norm_exp_ofReal_mul_I,div_one]

lemma ring_zero (h : RingBand.Radial A ε) (f : C(A,X))
    {x : X} (γ : Path x x) (c : cohom ℚ X 1)
    (eq : ∀ t, f (h.back (genLoop t)) = γ t) (hc : loopValue γ c = 0) :
    pullH ℚ f 1 c = 0 := by
  have H := h.homotopic (h.back.comp h.incl) (fun _ => rfl)
  have z : pullH ℚ h.back 1 (pullH ℚ f 1 c) = 0 := by
    apply loopValue_genLoop_bijective.injective
    rw [map_zero,← pullH_comp_apply,pullH_apply,loopValue_pull]
    exact (DFunLike.congr_fun (loopValue_congr (q := γ) eq) c).trans hc
  have v := congrArg (pullH ℚ h.incl 1) z
  rwa [← pullH_comp_apply,pullH_eq_of_homotopic ℚ H,pullH_id,LinearMap.id_apply,map_zero] at v

def annular (ε R : ℝ) := {z : ℂ | ε^2/R < ‖z‖ ∧ ‖z‖ < R}

lemma radial (he : 0 < ε) (er : ε < R) : RingBand.Radial (annular ε R) ε :=
  RingBand.opened (div_nonneg (sq_nonneg _) (he.trans er).le)
    ((div_lt_iff₀ (he.trans er)).mpr (by rw [sq];exact mul_lt_mul_of_pos_left er he)) er rfl

def curvePt (ε : ℝ) (z : ℂ) := (z,(ε:ℂ)^2 / z)

lemma curvePt_mem (he : 0 < ε) (er : ε < R) (z : annular ε R) :
    curvePt ε z ∈ ball (0:ℂ × ℂ) R ∧ (curvePt ε z).1 * (curvePt ε z).2 = (ε:ℂ)^2 := by
  have n := (radial he er).nonzero z
  refine ⟨?_,mul_div_cancel₀ _ n⟩
  rw [mem_ball_zero_iff,Prod.norm_def,max_lt_iff]
  refine ⟨z.prop.2,?_⟩
  change ‖(ε:ℂ)^2/z.val‖ < R
  rw [norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg he.le,div_lt_iff₀ (norm_pos_iff.mpr n),mul_comm]
  exact (div_lt_iff₀ (he.trans er)).mp z.prop.1

lemma annular_mem (he : 0 < ε) (er : ε < R) (w : ℂ × ℂ)
    (hw : w ∈ ball 0 R) (ht : w.1*w.2 = (ε:ℂ)^2) :
    w.1 ∈ annular ε R ∧ curvePt ε w.1 = w := by
  have n : w.1 ≠ 0 := left_ne_zero_of_mul (show w.1 * w.2 ≠ 0 by
    rw [ht]
    exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr he.ne'))
  rw [mem_ball_zero_iff,Prod.norm_def,max_lt_iff] at hw
  have e := congrArg norm ht
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg he.le] at e
  refine ⟨⟨(div_lt_iff₀ (he.trans er)).mpr (e.symm.trans_lt
    (mul_lt_mul_of_pos_left hw.2 (norm_pos_iff.mpr n))),hw.1⟩,Prod.ext rfl ?_⟩
  change (ε:ℂ)^2/w.1 = w.2
  rw [← ht,mul_div_cancel_left₀ _ n]

end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.ring_zero
end


/-! Local vanishing on each meridian detects a fixed class. Only
the relative cohomology detection theorem needs disjoint neighborhoods. -/
noncomputable section
set_option maxHeartbeats 250000
namespace JSP1045.Prym.Near
open Set Function Filter _root_.Topology Metric
open OAI.NumberTheory.Transcendence Betti
open scoped unitInterval

variable {X : Type} [TopologicalSpace X] {p : C(X,ℂ)} {N : Set X} {x : X}
    {L : LiftedLoop p}

def Meridian (x : X) (L : LiftedLoop p) : Prop :=
  ∃ W ∈ 𝓝 x, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ g : ε ∈ Ico 0 L.r,
    ∀ U ⊆ W, ∀ c : H p (ε^2:ℝ), loopValue (L.nearby g) c = 0 →
    pullH ℚ (subMap (subVal U) (mapsTo_preimage _ (fiber p (ε^2:ℝ)))) 1 c = 0

theorem meridian_of_coordinates {Y : Type} [TopologicalSpace Y] (f : C(X,Y))
    (t : ℂ × ℂ → Y) (u : X → ℂ × ℂ)
    (back : ∀ᶠ w in 𝓝 x, ContinuousAt u w ∧ t (u w) = f w ∧ (u w).1 * (u w).2 = p w)
    (z : u x = 0)
    (eq : ∀ (b : Ico 0 L.r) (i : I),
      f (L.f (b,i)) = t (Neck.mid b.val (2 * Real.pi * (i:ℝ))))
    (fi : ∀ y, Injective (fun w : fiber p y => f w.val))
    (a : ∃ R > 0, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∃ m : C(annular ε R,fiber p (ε^2:ℝ)), ∀ z, f (m z).val = t (curvePt ε z.val)) :
    Meridian x L := by
  obtain ⟨R,r,ok⟩ := a
  have ct : ContinuousAt u x := back.self_of_nhds.1
  have h : ∀ᶠ w in 𝓝 x, u w ∈ ball 0 R :=
    ct.tendsto (by rw [z];exact ball_mem_nhds _ r)
  refine ⟨_,back.and h,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds r),ok]
    with ε he er hm
  obtain ⟨m,hm⟩ := hm
  intro g U sub c hc
  have killed : pullH ℚ m 1 c = 0 := by
    refine ring_zero (radial he er) m (L.nearby g) c (fun i => fi _ ?_) hc
    change f (m _).val = f (L.f (⟨ε,g⟩,i))
    rw [hm,eq,ring_mid]
    let θ := 2 * Real.pi * (i:ℝ)
    exact congrArg t (annular_mem he er (Neck.mid ε θ)
      (mem_ball_zero_iff.mpr (by rw [Neck.mid_norm,abs_of_pos he];exact er))
      (Neck.mid_time ε θ)).2
  let S := subVal U ⁻¹' fiber p (ε^2:ℝ)
  let j := subMap (subVal U) (mapsTo_preimage _ (fiber p (ε^2:ℝ)))
  have mem (w : S) : (u w.val.val).1 ∈ annular ε R ∧
      curvePt ε (u w.val.val).1 = u w.val.val := by
    obtain ⟨⟨_,_,clock⟩,hw⟩ := sub w.val.prop
    exact annular_mem he er _ hw (clock.trans ((show p w.val.val = ((ε^2:ℝ):ℂ)
      from w.prop).trans (Complex.ofReal_pow ..)))
  let v : C(S,annular ε R) :=
    ⟨fun w => ⟨_,(mem w).1⟩,Continuous.subtype_mk
      ((continuous_iff_continuousAt.mpr fun w : S =>
        ((sub w.val.prop).1.1.comp (x := w)
          (continuous_subtype_val.comp continuous_subtype_val).continuousAt)).fst) _⟩
  have hj : j = m.comp v := by
    refine ContinuousMap.ext fun w => fi _ ?_
    change f w.val.val = f (m (v w)).val
    rw [hm]
    exact ((sub w.val.prop).1.2.1).symm.trans (congrArg t (mem w).2.symm)
  change pullH ℚ j 1 c = 0
  rw [hj,pullH_comp_apply,killed,map_zero]

theorem Nodal.meridians [T2Space X] (h : Nodal p N) (l : N → LiftedLoop p)
    (hl : ∀ i : N, Meridian i.val (l i)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ c : H p (ε^2:ℝ),
      (∀ i (g : ε ∈ Ico 0 (l i).r), loopValue ((l i).nearby g) c = 0) →
      Track p (ε^2) c c := by
  have := h.finite.to_subtype
  choose W hw read using hl
  obtain ⟨V,v,dj⟩ := h.finite.t2_separation
  let U (i : N) := V i.val ∩ interior (W i)
  let j (i : N) := subVal (U i)
  have emb (i : N) : IsOpenEmbedding (j i) :=
    IsOpen.isOpenEmbedding_subtypeVal ((v i).2.inter isOpen_interior)
  have dis : Pairwise fun i k => Disjoint (range (j i)) (range (j k)) := by
    intro i k ne
    exact (dj i.prop k.prop (fun e => ne (Subtype.ext e))).mono
      (by rintro _ ⟨z,rfl⟩;exact z.prop.1) (by rintro _ ⟨z,rfl⟩;exact z.prop.1)
  obtain ⟨D,hd,test⟩ := detect_many (Z := fun i => U i) p h.proper j emb dis
    (fun x hx miss => h.move x hx fun m => miss ⟨x,m⟩
      ⟨⟨x,(v x).1,mem_interior_iff_mem_nhds.mpr (hw ⟨x,m⟩)⟩,rfl⟩)
  have ts : Tendsto (fun ε : ℝ => ε^2) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨((continuous_id.pow 2).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun x e => pow_pos (show 0 < x from e) 2⟩
  have step (i : N) : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ico 0 (l i).r := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (l i).pos)]
      with ε he le using ⟨le_of_lt he,le⟩
  filter_upwards [ts.eventually (small_spin hd),eventually_all.mpr step,eventually_all.mpr read]
    with ε he e re
  intro c hc
  refine track_const he.1 he.2 c (lift_of_zero _ c (test _ he.1 2 _ fun i => ?_))
  rw [boundary_pull,re i (e i) (U i) (fun _ h => interior_subset h.2) c (hc i _),map_zero]

end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.Nodal.meridians
end



/-! The same circle which is integrated on the moving axis is a
meridian of the proper test disk at the frozen end. -/
noncomputable section
set_option maxHeartbeats 270000
namespace JSP1045.Prym.WholeCover
open AlgebraicGeometry CategoryTheory Scheme Function Set Filter _root_.Topology Metric
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems Betti
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Near Near.Vary
open scoped unitInterval

variable {K J : Hall} {X : Scheme.{0}} {π : X ⟶ Sp K.A}
    {L : X.Line} {s h : X.Raw} {W : BranchSystem L s h π} {u : Pass J K}
    {C : FreeBase (hallChart J) W.ι} (F : WholeCover W u C)
    {b : (Sp (MvPolynomial C.ι J.E)).pt ℂ} {y : C.forget.An b} (a : SectionAt (W := W) y)
    {p : C(F.curve.X.pt ℂ,ℂ)} {q : ℂ × I → (Sp C.Y.A).pt ℂ}
    {d : C(F.curve.X.pt ℂ,F.curve.X.pt ℂ)}
    (origin : ∀ᶠ t in 𝓝 (0:ℂ), q (t,0) = (a.j t).val)
    (constant : ∀ i, q (0,i) = q (0,0)) (clock : ∀ z, p z = Near.time C (F.curve.π.pt z))
    {x : F.disk a} (T : BridgeChart p F.curve.π.pt q d (F.above a x))

include origin constant in
lemma frozen_ring :
    ∃ R > 0, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∃ m : C(annular ε R,fiber (F.proj a) (ε^2:ℝ)),
        ∀ z, F.above a (m z).val = T.lift 0 (curvePt ε z.val) := by
  obtain ⟨R,hr,ok⟩ := Metric.mem_nhds_iff.mp (T.box constant isOpen_univ (mem_univ _))
  have ht : Tendsto (fun ε : ℝ => ((ε^2:ℝ):ℂ)) (𝓝 0) (𝓝 0) :=
    (Complex.continuous_ofReal.comp (continuous_id.pow 2)).tendsto' _ _ (by simp)
  refine ⟨R,hr,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hr,mem_nhdsWithin_of_mem_nhds (ht.eventually origin)] with ε e ho
  let w (z : annular ε R) := curvePt ε z
  have cw : Continuous w := continuous_subtype_val.prodMk
    (continuous_const.div continuous_subtype_val (radial e.1 e.2).nonzero)
  let g (z : annular ε R) := T.lift 0 (w z)
  have eq (z) : F.curve.π.pt (g z) = (a.j (ε^2:ℝ)).val := by
    obtain ⟨wz,eval⟩ := curvePt_mem e.1 e.2 z
    exact (ok wz 0).2.2.1.trans (by rw [eval,← Complex.ofReal_pow];exact ho)
  have cg : Continuous g := continuous_iff_continuousAt.mpr fun z =>
    ((ok (curvePt_mem e.1 e.2 z).1 0).1.comp (x := z) (f := fun u => (w u,(0:I)))
      (cw.prodMk (continuous_const (y := (0:I)))).continuousAt)
  exact ⟨⟨fun z => F.axisFiber a _ ⟨g z,eq z⟩,
    (F.axisFiber a _).continuous.comp (cg.subtype_mk _)⟩,fun _ => rfl⟩

include origin constant clock in
theorem frozen_meridian (hx : F.proj a x = 0) {l : LiftedLoop (F.proj a)}
    (eq : ∀ b i, F.above a (l.f (b,i)) = T.lift 0 (Neck.mid b.val (2 * Real.pi * (i:ℝ)))) :
    Meridian x l := by
  let f := F.above a
  refine meridian_of_coordinates f (T.lift 0) (T.inv ∘ f) ?_ T.inv_center eq
    (fun t z w e => (F.axisFiber a t).symm.injective (Subtype.ext e))
    (F.frozen_ring a origin constant T)
  have cf := f.continuous.tendsto x
  have ct := (F.proj a).continuous.tendsto x
  rw [hx] at ct
  have i : Tendsto (T.inv ∘ f) (𝓝 x) (𝓝 0) := by
    rw [← T.inv_center]
    exact T.back.self_of_nhds.tendsto.comp cf
  filter_upwards [cf.eventually T.back,cf.eventually T.uniformRight,ct.eventually origin,
    ct.eventually a.right,i.eventually (T.box constant isOpen_univ (mem_univ _))]
    with w cw right old time box
  have e : p (f w) = F.proj a w := by
    rw [clock,F.above_eq]
    exact time
  have left := right 0 (by rw [e,old];exact F.above_eq a w)
  exact ⟨cw.comp f.continuous.continuousAt,left,
    (box 0).2.1.symm.trans ((congrArg p left).trans e)⟩

end JSP1045.Prym.WholeCover
#print axioms JSP1045.Prym.WholeCover.frozen_meridian
end



/-! Positive neck circles and doubled paths through the central components
jointly separate rational nearby cohomology in the negative eigenspace. -/
noncomputable section
set_option maxHeartbeats 370000
namespace JSP1045.Prym.Central
open AlgebraicGeometry CategoryTheory Function Set Filter _root_.Topology Matrix
open OAI.NumberTheory.Transcendence Betti Cell
open Near Near.Corners Near.Corners.Comparison
open scoped unitInterval
local notation "η" => algebraMap ℚ ℂ
variable {T : Scheme.{0}} {X : SFT T} {L : X.X.Line} {a : X.X.Raw}
    (D : DoubleCover L (a^2)) (ha : L.Reg a) (s : T.pt ℂ)

variable {M : Type} [TopologicalSpace M] [T2Space M] {p : C(M,ℂ)} {d : C(M,M)}
    {E N : Set M} {V : Set ℂ} {ε : ℝ} {C : Corners p d E N}
    (h : (total D ha).pt s ≃ₜ fiber p 0)
    (e : ∀ x, p (d x) = p x)
    (deck : ∀ z, h ((switch D ha).an s z) = onLevel (U := {(0:ℂ)}) d e (h z))
    {n : Type} [Fintype n] [DecidableEq n]


def Measured (C : Corners p d E N)
    (m : ∀ ε : ℝ, C.Comparison V (ε^2) →
      ((n → ℚ) ≃ₗ[ℚ] minusSpace d e (ε^2)) → Prop)
    (l : n → ℚ) (L : LiftedLoop p) :=
  ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ g : ε ∈ Ico 0 L.r, ∀ J φ, m ε J φ →
    ∀ w, l ⬝ᵥ w = loopValue (L.nearby g) (φ w).val

include deck in
theorem separating [PathConnectedSpace (X.pt s)] [Nonempty ((nodes (X := X) D ha).pt s)]
    (nod : Nodal p N) (sw : ∀ x ∈ N, SwapChart p d x)
    (two : TwoComponents p) (hv : V ∈ 𝓝 (0:ℂ)) (C : Corners p d E N)
    (m : ∀ ε : ℝ, C.Comparison V (ε^2) →
      ((n → ℚ) ≃ₗ[ℚ] minusSpace d e (ε^2)) → Prop)
    (avail : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ J φ, m ε J φ)
    (rows : Set (n → ℚ))
    (rings : ∀ i : N, ∃ (l : rows) (L : LiftedLoop p),
      Meridian i.val L ∧ Measured e C m l L)
    (cross : ∀ i : TestIndex D ha s, ∃ (l : rows) (L : LiftedLoop p),
      L.Represents h (across D ha s i.2.2) ∧ Measured e C m l L) :
    ∀ v w : n → ℚ, (∀ i : rows, i.val ⬝ᵥ v = i.val ⬝ᵥ w) → v = w := by
  have sq : Tendsto (fun x : ℝ => x^2) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from
      tendsto_id.mono_right nhdsWithin_le_nhds).pow 2,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact sq_pos_of_pos (show 0 < x from hx)
  have ex := sq.eventually (nod.range_eq_ker sw two hv)
  have fd : FiniteDimensional ℚ ((pair (glue D ha)).HB s ℚ 1) := by
    obtain ⟨ε,e₁,J,φ,_⟩ := (ex.and avail).exists
    have inj := (specialize_equiv D ha s h e deck J (e₁ J.S J.spec J.T J.tr)).1
    exact FiniteDimensional.of_injective
      (φ.symm.toLinearMap.comp (specializeMinus D ha s h e deck J)) (φ.symm.injective.comp inj)
  obtain ⟨tests,det⟩ := finite_tests (testForm D ha s) (detect D ha s)

  have := nod.finite.to_subtype
  choose r R localR readR using rings
  choose a A localA readA using cross
  unfold Measured at readR readA
  have hA (i : TestIndex D ha s) :
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ J φ, m ε J φ →
        ∀ z, (a i).val ⬝ᵥ φ.symm (specializeMinus D ha s h e deck J z) = testForm D ha s i z := by
    filter_upwards [test_lift D ha s h e deck hv C i (A i) (localA i),readA i] with ε b t
    obtain ⟨g,b⟩ := b
    intro J φ hm z
    rw [t g J φ hm,φ.apply_symm_apply,b]
  obtain ⟨ε,⟨⟨⟨ex₀,me⟩,re⟩,ac⟩,J,φ,hm⟩ :=
    ((((ex.and (nod.meridians R localR)).and
      (eventually_all.mpr readR)).and ((eventually_all_finite tests.finite_toSet).mpr
          (fun i _ => hA i))).and avail).exists
  intro v w he
  let u := φ (v - w)
  have z : Track p (ε^2) u.val u.val := me _ fun i g => by
    change loopValue ((R i).nearby g) (φ (v - w)).val = 0
    rw [← re i g J φ hm,dotProduct_sub,he (r i),sub_self]
  have mem : u ∈ (J.logMinus e).ker := LinearMap.mem_ker.mpr
    (Subtype.ext (sub_eq_zero.mpr ((J.tr _ _).mp z)))
  rw [← (specialize_equiv D ha s h e deck J (ex₀ J.S J.spec J.T J.tr)).2] at mem
  obtain ⟨t,ht⟩ := mem
  have te : t = 0 := by
    apply det
    intro i hi
    rw [← ac i hi J φ hm,ht,show u = φ (v - w) from rfl,φ.symm_apply_apply,
      dotProduct_sub,he (a i),sub_self,map_zero]
  rw [te,map_zero] at ht
  exact sub_eq_zero.mp (φ.injective (ht.symm.trans (map_zero φ).symm))

end JSP1045.Prym.Central
#print axioms JSP1045.Prym.Central.separating
end





/-! The row of a moving closed path, recorded on the new smooth
family and measured on any of the old positive-radius probes. -/
noncomputable section
set_option maxHeartbeats 380000
namespace JSP1045.Prym.AntiMarking
open AlgebraicGeometry CategoryTheory Function SFT Filter _root_.Topology Set Matrix
open OAI.NumberTheory.Transcendence Betti Cell PeriodBounds.MarkedSystems
open scoped unitInterval
local notation "𝓕" => 𝓝[>] (0:ℝ)
local notation "η" => algebraMap ℚ ℂ

variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n]
    {X : SchFT H.A} {j : X ⟶ X} {R : ArithmeticSystem 2 H n}
    (M : AntiMarking X j R)
    {S : Scheme.{0}} {Y : SFT S} {e : Sp H.A ⟶ S} (c : Cart e X Y)
    {p : C(Y.X.pt ℂ,ℂ)} {q : ℂ × I → S.pt ℂ}
    (L : Near.Vary.Loop p Y.π.pt q)
    (a : ℝ → H.Mark)

def OnEdge (l : n → ℚ) :=
  ∀ᶠ ε : ℝ in 𝓕, ∃ g : ε ∈ Ico 0 L.r,
    ∃ (x : X.pt (H.seat (H.loc (a ε)))) (γ : Path x x),
    (∀ i, c.hom.pt (γ i).val = L.f ((⟨ε,g⟩,1),i)) ∧ M.loopRow (s := a ε) γ = l

theorem OnEdge.period {l : n → ℚ} (h : M.OnEdge c L a l) :
    ∀ᶠ ε : ℝ in 𝓕, ∃ g : ε ∈ Ico 0 L.r,
      ∃ (x : X.pt (H.seat (H.loc (a ε)))) (γ : Path x x),
      (∀ i, c.hom.pt (γ i).val = L.f ((⟨ε,g⟩,1),i)) ∧
      ∀ v : n → ℂ, (η ∘ l) ⬝ᵥ v = loopValue γ
        (singleB _ ℂ 1 X (M.readC (a ε) v)) := by
  filter_upwards [h] with ε hw
  obtain ⟨g,x,γ,eq,rfl⟩ := hw
  exact ⟨g,x,γ,eq,M.loopRow_complex (s := a ε) γ⟩

end JSP1045.Prym.AntiMarking
end
