import JSP1045.PrymDivComplexRead
import JSP1045.PrymDivColumnSelect
import JSP1045.PrymDivRayObserve
import JSP1045.PrymDivJointClear
import JSP1045.PrymDivSketch

/-! Measure classes on a generic smoothing in the selected Prym
frame. The same marking works for every column, including those
selected later by interpolation on a marked divisor. -/
noncomputable section
set_option maxHeartbeats 265000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Matrix Function Module SFT
open OAI.NumberTheory.Transcendence Cell PeriodBounds GeometricFamilies MarkedSystems Geo
open OAI.AlgebraicGeometry.ZilberPink Coefficients
local notation "η" => algebraMap ℚ ℂ

variable {H J : Hall} {k : ℕ}
    {X : SchFT H.A} {j : X ⟶ X} {Y : SchFT J.A} {l : Y ⟶ Y}
    {Q : Panel 2 H (Fin k)} {V : Coeff J (Fin k)}
    {A : Type} [CommRing A] {σ : J.A →+* A} {W : SchFT A}
    (b : Cart (Sp.map σ) W Y)

def MeasuresAnti (V : Coeff J (Fin k)) (N : AntiMarking Y l V.toArithmeticSystem) : Prop :=
  ∀ z : (single W).HN 1, ∃ u : Fin k → A, ∀ (s : J.Mark) (t : A →+* ℂ)
    (ht : t.comp σ = J.eval s) (δ : W ⟶ W), b.Comm b δ l →
    (Cell.Along.singleCart b).pullB ℂ 1 (hol_pt_comp ht)
        (N.readC s ((V.P s).val *ᵥ (t ∘ u))) =
      (single W).periodN t 1 z -
        pullB (Sp.pt t) ℂ 1 (singleMap δ) ((single W).periodN t 1 z)

lemma measure_vec {n : Type} [Fintype n] {s : J.Mark} {t : A →+* ℂ}
    (ht : t.comp σ = J.eval s) (D : Matrix (Fin k) n J.A) (v : n → A) :
    (t ∘ (D.map σ *ᵥ v)) = D.map (J.eval s) *ᵥ (t ∘ v) := by
  rw [← ht]
  exact funext (t.map_mulVec (D.map σ) v)

def FlagsAnti (V : Coeff J (Fin k)) (N : AntiMarking Y l V.toArithmeticSystem) : Prop :=
  ∀ {K : Type} [Field K] (t : K →+* ℂ) {Z : SchFT K} {φ : J.A →+* K}
    (g : Cell.Along (single Z) (single Y) (Sp.map φ)) (_ : g.IsCart) (s : J.Mark)
    (r : (Sp.map φ).pt (Sp.pt t) = J.seat (J.loc s)) (x : Fin k → ℂ),
    g.pullB ℂ 1 r (N.readC s x) ∈ (single Z).F t 1 1 →
      x ∈ V.flag s 1


set_option maxHeartbeats 280000 in
private theorem through_two [Mixed] [LogFam.EvalFacts] [IsRegularRing A]
    {Z : Cell (SchFT H.A)} {Y₁ : Cell (SchFT J.A)} {W₁ : Cell (SchFT A)}
    {f : H.A →+* J.A} {l : Cell.Along Y₁ Z (Sp.map f)}
    {r : Cell.Along W₁ Y₁ (Sp.map σ)} (a : l.IsCart) (c : r.IsCart)
    {n : ℕ} (d : Basis (Fin n) H.A (Z.HN 1)) (z : W₁.HN 1) (cp : Compatible Z) :
    ∃ v : Fin n → A, ∀ (s : (Sp H.A).pt ℂ) (p : (Sp J.A).pt ℂ) (t : A →+* ℂ)
      (w : (Sp.map σ).pt (Sp.pt t) = p) (h : (Sp.map f).pt p = s)
      (β : Basis (Fin n) ℚ (Z.HB s ℚ 1)) (P : GL (Fin n) ℂ),
      FitsPeriod _ β d P →
      r.pullB ℂ 1 w (l.pullB ℂ 1 h (betti β (P.val *ᵥ (t ∘ v)))) = W₁.periodN t 1 z := by
  have e := (Sp.map_comp σ f).symm
  obtain ⟨v,hv⟩ := measure_exists (c.comp' a _ e) cp d z
  refine ⟨v,fun s p t w h β P hP => ?_⟩
  obtain ⟨s,rfl⟩ : ∃ z, Sp.pt z = s := ⟨_,Sp.pt_toRingHom s⟩
  rw [← Cell.Along.pullB_comp' ℂ 1 w h _ e]
  exact hv s t (Cell.Along.pt_comp' w h e) β P hP


theorem full_cart_columns [Mixed] [LogFam.EvalFacts] [IsRegularRing A]
    {Z : Cell (SchFT H.A)} {Y₁ : Cell (SchFT J.A)} {W₁ : Cell (SchFT A)}
    (f : Pass J H)
    (l₁ : Cell.Along Y₁ Z (Sp.map f.ψ)) (l₂ : Cell.Along W₁ Y₁ (Sp.map σ))
    (ca : l₁.IsCart) (cb : l₂.IsCart) (cx : Compatible Z)
    {n : ℕ} (m : Marking H (Fin n) Z 1)
    (d : Basis (Fin n) H.A (Z.HN 1)) (R : Panel 2 H (Fin n))
    (fr : m.DefinesPeriodFrame d R) (z : W₁.HN 1) :
    ∃ v : Fin n → A, ∀ (s : J.Mark) (t : A →+* ℂ) (ht : t.comp σ = J.eval s),
    l₂.pullB ℂ 1 (hol_pt_comp ht)
      (l₁.pullB ℂ 1 (f.seatOfEq (f.loc_lift s).symm)
        (betti (m.b (f.lift s)) ((R.P (f.lift s)).val *ᵥ (t ∘ v)))) =
      W₁.periodN t 1 z := by
  obtain ⟨v,hv⟩ := through_two (H := H) (J := J) (A := A)
    (Z := Z) (Y₁ := Y₁) (W₁ := W₁) (σ := σ) (f := f.ψ)
    (l := l₁) (r := l₂) ca cb d z cx
  exact ⟨v, fun s t ht => hv (H.seat (H.loc (f.lift s))) (J.seat (J.loc s)) t
    (hol_pt_comp ht) (f.seatOfEq (f.loc_lift s).symm)
    (m.b (f.lift s)) (R.P (f.lift s)) (fr.period (f.lift s))⟩

theorem measure_anti [Mixed] [LogFam.EvalFacts] [IsRegularRing A]
    [Smooth X.π] [IsProjective X.π] [Smooth Y.π] [IsProjective Y.π]
    (f : Pass J H) (a : Cart (Sp.map f.ψ) Y X) (ha : a.Comm a l j)
    (sq : j ≫ j = 𝟙 X) (d : Displayed H X j Q) (e : Polar.Realizes (Q.pull f) V) :
    ∃ N : AntiMarking Y l V.toArithmeticSystem, FlagsAnti V N ∧ MeasuresAnti b V N := by
  obtain ⟨n,m,d,R,τ,p,lat,fr,_,_,_,_,_,_,tr,i,h,_⟩ := d
  let M := AntiMarking.fromFrame m τ p lat fr tr i h
  obtain ⟨N,hn⟩ := M.cart f a ha
  obtain ⟨D,hD⟩ := project_formula e sq τ p i h (m.b H.zero) (tr _)
  have pick : ∃ N' : AntiMarking Y l V.toArithmeticSystem, ∀ s x,
      N'.readC s x = (Cell.Along.singleCart a).pullB ℂ 1 (f.seatOfEq (f.loc_lift s).symm)
        (M.readC (f.lift s) x) := by
    rw [e.arithmetic]
    exact ⟨N,fun s => M.readC_of_cart N f a s (hn s)⟩
  obtain ⟨N',hr⟩ := pick
  have ca := Cell.Along.isCart_singleCart a
  refine ⟨N',?_,fun z => ?_⟩
  · intro K _ t Z φ g cg s r x hF
    let w : (Sp.map f.ψ).pt (J.seat (J.loc s)) = H.seat (H.loc (f.lift s)) := f.seatOfEq (f.loc_lift s).symm
    have cp := cg.comp' ca _ (Sp.map_comp φ f.ψ).symm
    have hR := (fr.mhs (f.lift s) t _ (Cell.Along.pt_comp' r w (Sp.map_comp φ f.ψ).symm) cp).2 1
    rw [hr,← Cell.Along.pullB_comp' ℂ 1 r w _ (Sp.map_comp φ f.ψ).symm] at hF
    have hy : p.β.map η *ᵥ x ∈ (R.fiber (f.lift s)).F 1 := by
      rw [hR]
      exact hF
    have mono : Function.Injective (p.β.map η).mulVecLin :=
      (p.β.injective_mulVec_map_iff _).mpr i
    rw [e.flag]
    change x ∈ (Q.fiber (f.lift s)).F 1
    rw [← (p.morph (f.lift s)).triple.strictF_inj (Q.fiber _).opposed (R.fiber _).opposed mono]
    exact hy
  have cp : Compatible (single X) := Compatible.single (SnPair.compact X)
  obtain ⟨v,hv⟩ := full_cart_columns (σ := σ) (Z := single X) (Y₁ := single Y)
    (W₁ := single W) f (Cell.Along.singleCart a) (Cell.Along.singleCart b)
    ca (Cell.Along.isCart_singleCart b) cp m d R fr z
  refine ⟨D.map σ *ᵥ v,fun s t ht δ hd => ?_⟩
  let r : (Sp.map f.ψ).pt (J.seat (J.loc s)) = H.seat (H.loc (f.lift s)) := f.seatOfEq (f.loc_lift s).symm
  let w : (Sp.map σ).pt (Sp.pt t) = J.seat (J.loc s) := hol_pt_comp ht
  let B := Cell.Along.singleCart b
  let A₁ := Cell.Along.singleCart a
  let x := (R.P (f.lift s)).val *ᵥ (t ∘ v)
  have val : B.pullB ℂ 1 w (A₁.pullB ℂ 1 r (betti (m.b (f.lift s)) x)) =
      (single W).periodN t 1 z := by
    exact hv s t ht
  have anti : M.readC (f.lift s) ((V.P s).val *ᵥ (t ∘ (D.map σ *ᵥ v))) =
      betti (m.b (f.lift s)) x -
      pullB (H.seat (H.loc (f.lift s))) ℂ 1 (singleMap j) (betti (m.b (f.lift s)) x) := by
    rw [measure_vec ht]
    change betti (m.b (f.lift s)) (p.β.map η *ᵥ (V.P s).val *ᵥ D.map (J.eval s) *ᵥ (t ∘ v)) = _
    rw [mulVec_mulVec,mulVec_mulVec,Matrix.mul_assoc,hD,← mulVec_mulVec]
    exact M.readC_deck _ _
  change B.pullB ℂ 1 w _ = _
  rw [hr,anti,map_sub]
  erw [map_sub,← (Cell.Along.comm_singleCart ha).pullB ℂ 1 r,
    ← (Cell.Along.comm_singleCart hd).pullB ℂ 1 w]
  exact congrArg₂ (· - ·) val (congrArg _ val)

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.full_cart_columns
#print axioms JSP1045.Prym.Graph.measure_anti
end

/-! Choose a single algebraic vector for each column before the axis
or the generic central point is specified. On any positive quadratic
axis the same vector is read by the logarithmic frame. -/
noncomputable section
set_option maxHeartbeats 205000
namespace JSP1045.Prym.Graph
open Matrix Function Filter _root_.Topology
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent Transport
open Lattice.Chart Disk Disk.Coordinates Generic
local notation "𝓕" => 𝓝[>] (0:ℝ)
variable {S T : Hall} {α n I : Type} [Fintype α] [Fintype n] [DecidableEq n]
    [Fintype I] {B : FreeBase (hallChart S) α}
    {V : Coeff B.star.U.H n} (R : Model B.toCurveInduction V)
    {A : Type} [CommRing A] [IsDomain A] (i : A →+* B.star.U.A)

def ChosenColumn [Fintype B.ι] (o : Hom T B.Y.H) (v : n → Rx i) (D : n → T.A) :=
  ∃ (u : n → B.Y.A) (d : B.Y.A), ∀ s : T.Mark,
    (∀ k c, Tendsto (fun w => axis B.toCurveInduction (o.pt (T.loc s)) w (u k) /
      axis B.toCurveInduction (o.pt (T.loc s)) w d) (𝓝[≠] 0) (𝓝 c) → T.eval s (D k) = c) ∧
    ∀ (p : ℝ → B.star.U.H.Mark) (t : ℝ → Rx i →+* ℂ),
      (∀ᶠ ε in 𝓕, wet B.toCurveInduction (p ε) =
        axis B.toCurveInduction (o.pt (T.loc s)) ((ε:ℂ)^2)) →
      (∀ᶠ ε in 𝓕, (t ε).comp (incl i) = B.star.U.H.eval (p ε)) →
      ∀ᶠ ε in 𝓕, R.period (p ε) *ᵥ
        ratios B.toCurveInduction (o.pt (T.loc s)) u d ((ε:ℂ)^2) =
          (V.P (p ε)).val *ᵥ (t ε ∘ v)

lemma coeff_injective {σ : B.star.U.A →+* ℂ} {t : Rx i →+* ℂ}
    (e : t.comp (incl i) = σ) : Injective (σ.comp i) := by
  subst σ
  apply (injective_iff_map_eq_zero _).mpr
  intro a h
  by_contra n
  have z := ((Generic.units i ⟨a,mem_nonZeroDivisors_iff_ne_zero.mpr n⟩).map t).ne_zero
  exact z h

lemma coeff_read {σ : B.star.U.A →+* ℂ} {t : Rx i →+* ℂ}
    (e : t.comp (incl i) = σ) (j : Injective (σ.comp i)) :
    evaluate i σ j = t := by
  apply IsLocalization.ringHom_ext (denom i)
  exact RingHom.ext fun x => (evaluate_incl i σ j x).trans (DFunLike.congr_fun e x).symm

theorem chosen_columns [Fintype B.ι] (c : B.Centered)
    (inj : Injective i) (v : I → n → Rx i) :
    ∃ (L : LogChange B V R) (j : Hom L.J B.Y.H)
      (M : Matrix n I L.J.A), L.Focus j ∧
      ∀ a : I, ChosenColumn R i j (v a) (M.col a) := by
  obtain ⟨L,j,M,u,d,fo,ev,lim⟩ := LogChange.select_columns R i
    (1 : Matrix n n B.star.U.A) v c inj
  refine ⟨L,j,M,fo,fun a => ⟨u a,d a,fun s => ?_⟩⟩
  obtain ⟨nz,pick⟩ := lim a (L.J.loc s)
  refine ⟨pick,?_⟩
  intro p t axispath value
  filter_upwards [axispath,value,squared_time.eventually nz] with ε ax he ne
  let σ := B.star.U.H.eval (p ε)
  let φ := σ.comp B.star.loc.ψ
  have eq (x : B.Y.A) :
      axis B.toCurveInduction (j.pt (L.J.loc s)) ((ε:ℂ)^2) x = φ x :=
    congrArg (fun z : B.Y.Pt => z x) ax.symm
  have n : φ (d a) ≠ 0 := by rw [← eq]; exact ne
  have j' := coeff_injective i he
  have k := ev a (p ε) j' n
  have r : ratios B.toCurveInduction (j.pt (L.J.loc s)) (u a) (d a) ((ε:ℂ)^2) =
      (φ (d a))⁻¹ • (φ ∘ u a) := by
    funext m
    rw [ratios,eq,eq,div_eq_mul_inv,mul_comm]
    rfl
  rw [r]
  refine k.trans ?_
  rw [coeff_read i he j',← RingHom.mapMatrix_apply,map_one,Matrix.mul_one]

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.chosen_columns
end

/-! Simultaneous choice of the raw regular columns, the column of a
single node and a common denominator for the target. The node column
is kept separate from both the span and the denominator. -/
noncomputable section
set_option maxHeartbeats 240000
namespace JSP1045.Prym.Graph
open Matrix Function Filter _root_.Topology
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent Transport
open Lattice.Chart Disk Disk.Coordinates Generic

variable {S : Hall} {α n I l : Type} [Fintype α] [Fintype n] [DecidableEq n]
    [Fintype I] [Fintype l] {B : FreeBase (hallChart S) α}
    {V : Coeff B.star.U.H n} (R : Model B.toCurveInduction V)
    {A : Type} [CommRing A] [IsDomain A] (i : A →+* B.star.U.A)

theorem clear_all [Fintype B.ι] (c : B.Centered)
    (inj : Injective i) (v : I → n → Rx i) (v₀ : n → Rx i)
    (u : I → l → FractionRing A) (k : A →+* S.A) :
    ∃ (L : LogChange B V R) (j : Hom L.J B.Y.H)
      (D₀ D : Matrix n I L.J.A) (E : Matrix l I L.J.A) (w : n → L.J.A),
      L.Focus j ∧ ChosenColumn R i j v₀ w ∧
      (∀ a, ChosenColumn R i j (v a) (D₀.col a)) ∧
      ∀ (s : L.J.Mark) (σ : FractionRing A →+* ℂ),
        σ.comp (algebraMap A (FractionRing A)) = (L.J.eval s).comp (L.u.ψ.comp k) →
        ∃ q : ℂ, q ≠ 0 ∧ D.map (L.J.eval s) = q • D₀.map (L.J.eval s) ∧
          E.map (L.J.eval s) = q • Matrix.of (fun r a => σ (u a r)) := by
  classical
  let h : Option I → n → Rx i := fun a => Option.elim a v₀ v
  obtain ⟨L,j,M,focus,p⟩ := chosen_columns R i c inj h
  obtain ⟨b,Y,_,hy⟩ := Generic.clear_target u
  let a := L.u.ψ.comp k
  let D₀ : Matrix n I L.J.A := Matrix.of (fun r t => M r (some t))
  refine ⟨L,j,D₀,a b • D₀,Y.map a,M.col none,focus,p none,fun t => p (some t),?_⟩
  intro s σ e
  obtain ⟨nz,t⟩ := hy σ e
  refine ⟨_,nz,?_,?_⟩
  · ext r l
    exact map_mul (L.J.eval s) (a b) (D₀ r l)
  ext r l
  exact congrFun (t l) r

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.clear_all
end

noncomputable section
set_option maxHeartbeats 320000
namespace JSP1045.Prym.Graph
open Matrix Function Filter _root_.Topology
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups IteratedPeriods MumfordTate.Spec
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent HodgeMetric
open Lattice.Chart FlagGeneration.CurveDetection Disk
local notation "η" => algebraMap ℚ ℂ

variable [Current] {n l k d : Type} [Fintype n] [DecidableEq n] [Fintype d]
    [Fintype l] [DecidableEq l] [Fintype k] [DecidableEq k]
    {S T : Hall} {b : CurveInduction S} {o : Hom T b.Y.H} {s : T.Mark}
    {z : o.ψ b.t = 0} {V : Coeff (H b) n} {R : Model b V}
    {a : Bank.Arc b o z (T.loc s)} {M : Panel 2 T l}
    {P : Matrix n n ℚ} {i : Matrix n k ℚ} {j : Matrix l k ℚ}


private lemma span_scaled {α δ : Type} {q : ℂ} (nq : q ≠ 0)
    {r t : α → δ → ℂ} (e : ∀ a, t a = q • r a) (I : Set α) :
    Submodule.span ℂ (t '' I) = Submodule.span ℂ (r '' I) := by
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨u,h,rfl⟩
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u,h,rfl⟩)
  rintro _ ⟨u,h,rfl⟩
  have m := Submodule.smul_mem (Submodule.span ℂ (t '' I)) q⁻¹
    (Submodule.subset_span (show t u ∈ t '' I from ⟨u,h,rfl⟩))
  rw [e,inv_smul_smul₀ nq] at m
  exact m

private lemma range_scaled {δ : Type} {q : ℂ} (nq : q ≠ 0)
    {r : d → δ → ℂ} {X : Matrix δ d ℂ} (e : ∀ u, X.col u = q • r u) :
    X.mulVecLin.range = Submodule.span ℂ (Set.range r) := by
  rw [Matrix.range_mulVecLin]
  simpa only [Set.image_univ] using span_scaled nq e Set.univ


theorem Certified.row_sketch {G : (n → ℚ) → (l → ℚ) → Prop}
    (g : Certified V a M P i j G) (good : V.Good)
    (wt : V.w = 1) (grade : ∀ u, 0 ≤ V.grade u ∧ V.grade u ≤ 1)
    (nz : o.pt (T.loc s) R.L.a ≠ 0)
    (D : Matrix n d T.A) (E : Matrix l d T.A) (I : Set d)
    (U : Matrix n d ℂ) (W : Matrix l d ℂ) (q : ℂ) (hq : q ≠ 0)
    (d_eq : D.map (T.eval s) = q • U) (e_eq : E.map (T.eval s) = q • W)
    (onto : Submodule.span ℂ (Set.range W.col) = ⊤)
    (flags : (M.fiber s).F 1 ≤ Submodule.span ℂ ((fun u => (M.P s).val *ᵥ W.col u) '' I))
    (measure : ∀ {N : Matrix n n ℂ} {C : GL n ℂ}, IsNilpotent N →
      ∀ lim : FaceLimit b (o.pt (T.loc s)) R.localCoeff.P N C,
        let x := fun u => (lim.marked a.approach).val *ᵥ U.col u
        (∀ u, (∃ t, i.map η *ᵥ t = x u ∧ j.map η *ᵥ t = (M.P s).val *ᵥ W.col u) ∧
          (u ∈ I → U.col u ∈ standardFiltration V.grade 1)) ∧
        ∀ t, j *ᵥ t = 0 → η ∘ (i *ᵥ t) ∈ Submodule.span ℂ (Set.range x)) :
    Sketch R a M D E i j := by
  have equ (u) : (D.map (T.eval s)).col u = q • U.col u := by rw [d_eq]; rfl
  have eqw (u) : (E.map (T.eval s)).col u = q • W.col u := by rw [e_eq]; rfl
  have mW (u) : ((M.P s).val * E.map (T.eval s)).col u = q • ((M.P s).val *ᵥ W.col u) := by
    rw [col_mul_eq_mulVec_col, eqw, mulVec_smul]
  refine g.point.sketch good wt grade nz g.zero g.one D E I ?_ ?_ ?_ ?_
  · exact LinearMap.range_eq_top.mp ((range_scaled hq eqw).trans onto)
  · rw [span_scaled hq mW]
    exact flags
  · obtain ⟨N,C,nil,lim,_⟩ := marked_flag R a good wt grade nz P
      g.point.square g.point.inertia i j g.point.mono _ g.point.lo g.point.hi g.zero g.one
    intro u hu
    rw [equ]
    exact Submodule.smul_mem _ q (((measure nil lim).1 u).2 hu)
  intro N C nil lim
  have mU (u) : ((lim.marked a.approach).val * D.map (T.eval s)).col u =
      q • ((lim.marked a.approach).val *ᵥ U.col u) := by
    rw [col_mul_eq_mulVec_col, equ, mulVec_smul]
  obtain ⟨inrange,ker⟩ := measure nil lim
  constructor
  · intro u
    obtain ⟨v,hv,hw⟩ := (inrange u).1
    exact ⟨q • v, by rw [mulVec_smul,hv,mU], by rw [mulVec_smul,hw,mW]⟩
  intro t ht
  rw [range_scaled hq mU]
  exact ker t ht

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.Certified.row_sketch
end

