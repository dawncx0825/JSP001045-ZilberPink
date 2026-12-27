import JSP1045.PrymFilPlan
import JSP1045.PrymFilAxisTests
import JSP1045.PrymFilIntegrate
import JSP1045.PrymFilPieces
import JSP1045.PrymFilSketch
import JSP1045.PrymGraphCountAt

/-! From the lifted periods on a calibrated axis to the graph and unit samples. -/
noncomputable section
set_option maxHeartbeats 1000000
namespace JSP1045.Prym.NodeOrbit
open AlgebraicGeometry CategoryTheory SFT Function Set Matrix
open OAI.NumberTheory.Transcendence Cell Betti PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent FlagGeneration.CurveDetection
open Central Near MarkedSmoothing HallTile Lattice.Chart
local notation "L₂" => ℚ_[2]
local notation "ρ" => algebraMap ℚ L₂

namespace Star
open Filter _root_.Topology Graph.Generic

def ColumnReduction [Current] [StiffGeometry] : Prop :=
  ∀ {K T V J : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} {F : Family (K := K) M}
    {M' : Moving (completed F.Z) (unmarked (completed F.Z)) N (Sp.pt F.a.J.a.toRingHom)}
    {G : Family (K := F.a.J) M'} {e : Pass V G.a.J} (A : Star G e) (he : e.Principal)
    (g : Pass T A.S) (u : Pass J F.a.J) (p : Pass T J)
    (dim : ∀ x, X.U.π.rdim x = 1)
    (pc : PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero))))

    {E : F.Split} {D : F.CompleteSplit}
    {P : WholeCover (A.smoothing he).W (A.smoothing he).u (A.smoothing he).C}
    {D' : (A.smoothing he).CompactSplit}
    {Y : P.Face (A.smoothing he).m.transverse.sr D' (A.narrow g).ψ}
    {j : Cart (Sp.map (u.comp p).ψ) Y.Z F.Z.bar}
    {o : Common j D F.m.transverse.sr Y.E ((A.smoothing he).m.transverse.sr.pull Y.b.hom)}
    (R : F.Landing D E (A.smoothing he) P (A.narrow g) (u.comp p) Y j o)
    (E₀ : (A.smoothing he).Split)
    (c : SFT.Cart (Sp.map A.C.star.loc.ψ) (A.smoothing he).cov.curve P.curve)
    (hc : c.Comm c (A.smoothing he).cov.flip P.flip)
    {m n l : Type} [Fintype m] [DecidableEq m] [Fintype l] [DecidableEq l]
    [Fintype n] [DecidableEq n] 
    {B : ArithmeticSystem 2 A.C.star.U.H m}
    (M₀ : AntiMarking (A.smoothing he).cov.curve (A.smoothing he).cov.flip B)
    {W : SNC J.A} {D₁ : SchFT J.A} {i : D₁ ⟶ W.U}
    {r : Cart (Sp.map u.ψ) W.U F.Z.U}
    {t : Cart (Sp.map u.ψ) D₁ (nodes (X := F.Z.U) E F.regular)}
    (ht : t.Comm r i (glue E F.regular))
    {Q : Panel 2 J l} {k : Marking J l (Cell.pair i) 1}

    {S : Hall} {α : Type} [Fintype α] {b : FreeBase (hallChart S) α}
    {R₁ : Coeff b.star.U.H n} {model : Model b.toCurveInduction R₁}
    {L : LogChange b R₁ model} {o' : Hom L.J b.Y.H} (focus : L.Focus o')
    [Fintype b.ι] {S₀ : Hall} (j₁ : Pass S₀ T) (w : Pass S S₀)
    {X' : SchFT b.star.U.A} {σ : X' ⟶ X'}
    (M₁ : AntiMarking X' σ R₁.toArithmeticSystem)
    (d : Hom b.Y.H A.C.Y.H) (v : Pass b.star.U.H A.C.star.U.H)
    (a : Cart (Sp.map v.ψ) X' (A.smoothing he).cov.curve)
    (time : d.ψ A.C.t = b.t) (comm : A.C.star.loc.comp v.toHom = d.comp b.star.loc)
    (base : d.comp o' = (A.narrow g).comp ((j₁.comp w).comp L.u).toHom)

    {d₀ : Type} [Fintype d₀]
    (vv : d₀ → n → Rx (b.star.loc.ψ.comp (b.x.ψ.comp w.ψ)))
    (vv₀ : n → Rx (b.star.loc.ψ.comp (b.x.ψ.comp w.ψ)))
    (ww : d₀ → l → FractionRing S₀.A) (tall : Set d₀)


    [Smooth X'.π] [IsProjective X'.π]
    (hk : a.Comm a σ (A.smoothing he).cov.flip)
    (init : Injective S₀.a.toRingHom) (pu : u.Pointed) (pw : w.Pointed)
    (nt : Nontrivial (D₁.pt (J.seat J.a)))
    (fixed : b.FixedCoords)
    (good : R₁.Good) (wt : R₁.w = 1) (grade : ∀ u, 0 ≤ R₁.grade u ∧ R₁.grade u ≤ 1)
    {raw D₀ : Matrix n d₀ L.J.A} {D₁' : Matrix l d₀ L.J.A} {w₀ : n → L.J.A}
    (one : Graph.ChosenColumn model _ o' vv₀ w₀)
    (chosen : ∀ k, Graph.ChosenColumn model _ o' (vv k) (raw.col k))
    (clear : ∀ (s : L.J.Mark) (φ : FractionRing S₀.A →+* ℂ),
      φ.comp (algebraMap S₀.A (FractionRing S₀.A)) = (L.J.eval s).comp (L.u.ψ.comp w.ψ) →
      ∃ q : ℂ, q ≠ 0 ∧ D₀.map (L.J.eval s) = q • raw.map (L.J.eval s) ∧
        D₁'.map (L.J.eval s) = q • Matrix.of (fun r a => φ (ww a r)))
    (data : A.AxisTests he g u p R E₀ c ht (k := k) (o' := o')
      j₁ w M₁ d v a vv vv₀ ww tall Q),
    A.ColumnTests he g u p R E₀ c M₀ ht (k := k)
      focus (j₁.comp w) M₁ d v a time comm base D₀ D₁' Q w₀

theorem column_tests [Current] [StiffGeometry] : ColumnReduction := by
  intro K T V J I X z N M F M' G e A he g u p dim pc E D P D' Y j o R E₀ c hc
    m n l fm dm fl dl fn dn B M₀ W D₁ i r t ht Q k S α fa b R₁ model L o' focus
    fb S₀ j₁ w X' σ M₁ d v a time comm base d₀ fd vv vv₀ ww tall sm proj hk init pu pw nt
    fixed good wt grade raw D₀ D₁' w₀ one chosen clear data
  intro s hs r' ax dest C P₀ bij co tr hi mt H
  letI := Fintype.ofFinite (A.smoothing he).C.ι
  let U := Classical.choice mt.2.2.2.1
  let s₀ := ((j₁.comp w).comp L.u).lift s
  let x := T.loc s₀
  let θ := openCoord u p E ht k s₀
  have nt' := F.nodes_at dim E u t pu nt ((u.comp p).pt x)
  have : Nontrivial ((nodes (X := F.Z.U) E F.regular).pt (F.targetMap (u.comp p) x)) := nt'
  have ne : Nonempty ((nodes (X := F.Z.U) E F.regular).pt
      (F.targetMap (u.comp p) x)) := inferInstance
  have nf := nodes_enlarge D F.m.transverse.sr F.Z.j E (j := R.j) R.co
    (F.targetMap (u.comp p) x)
  obtain ⟨cm,pcf,compact,cmu,pcu⟩ := F.lifting_fibers pc ((u.comp p).pt x)
  have : PathConnectedSpace (F.Z.bar.pt (F.targetMap (u.comp p) x)) := pcf
  have dd := face_dim (F := G) (compact_dim F.Z (face_dim (F := F) dim))
  have pcs := A.face_conn (F.completed_conn pc)
  have card := R.node_count_le c hc M₀ U θ C bij dim dd pcs dest pc P₀ hi
  have path := OpenFace.Probe.axial_paths (Z := A.smoothing he) (c := b.toCurveInduction)
    (A.narrow_zero he g) focus.2.1 ((j₁.comp w).comp L.u) d v time comm base r' U B ax
  obtain ⟨q,i',mot,origin,proj,hj,log,ca,paths⟩ := path
  let y₁ := fun ε => r'.lift (i' ε)
  have inj := FreeBase.marked_injective w L.pt pw o' focus.1 init hs
  have hx : o'.pt (L.J.loc s) b.t = 0 := by
    change (L.J.loc s) (o'.ψ b.t) = 0
    rw [focus.2.1,map_zero]
  have wet : ∀ᶠ ε : ℝ in 𝓝[>] 0, b.star.loc.pt (b.star.U.H.loc (y₁ ε)) =
      Disk.axis b.toCurveInduction (o'.pt (L.J.loc s)) ((ε:ℂ)^2) := by
    filter_upwards [hj.eventually ax.1,log,self_mem_nhdsWithin] with ε ew el pos
    exact ew.trans (by rw [el,Bank.radial_eq (pow_pos (show 0 < ε from pos) _),Complex.ofReal_pow])
  obtain ⟨φ,β,cal⟩ := FreeBase.FixedCoords.axial (C := b)
    w d.ψ q y₁ fixed hx inj proj wet
  have read := data s hs U card q mot origin y₁ φ β cal
  have rows := R.integrate (V := R₁) c hc M₀ U θ C bij dim dd pcs dest pc P₀ hi
    M₁ v a co hk y₁ ca paths origin mot mt.1 read
  obtain ⟨z,nz,d_eq,e_eq⟩ := clear s φ (cal.marked focus.1)
  have out := Graph.of_rows (M := Q.pull ((p.comp (j₁.comp w)).comp L.u))
    focus r' good wt grade P₀ mt.1 tr ax chosen one hj log
    (fun ε => (β ((ε:ℂ)^2)).toRingHom) cal.restrict
    (Matrix.of (fun r a => φ (ww a r))) nz d_eq e_eq read.onto tall read.flags read.upper rows
  exact ⟨out.1,fun _ I J => out.2 I J⟩

end Star
end JSP1045.Prym.NodeOrbit
#print axioms JSP1045.Prym.NodeOrbit.Star.column_tests


end

/-! Choose a common open by clearing all the denominators at once.
The graph equations and the weight-zero vector descend together. -/
noncomputable section
set_option maxHeartbeats 1000000
namespace JSP1045.Prym.NodeOrbit
open AlgebraicGeometry CategoryTheory SFT Function Set Matrix
open OAI.NumberTheory.Transcendence Cell Betti PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Jacobi Coefficients Tangent FlagGeneration.CurveDetection
open Central Near MarkedSmoothing HallTile Lattice.Chart
local notation "L₂" => ℚ_[2]
local notation "ρ" => algebraMap ℚ L₂

namespace Star
open Filter _root_.Topology Graph.Generic

def ColumnChoice [Current] [StiffGeometry] : Prop :=
  ∀ {K T V J : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} {F : Family (K := K) M}
    {M' : Moving (completed F.Z) (unmarked (completed F.Z)) N (Sp.pt F.a.J.a.toRingHom)}
    {G : Family (K := F.a.J) M'} {e : Pass V G.a.J} (A : Star G e) (he : e.Principal)
    (g : Pass T A.S) (u : Pass J F.a.J) (p : Pass T J)
    (dim : ∀ x, X.U.π.rdim x = 1)
    (pc : PathConnectedSpace (X.U.pt (K.seat (K.loc K.zero))))

    {E : F.Split} {D : F.CompleteSplit}
    {P : WholeCover (A.smoothing he).W (A.smoothing he).u (A.smoothing he).C}
    {D' : (A.smoothing he).CompactSplit}
    {Y : P.Face (A.smoothing he).m.transverse.sr D' (A.narrow g).ψ}
    {j : Cart (Sp.map (u.comp p).ψ) Y.Z F.Z.bar}
    {o : Common j D F.m.transverse.sr Y.E ((A.smoothing he).m.transverse.sr.pull Y.b.hom)}
    (R : F.Landing D E (A.smoothing he) P (A.narrow g) (u.comp p) Y j o)
    (E₀ : (A.smoothing he).Split)
    (c : SFT.Cart (Sp.map A.C.star.loc.ψ) (A.smoothing he).cov.curve P.curve)
    (hc : c.Comm c (A.smoothing he).cov.flip P.flip)
    {m n l : Type} [Fintype m] [DecidableEq m] [Fintype l] [DecidableEq l]
    [Fintype n] [DecidableEq n] 
    {B : ArithmeticSystem 2 A.C.star.U.H m}
    (M₀ : AntiMarking (A.smoothing he).cov.curve (A.smoothing he).cov.flip B)
    {W : SNC J.A} {D₁ : SchFT J.A} {i : D₁ ⟶ W.U}
    {r : Cart (Sp.map u.ψ) W.U F.Z.U}
    {t : Cart (Sp.map u.ψ) D₁ (nodes (X := F.Z.U) E F.regular)}
    (ht : t.Comm r i (glue E F.regular))
    {Q : Panel 2 J l} {k : Marking J l (Cell.pair i) 1}

    {dQ : Module.Basis l J.A ((Cell.pair i).HN 1)}
    (fr : k.DefinesPeriodFrame dQ Q)
    {S : Hall} {α : Type} [Fintype α] {b : FreeBase (hallChart S) α}
    {R₁ : Coeff b.star.U.H n} (model : Model b.toCurveInduction R₁)
    
    [Fintype b.ι] {S₀ : Hall} (j₁ : Pass S₀ T) (w : Pass S S₀)
    {X' : SchFT b.star.U.A} {σ : X' ⟶ X'}
    (M₁ : AntiMarking X' σ R₁.toArithmeticSystem)
    (d : Hom b.Y.H A.C.Y.H) (v : Pass b.star.U.H A.C.star.U.H)
    (a : Cart (Sp.map v.ψ) X' (A.smoothing he).cov.curve)
    (time : d.ψ A.C.t = b.t) (comm : A.C.star.loc.comp v.toHom = d.comp b.star.loc)


    {d₀ : Type} [Fintype d₀]
    (vv : d₀ → n → Rx (b.star.loc.ψ.comp (b.x.ψ.comp w.ψ)))
    (vv₀ : n → Rx (b.star.loc.ψ.comp (b.x.ψ.comp w.ψ)))
    (ww : d₀ → l → FractionRing S₀.A) (tall : Set d₀)


    [Smooth X'.π] [IsProjective X'.π]
    (hk : a.Comm a σ (A.smoothing he).cov.flip)
    (init : Injective S₀.a.toRingHom) (pu : u.Pointed) (pw : w.Pointed)
    (nt : Nontrivial (D₁.pt (J.seat J.a)))
    (fixed : b.FixedCoords)
    (good : R₁.Good) (wt : R₁.w = 1) (grade : ∀ u, 0 ≤ R₁.grade u ∧ R₁.grade u ≤ 1)

    (center : b.Centered)
    (close : ∀ {J' : Hall} (o : Hom J' b.Y.H), o.ψ b.t = 0 →
      d.comp o = (((A.narrow g).comp j₁.toHom).comp w.toHom).comp (b.x.comp o))
    (anchors : ∀ {U : Hall} (f : Pass U T) y, A.returned he g p f Q.toArithmeticSystem B y
       (A.open_observation he g u p R E₀ c M₀ ht (k := k) _ y))
    (outer : ∀ {U : Hall} (f : Pass U T) (y : A.sourceRay he g (f.lift U.zero)),
      ∀ᶠ q in 𝓝 (1 : U.Anchor), ∃ t : ℚ_[2],
        (B.tr _ _ (y.up y (f.sendLift U.zero U.zero q))).val *
          ((B.tr _ _ y.inertia)⁻¹.val - 1) =
          t • ((B.tr _ _ y.inertia)⁻¹.val - 1))
    (family : ∀ (L : LogChange b R₁ model) (o' : Hom L.J b.Y.H), L.Focus o' →
      A.AxisTests he g u p R E₀ c ht (k := k) (o' := o') j₁ w M₁ d v a vv vv₀ ww tall Q),
    ∃ (L : LogChange b R₁ model) (o' : Hom L.J b.Y.H)
      (focus : L.Focus o')
      (base : d.comp o' = (A.narrow g).comp ((j₁.comp w).comp L.u).toHom)
      (D₀ : Matrix n d₀ L.J.A) (D₁' : Matrix l d₀ L.J.A),
      A.AnalyticTests he g u p R E₀ c M₀ ht (k := k) focus (j₁.comp w)
        M₁ d v a time comm base D₀ D₁' Q

theorem choose_columns [Current] [StiffGeometry] : ColumnChoice := by
  intro K T V J I X z N M F M' G e A he g u p dim pc E D P D' Y j o R E₀ c hc
    m n l fm dm fl dl fn dn B M₀ W D₁ i r t ht Q k dQ fr S α fa b R₁ model
    fb S₀ j₁ w X' σ M₁ d v a time comm d₀ fd vv vv₀ ww tall sm proj hk init pu pw nt
    fixed good wt grade center close anchors outer family
  obtain ⟨L,o',raw,D₀,D₁',w₀,focus,one,chosen,clear⟩ :=
    Graph.clear_all model _ center (b.coefficient_injective w pw init) vv vv₀ ww w.ψ
  have base : d.comp o' = (A.narrow g).comp ((j₁.comp w).comp L.u).toHom := by
    rw [close o' focus.2.1,focus.1]
    rfl
  refine ⟨L,o',focus,base,D₀,D₁',?_⟩
  have tests := Star.column_tests (F := F) (G := G) A he g u p dim pc R E₀ c hc M₀ ht
    (k := k) focus j₁ w M₁ d v a time comm base vv vv₀ ww tall hk init pu pw nt fixed
    good wt grade one chosen clear (family L o' focus)
  exact Star.analytic_tests_of_columns (F := F) (G := G) A he g u p dim pc R E₀ c hc M₀ ht fr
    focus (j₁.comp w) M₁ d v a time comm base D₀ D₁' hk
    (fun s r' => Star.at_every_mark (b := b.toCurveInduction)
      L.u A he g p (j₁.comp w) Q.toArithmeticSystem M₀ M₁
      d v a hk time comm base focus.1
      (A.open_observation he g u p R E₀ c M₀ ht (k := k)) (anchors _) s r')
    (outer ((j₁.comp w).comp L.u)) w₀ tests

end Star
end JSP1045.Prym.NodeOrbit
#print axioms JSP1045.Prym.NodeOrbit.Star.choose_columns


end

/-! Assembly at the same marking, for the same compact and punctured families. -/
noncomputable section
set_option maxHeartbeats 950000
namespace JSP1045.Prym.NodeOrbit
open AlgebraicGeometry CategoryTheory Function Module SFT
open OAI.NumberTheory.Transcendence Groups Cell PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Coefficients Jacobi Tangent FlagGeneration.CurveDetection
open OAI.NumberTheory.Transcendence Betti
open Filter _root_.Topology
open HallTile BettiFrame BettiFrame.Family Central


theorem ScalarPlan.analysis [Current] [StiffGeometry] {N : ℕ} (test : ScalarPlan N) :
    AnalysisPlan N := by
  intro H K J T S V I fi ni X z M F M' G e A he g u p j₀ a d W E Y D i r t ht l Q k b π
    D₀ P D₂ Y₀ j o R E₀ c hc root projection aligned line sectionEq m B M₀ I₁ X₁ z₁ Z₁ Y₁ k₁ V₁ sound integral
    bet gr aff dim pc hm hl heq pu pt hp pj zero inj iz da pa is' epi nt la frame so it be
    hd hpc trace center fixed good wt minus src good' wt' anchors outer

  intro w d₁ v cr op ptw act time comm x close
  let := inputMixed
  let := inputLog
  have : Smooth Y₁.cov.curve.π := Y₁.cov.smooth
  have := Y₁.cov.proj_curve
  have := IsRegularRing.of_smooth Y₁.C.star.U.H.E Y₁.C.star.U.H.A
  letI := Fintype.ofFinite Y₁.C.ι
  let model := Classical.choice (MarkedSmoothing.log_model (Y := Y₁) hd center good minus)
  have dat := @test H K J T S V I fi ni X z M F M' G e A he g u p j₀ a d W E Y D i r t ht l Q k b π
    D₀ P D₂ Y₀ j o R E₀ c hc root projection aligned line sectionEq m B M₀ I₁ X₁ z₁ Z₁ Y₁ k₁ V₁ sound integral
    bet gr aff dim pc hm hl heq pu pt hp pj zero inj iz da pa is' epi nt la frame so it be
    hd hpc trace center fixed good wt minus src good' wt' anchors outer
    w d₁ v cr op ptw act time comm x close
    (Y₁.C.coefficient_injective w ptw is') (fun b' => src.measures b') model
  obtain ⟨M₁,idx,fin,vv,vv₀,ww,tall,rows⟩ := dat
  have res := Star.choose_columns (F := F) (G := G) A he g u p dim pc R E₀ c hc M₀ ht frame
    model j₀ w M₁ d₁ v cr time comm vv vv₀ ww tall act is' pu ptw nt fixed good wt
    src.grade_bounds center close anchors outer rows
  exact ⟨M₁,model,res.choose,res.choose_spec.choose,res.choose_spec.choose_spec.choose,
    res.choose_spec.choose_spec.choose_spec.choose,idx,fin,
    res.choose_spec.choose_spec.choose_spec.choose_spec⟩

end JSP1045.Prym.NodeOrbit
#print axioms JSP1045.Prym.NodeOrbit.ScalarPlan.analysis
