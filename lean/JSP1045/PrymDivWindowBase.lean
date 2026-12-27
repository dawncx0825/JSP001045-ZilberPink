import JSP1045.PrymDivWindowCycle
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 100000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open OAI.NumberTheory.Transcendence Geo Cx Cell
attribute [local irreducible] CxSh.god CxSh.sectionCx Cx.H Cx.Hom.H
  CxSh.Arrow.onSection CxSh.Arrow.rg CxSh.intoRsections
variable {R K : Type} [CommRing R] [CommRing K]
    {Y : SchFT R} {X D : SchFT K} (σ : R →+* K)
    {U V : Opens Y.X} {u v : (omega Y).Raw} {g : Y.X.Raw}
    (a : Patched (od Y) U V u v g)


variable (j : X ⟶ Y.baseChange (Sp.map σ))
    (k : Sh.Piece (chartArrow σ j).base (part U) (Sh.const (TopSite X.X) Unit))


private lemma local_route {A B C D : Cx} (f : A.Hom B) (i : B.Hom D)
    (j : A.Hom C) (g : C.Hom D) {x : B.E 0} {u : A.E 1} {y : B.E 1} {z : D.E 1}
    (h : B.d (show (0:ℤ)+1=1 from rfl) x = f.f 1 u - y)
    (sq : i.comp f = g.comp j) (e : i.f 1 y = z) :
    D.d (show (0:ℤ)+1=1 from rfl) (i.f 0 x) = g.f 1 (j.f 1 u) - z := by
  rw [Cx.Hom.comm,h,map_sub,e]
  exact congrArg (· - z) (congrArg (fun q => Cx.Hom.f q 1 u) sq)

theorem along_chart {S T : Site} {A : CxSh S} {B : CxSh T} {U : Sh S}
    {L M : Cx}
    (r : A.Arrow B) (k : Sh.Piece r.base U (Sh.const T Unit))
    (z : A.Rsections.E 1) (p : (A.cochains U).E 0) (v : (A.sectionCx U).E 1)
    (h : (A.cochains U).d rfl p = (A.intoCochains U).f 1 v - (A.god.globalRes U).f 1 z)
    (i : B.Rsections.Hom M) (j : B.globalCx.Hom L) (g : L.Hom M)
    (sq : i.comp B.intoRsections = g.comp j)
    {y : M.E 1} (hy : i.f 1 (r.rg.f 1 z) = y) :
    ∃ p' : M.E 0, M.d (show (0:ℤ)+1=1 from rfl) p' =
      g.f 1 (j.f 1 ((r.onSection k).f 1 v)) - y :=
  ⟨_,local_route B.intoRsections i j g (pull_local r k z p v h) sq hy⟩

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.along_chart
end

/-! The primitive on an algebraic window determines a representative
of the global Betti class whose restriction realizes the prescribed
integrals. No smoothness assumption on the test paths is needed. -/
noncomputable section
set_option maxHeartbeats 190000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite Function
open OAI.NumberTheory.Transcendence Geo Cx Cell Betti Analytic

theorem fit_window {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    (f : C(X,Z)) (inj : Injective f) (v : cohom ℂ Z 1)
    {c : (cochain ℂ X).E 1} (hc : (cochain ℂ X).Cycle c)
    (e : (cochain ℂ X).cl c = pullH ℂ f 1 v) :
    ∃ b, (cochain ℂ Z).Cycle b ∧ (cochain ℂ Z).cl b = v ∧ (Betti.pull ℂ f).f 1 b = c := by
  obtain ⟨b,hb,rfl⟩ := cl_surj v
  let g := Betti.pull ℂ f
  change _ = g.H 1 _ at e
  rw [Cx.Hom.H_cl _ hb] at e
  obtain ⟨a,ha⟩ := ((cl_eq_cl hc (hb.map g)).mp e).exists_d_eq (i := 0) rfl
  let w : (cochain ℂ Z).E 0 := evalZero.symm (Function.extend f (evalZero a) 0)
  have hw : g.f 0 w = a := by
    apply evalZero.injective
    funext x
    rw [show g = Betti.pull ℂ f from rfl,evalZero_pull]
    simp only [w,AddEquiv.apply_symm_apply,inj.extend_apply]
  refine ⟨(cochain ℂ Z).d (show (0:ℤ)+1=1 from rfl) w + b,(cycle_d ..).add hb,?_,?_⟩
  · rw [cl_add (cycle_d ..) hb,cl_d,zero_add]
  · change g.f 1 _ = _
    rw [map_add,← g.comm,hw,ha,sub_add_cancel]

attribute [local irreducible] CxSh.god CxSh.sectionCx Cx.H Cx.Hom.H
  CxSh.Arrow.onSection CxSh.Arrow.rg CxSh.intoRsections
  DiffSpace.derived DiffSpace.sections DiffSpace.into Geo.naive Geo.toForm
  LogFam.space LogFam.Map.space LogFam.spaceScalar dRforms

variable {K : Type} [Field K] {X Z : SchFT K}
    (j : X ⟶ Z) (z : ((N K).obj (op Z)).E 1)
    (hz : ((N K).obj (op Z)).Cycle z)
    {a : ((NΓ K).obj (op X)).E 1} (ha : ((NΓ K).obj (op X)).Cycle a)

private theorem local_coh {K : Type} [CommRing K]
    (P Q : (SchFT K)ᵒᵖ ⥤ Cx) (g : NatX P Q)
    {X Z : SchFT K} (j : X ⟶ Z)
    {a : (P.obj (op X)).E 1} (ha : (P.obj (op X)).Cycle a)
    {z : (Q.obj (op Z)).E 1} (hz : (Q.obj (op Z)).Cycle z)
    {p : (Q.obj (op X)).E 0}
    (hp : (Q.obj (op X)).d (show (0:ℤ)+1=1 from rfl) p =
      (g.app (op X)).f 1 a - (Q.map j.op).f 1 z) :
    (Cell.pull Q (singleMap j)).H 1 ((cohSingleIso Q Z).inv.H 1 ((Q.obj (op Z)).cl z)) =
      ((single X).cohNat g).H 1 ((cohSingleIso P X).inv.H 1 ((P.obj (op X)).cl a)) := by
  apply (iso_qiso (cohSingleIso Q X) 1).1
  rw [square_H_apply (cohSingleIso_naturality Q j),iso_inv_hom_H_apply,
    square_H_apply (cohSingleIso_nat P g X),iso_inv_hom_H_apply,
    Cx.Hom.H_cl _ hz,Cx.Hom.H_cl _ ha]
  exact ((cl_eq_cl (ha.map _) (hz.map _)).mpr
    ((bdry_iff (show (0:ℤ)+1=1 from rfl) _).mpr ⟨p,hp⟩)).symm

include hz ha in
theorem single_local {p : ((N K).obj (op X)).E 0}
    (hp : ((N K).obj (op X)).d rfl p =
      ((Ninto K).app (op X)).f 1 a - ((N K).map j.op).f 1 z) :
    pullD 1 (singleMap j) ((single Z).fromN 1 (singleN Z (((N K).obj (op Z)).cl z))) =
      X.formsD 1 (((NΓ K).obj (op X)).cl a) := by
  rw [pullD_fromN,SFT.formsD_eq,fromForms_eq]
  apply congrArg ((single X).fromN 1)
  exact local_coh (NΓ K) (N K) (Ninto K) j ha hz hp

include hz ha in
theorem local_period [Geo.Comparison] [Smooth X.π] (s : K →+* ℂ)
    {p : ((N K).obj (op X)).E 0}
    (hp : ((N K).obj (op X)).d rfl p =
      ((Ninto K).app (op X)).f 1 a - ((N K).map j.op).f 1 z) :
    (restrictSmooth ℂ _).H 1
      (pullH ℂ (j.an (Sp.pt s)) 1 (rawN Z s 1 (singleN Z (((N K).obj (op Z)).cl z)))) =
      Form.integralClass 1 (asForm s a) := by
  rw [rawN_field,← singleB_pullB,← period_pullD,single_local j z hz ha hp]
  exact restrictSmooth_period_formsD s ha

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.fit_window
#print axioms JSP1045.Prym.Graph.local_period
end

/-! Comparing endpoint corrections on an overlap. The whole smooth
fibre need not be connected. The open overlap is path connected
inside every component it meets. -/
noncomputable section
set_option maxHeartbeats 120000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Function Set Filter Topology TopologicalSpace
open OAI.NumberTheory.Transcendence Betti Analytic
variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] [Plots Z]
    [CManifold Z] {T : Scheme.{0}} {x y : X}

theorem connect_chart (j : C(X,Z)) (hj : IsOpenEmbedding j) (f : Z → T.pt ℂ)
    (hf : ∀ z, HolAt f z) {U : Set T} (op : IsOpen U)
    (e : Set.range j = {z | (f z).support ∈ U}) (p : Path (j x) (j y)) : Joined x y := by
  let V := connectedComponent (j x)
  have lc := CManifold.lpc Z
  have hv : IsOpen V := isOpen_connectedComponent
  haveI : CManifold V := cManifold_subtype hv
  haveI : ConnectedSpace V := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  haveI := CManifold.lpc V
  let g := fun z : V => f z.val
  have hg (z) : HolAt g z := (hf _).comp regAt_subtype_val
  let W := {z : V | (g z).support ∈ U}
  have ow : IsOpen W := op.preimage (Scheme.pt.continuous_support.comp
    (continuous_iff_continuousAt.mpr fun z => (hg z).continuousAt))
  have hw (z : X) : (f (j z)).support ∈ U := Set.ext_iff.mp e _ |>.mp ⟨z,rfl⟩
  have ne : W.Nonempty := ⟨⟨j x,mem_connectedComponent⟩,hw x⟩
  have hol : HolLarge W := HolLarge.scheme_preimage hg op
    (Scheme.pt.dense_hol_preimage hg op ne)
  have conn : IsPathConnected W := ow.isConnected_iff_isPathConnected.mp hol.connected
  have he : j '' (j ⁻¹' V) = (Subtype.val : V → Z) '' W := by
    rw [Set.image_preimage_eq_inter_range,e]
    ext z
    change z ∈ V ∧ (f z).support ∈ U ↔ _
    constructor
    · exact fun h => ⟨⟨z,h.1⟩,h.2,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.property,hz⟩
  have pc : IsPathConnected (j ⁻¹' V) := hj.isInducing.isPathConnected_iff.mpr
    (he.symm ▸ conn.image continuous_subtype_val)
  have hy : j y ∈ V := by
    unfold V
    rw [← pathComponent_eq_connectedComponent]
    exact ⟨p⟩
  exact (pc.joinedIn x mem_connectedComponent y hy).joined

theorem compare_increment {b c : (cochain ℂ Z).E 1}
    (hb : (cochain ℂ Z).Cycle b) (hc : (cochain ℂ Z).Cycle c)
    (eq : (cochain ℂ Z).cl b = (cochain ℂ Z).cl c)
    (j : C(X,Z)) (F : Z → ℂ) (h : ∀ {x y : X} (p : Path x y),
      pathEval (p.map j.continuous) b - pathEval (p.map j.continuous) c = F (j y) - F (j x))
    (q : Path (j x) (j y)) (conn : Joined x y) :
    pathEval q b - pathEval q c = F (j y) - F (j x) := by
  obtain ⟨p⟩ := conn
  obtain ⟨a,ha⟩ := ((Cx.cl_eq_cl hb hc).mp eq).exists_d_eq (i := 0) rfl
  rw [← h p,← map_sub,← map_sub,← ha,pathEval_d,pathEval_d]

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.connect_chart
#print axioms JSP1045.Prym.Graph.compare_increment
end




