import JSP1045.MarkCell
import OAI.NumberTheory.Transcendence.Geo.Gauge.Restriction
import OAI.NumberTheory.Transcendence.Groups.Hodge.Encoding

/-! Specialize marked cells along arbitrary complex embeddings and read
the Hodge subquotient. The sections may coincide.

The finite coproduct base-change argument follows the construction of
marks in OAI.NumberTheory.Transcendence.IteratedPeriods.Kummer.Global.MarkedPairs.
-/
noncomputable section
namespace JSP1045.BettiFrame

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open Cell MumfordTate

section
open SFT
variable {S T : Scheme.{0}} (f : S ⟶ T) (ι : Type) [Finite ι]

private def markIso : markObj S ι ≅ (markObj T ι).baseChange f :=
  (Sigma.mapIso fun _ => (baseChangeBaseIso f).symm) ≪≫
    (PreservesCoproduct.iso (baseChangeFunctor f) fun _ : ι => base T).symm

private def baseMarks : Cart f (markObj S ι) (markObj T ι) :=
  ((Cart.ofIso (markIso f ι)).comp ((markObj T ι).cart f)).cast (Category.id_comp f)

variable {ι}

private theorem markIn_square (i : ι) :
    (Cart.base f).Comm (baseMarks f ι) (markIn S i) (markIn T i) := by
  have h : markIn S i ≫ (markIso f ι).hom =
      (baseChangeBaseIso f).inv ≫ (markIn T i).baseChange f := by
    erw [markIn, markIso, Iso.trans_hom, Sigma.ι_mapIso_hom_assoc]
    exact congrArg _ (ι_comp_sigmaComparison (baseChangeFunctor f) (fun _ => base T) i)
  change (markIn S i).hom ≫ (markIso f ι).hom.hom ≫ _ = _
  rw [← Category.assoc, ← comp_hom, h, comp_hom, Category.assoc,
    (comm_baseChange (markIn T i) f).eq, baseChangeBaseIso, Cart.iso_inv_assoc]

theorem markMap_square_cart {X : SFT S} {Y : SFT T} (a : Cart f X Y)
    {x : ι → (base S ⟶ X)} {y : ι → (base T ⟶ Y)}
    (h : ∀ i, (Cart.base f).Comm a (x i) (y i)) :
    ∃ b : Cart f (markObj S ι) (markObj T ι), b.Comm a (markMap x) (markMap y) := by
  refine ⟨baseMarks f ι, ?_⟩
  suffices markMap x = (baseMarks f ι).liftMap a (markMap y) from
    this.symm ▸ Cart.comm_liftMap ..
  refine mark_ext fun i => ?_
  rw [markIn_markMap, ← (markIn_square f i).liftMap_eq, Cart.liftMap_comp,
    markIn_markMap, (h i).liftMap_eq]

end

variable {k : Type} [Field k] {G : AGp (Sp ℂ)} {H : AGp (Sp k)}
    (d : G.SemiData) (D : H.SemiData) {s : k →+* ℂ}
    (a : AGp.Cart (Sp.map s) G H) (y : H.ratPt)

theorem asSection_cart :
    (SFT.Cart.base (Sp.map s)).Comm a.alg (G.asSection (a.liftRat y)) (H.asSection y) := by
  let e := SFT.Cart.base (Sp.map s)
  suffices G.asSection (a.liftRat y) = e.liftMap a.alg (H.asSection y) from
    this.symm ▸ SFT.Cart.comm_liftMap ..
  apply SFT.Hom.ext_pt
  intro R _ r p
  apply a.alg.pt_bijective.injective
  rw [(e.comm_liftMap a.alg (H.asSection y)).pt, AGp.asSection_pt, AGp.asSection_pt,
    ← a.pt_raw, a.pt_ratMap_liftRat]

theorem marked_cart :
    ∃ f : Along (marked d (a.liftRat y)).cell (marked D y).cell (Sp.map s), f.IsCart := by
  have t (i : Option (Fin 1)) : (SFT.Cart.base (Sp.map s)).Comm a.alg
      ((marked d (a.liftRat y)).markers i) ((marked D y).markers i) := by
    let m : ℤ := (marked D y).index i (0 : Fin 1)
    have h := asSection_cart a (m • y)
    rw [map_zsmul] at h
    cases i <;> exact h
  obtain ⟨b,h⟩ := markMap_square_cart (Sp.map s) a.alg t
  exact ⟨Along.pairCart _ _ _ _ h, Along.isCart_pairCart h⟩

local notation "σ" => RingHom.id ℂ

variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {u : LieG G} (hu : G.exp q u = a.liftRat y) (b : (marked D y).cell.BBasis s 1 n)

/-- The geometric system of the marked point over a subfield, in an arbitrary
Betti basis, specializes to the system in the explicit logarithmic frame. -/
theorem specialize :
    (cellSys d hu).Isomorphic
      ((((marked D y).cell.gsys s 1 b).dual).restrict ⊤ (Gauge.res s (RingHom.id_comp s))) := by
  obtain ⟨f,hf⟩ := marked_cart d D a y
  exact ((Gauge.res_gsys (RingHom.id_comp s) f 1 b (cellBasis d hu)).isomorphic
    ((LinearMap.bijective_toMatrixOver_mulVec ..).mpr (hf.bijective_pullB ..))).dual.symm

variable [Geo.Mixed] [Resolution] [Geo.Extraction] [ArchTheory]

theorem fromSubquotient {x : G.ratPt} {v : LieG G} (hv : G.exp q v = x)
    {Y : GSys σ m} {M : MHS m} (hY : Y.HasMHS (hodgeGauge σ) M)
    (sub : (cellSys d hv).Subquotient Y) :
    ((data d).homology.markedMHS v).Subquotient M := by
  obtain ⟨l, A, i, p, hi, hi', hp, hp'⟩ := sub
  obtain ⟨B,hB⟩ := hY.isMHS.of_mono hi hi'
  exact ⟨l, B, i, p, hi.toMHS hB hY, hi', hp.toMHS hB (cellSys_hodge d hv), hp'⟩

theorem specialize_subquotient {Y : GSys s m} {M : MHS m}
    (hY : (Y.restrict ⊤ (Gauge.res s (RingHom.id_comp s))).HasMHS (hodgeGauge σ) M)
    (sub : ((marked D y).cell.gsys s 1 b).dual.Subquotient Y)
    (hu : G.exp q u = a.liftRat y) :
    ((data d).homology.markedMHS u).Subquotient M :=
  fromSubquotient d hu hY ((specialize d D a y hu b).subquotient.trans
    (sub.restrict le_rfl _))

end JSP1045.BettiFrame

#print axioms JSP1045.BettiFrame.marked_cart
#print axioms JSP1045.BettiFrame.specialize
#print axioms JSP1045.BettiFrame.specialize_subquotient
