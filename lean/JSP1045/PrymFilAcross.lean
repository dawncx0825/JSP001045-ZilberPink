import JSP1045.PrymNearInto
import JSP1045.PrymPathScalars

/-! Actual loop coordinates on the central nodal double cover.
The loop goes out along the right sheet and retraces its steps on
the left sheet. The normalization of the skew map contributes two. -/
noncomputable section
set_option maxHeartbeats 320000
namespace JSP1045.Prym.Central
open AlgebraicGeometry CategoryTheory Function Set
open OAI.NumberTheory.Transcendence Betti Cell
open scoped unitInterval

lemma crossed_path {D X Y : Type} [TopologicalSpace D] [TopologicalSpace X] [TopologicalSpace Y]
    (r : C(D,X)) (t l : C(X,Y)) (d : C(Y,Y)) (w : l.comp r = t.comp r)
    (td : d.comp t = l) (ld : d.comp l = t) {x y : D} (p : Path (r x) (r y))
    (q : Path (t (r x)) (t (r y))) (eq : ∀ i, l (p i) = q i)
    (a : relCohom ℚ t 1) :
    loopValue (q.trans (p.map t.continuous).symm)
      (Anti.antiMap (pull ℚ t) (pull ℚ d) 1 a) =
      2 * relValue r p (relPullH ℚ r t l r w 1 a) := by
  let u := p.map t.continuous
  let v := q.trans u.symm
  have e : loopValue (A := ℚ) (v.map d.continuous) = loopValue v.symm := by
    apply loopValue_congr
    intro i
    rw [show v = q.trans u.symm from rfl,Path.trans_symm,Path.symm_symm,
      Path.map_trans,Path.trans_apply,Path.trans_apply]
    split
    · change d (q _) = t (p _)
      rw [← eq]
      exact DFunLike.congr_fun ld _
    · change d (t (p _)) = q _
      rw [← eq]
      exact DFunLike.congr_fun td _
  let b := (Cx.fiber.π (pull ℚ t)).H 1 a
  have k : loopValue v b = relValue r p (relPullH ℚ r t l r w 1 a) := by
    change loopValue v ((Cx.fiber.π (pull ℚ t)).H 1 a) =
      relValue r p ((relPull ℚ r t l r w).H 1 a)
    rw [← relValue_loop t,relValue_pull r t l r w p q eq]
    unfold v u
    rw [relValue_trans,relValue_symm,relValue_map,neg_zero,add_zero]
  change loopValue v (b - (pull ℚ d).H 1 b) = _
  rw [map_sub,loopValue_pull,e,loopValue_symm,k,sub_neg_eq_add,two_mul]

variable {T : Scheme.{0}} {X : SFT T} {L : X.X.Line} {a : X.X.Raw}
    (D : DoubleCover L (a^2)) (ha : L.Reg a) (s : T.pt ℂ)
    {x y : (nodes (X := X) D ha).pt s}

def outPath (p : Path ((glue D ha).an s x) ((glue D ha).an s y)) :
    Path ((left D ha).an s ((glue D ha).an s x)) ((left D ha).an s ((glue D ha).an s y)) :=
  (p.map ((right D ha).an s).continuous).cast
    (DFunLike.congr_fun (SFT.an_comm s (aligned D ha)) x)
    (DFunLike.congr_fun (SFT.an_comm s (aligned D ha)) y)

def across (p : Path ((glue D ha).an s x) ((glue D ha).an s y)) :
    Path ((left D ha).an s ((glue D ha).an s x)) ((left D ha).an s ((glue D ha).an s x)) :=
  (outPath D ha s p).trans (p.map ((left D ha).an s).continuous).symm

theorem across_value (p : Path ((glue D ha).an s x) ((glue D ha).an s y))
    (v : (pair (glue D ha)).HB s ℚ 1) :
    loopValue (across D ha s p) (into D ha s v) =
      2 * relValue ((glue D ha).an s) p (pairB s ℚ 1 (glue D ha) v) := by
  have td : left D ha ≫ switch D ha = right D ha := by
    apply SFT.Hom.ext'
    change (top D ha ≫ D.universal.deck) ≫ D.universal.deck = top D ha
    rw [Category.assoc,D.universal.deck_sq,Category.comp_id]
  have ld : right D ha ≫ switch D ha = left D ha := by apply SFT.Hom.ext';rfl
  obtain ⟨u,rfl⟩ := (cross_bijective (aligned D ha) s (excised D ha s)).2 v
  rw [into,LinearMap.comp_apply,includePair_pull,LinearEquiv.coe_coe,skew_eq,cross,pairB_pullB]
  exact crossed_path _ _ _ _ _ ((SFT.comp_an _ _ s).symm.trans
    (congrArg (fun f => SFT.Hom.an f s) td)) ((SFT.comp_an _ _ s).symm.trans
    (congrArg (fun f => SFT.Hom.an f s) ld)) p (outPath D ha s p) (fun _ => rfl) _

end JSP1045.Prym.Central
#print axioms JSP1045.Prym.Central.across_value
