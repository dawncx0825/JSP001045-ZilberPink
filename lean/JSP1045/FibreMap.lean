import JSP1045.MovingSection

/-! Restrict a chart defined over the coefficient ring to its chosen
complex fibre and lift through the cartesian square of the group. -/
noncomputable section
namespace JSP1045.HallTile
open AlgebraicGeometry CategoryTheory Set
open OAI.NumberTheory.Transcendence
open PeriodBounds.MarkedSystems SFT
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
open BettiFrame.Family
variable {G : AGp (Sp ℂ)} (d : G.SemiData) {H J : Hall} {B : AGp (Sp H.A)}
  (f : Hom J H) (a : AGp.Cart (Sp.map H.a.toRingHom) G B)
  (i : Sp J.A ⟶ B.alg.X)

def Reads (j : J.Pt → Points d) : Prop :=
  ∀ s ∈ locus f, (j s).val.hom ≫ a.alg.hom = Sp.map s.toRingHom ≫ i

lemma chart_ext {x y : Points d} (h : a.alg.hom.pt x.val = a.alg.hom.pt y.val) : x = y := by
  apply AGp.pt.ext
  apply a.alg.pb.pt_ext h
  exact ((G.rawEquiv _ x).property).trans (G.rawEquiv _ y).property.symm

lemma choose_chart (o : i ≫ B.alg.π = Sp.map f.ψ) :
    ∃ j : J.Pt → Points d, Reads d f a i j := by
  have all (s : J.Pt) : ∃ x : Points d,
      s ∈ locus f → x.val.hom ≫ a.alg.hom = Sp.map s.toRingHom ≫ i := by
    by_cases h : s ∈ locus f
    · let p : B.alg.pt (Sp.pt H.a.toRingHom) := ⟨i.pt s.pt, by
        apply Scheme.pt.ext
        rw [Scheme.pt.hom_pt,Scheme.pt.hom_pt,Category.assoc,o]
        exact point_over f h⟩
      refine ⟨(G.rawEquiv _).symm (a.alg.ratEquiv.symm p), fun _ => ?_⟩
      have e := congrArg Subtype.val (a.alg.ratEquiv.apply_symm_apply p)
      have k := congrArg Scheme.pt.hom e
      unfold AGp.pt.val
      rw [Equiv.apply_symm_apply]
      exact k
    exact ⟨0,fun e => (h e).elim⟩
  choose j hj using all
  exact ⟨j,hj⟩

variable {d f a i} {j : J.Pt → Points d}

lemma Reads.at_pt (h : Reads d f a i j) {s : J.Pt} (hs : s ∈ locus f) :
    a.alg.hom.pt (j s).val = i.pt s.pt := Scheme.pt.ext (h s hs)

lemma Reads.tag (h : Reads d f a i j) {Y : Set (Points d)} {V : Set B.alg.X}
    (e : Y = (fun x : Points d => a.alg.hom (supp x)) ⁻¹' V)
    (σ : QGal) (fix : ∀ r, σ (H.a r) = H.a r) :
    ∃ t : Transport d d, t.e '' Y = Y ∧ ∀ s ∈ locus f, t.e (j s) = j (qconj σ s) := by
  obtain ⟨t,ht,stable⟩ := spread_transport d a σ fix
  refine ⟨t,stable Y V e,fun s hs => ?_⟩
  have hh : qconj σ s ∈ locus f := by
    change f.pt (qconj σ s) = H.a
    rw [← (qmorph_hall_hom f).qconj_apply,show f.pt s = H.a from hs]
    exact Sol.ext fun r => (qconj_hall ..).trans (fix r)
  apply chart_ext d a
  change a.alg.hom.pt (points (Points d) (t.e (j s))).val = _
  rw [ht,h.at_pt hh]
  change (a.alg.hom.pt (j s).val).map _ = _
  rw [h.at_pt hs]
  apply Scheme.pt.ext
  rw [Scheme.pt.hom_map,Scheme.pt.hom_pt,Scheme.pt.hom_pt]
  change Sp.map σ.toAlgHom.toRingHom ≫ Sp.map s.toRingHom ≫ i =
    Sp.map (qconj σ s).toRingHom ≫ i
  rw [← Category.assoc,← Sp.map_comp]
  exact congrArg (fun r => Sp.map r ≫ i) (RingHom.ext fun r => (qconj_hall J σ s r).symm)

end JSP1045.HallTile
