import JSP1045.FibreMap

/-! Algebraicity and finite fibres for the chart on the coefficient locus. -/
noncomputable section
namespace JSP1045.HallTile
open AlgebraicGeometry CategoryTheory Set
open OAI.NumberTheory.Transcendence
open PeriodBounds.MarkedSystems SFT
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
open BettiFrame.Family
variable {G : AGp (Sp ℂ)} {d : G.SemiData} {H J : Hall} {B : AGp (Sp H.A)}
  {f : Hom J H} {a : AGp.Cart (Sp.map H.a.toRingHom) G B}
  {i : Sp J.A ⟶ B.alg.X} {j : J.Pt → Points d}

lemma base_ext {X : Type} [Var X] {R : Type} [CommRing R] {p q : (model X).X ⟶ Sp R}
    (h : ∀ x : X, p.pt (points X x).val = q.pt (points X x).val) : p = q := by
  apply Sp.adj.injective
  apply RingHom.ext
  intro r
  apply section_ext
  intro x
  rw [valΓ,Scheme.pt.evalΓ_adj,Scheme.pt.evalΓ_adj,h]

lemma Reads.injective (h : Reads d f a i j) [Mono i] : InjOn j (locus f) := by
  intro s hs t ht e
  have eq : s.pt = t.pt := i.pt_injective (by rw [← h.at_pt hs,← h.at_pt ht,e])
  have k := congrArg Scheme.pt.toRingHom eq
  rw [Sol.toRingHom_pt,Sol.toRingHom_pt] at k
  exact Sol.ext fun r => DFunLike.congr_fun k r

variable [Fact (ZLC (locus f))]

lemma hall_projection (f : Hom J H) [Fact (ZLC (locus f))] (s : locus f) :
    ((morph_val (s := locus f)).arrow.hom ≫ (hallCart J).hom).pt
       (points (locus f) s).val = s.val.pt := by
  rw [Scheme.pt.pt_comp]
  have e := congrArg Subtype.val ((morph_val (s := locus f)).arrow_points s)
  exact (congrArg (hallCart J).hom.pt e).trans (hall_points J s.val)

set_option maxHeartbeats 600000 in
theorem Reads.morph (h : Reads d f a i j) (o : i ≫ B.alg.π = Sp.map f.ψ) :
    Morph ((locus f).domRestrict j) := by
  let v := (morph_val (s := locus f)).arrow.hom ≫ (hallCart J).hom
  let u := v ≫ i
  let p := (model (locus f)).π
  have hov : u ≫ B.alg.π = p ≫ Sp.map H.a.toRingHom := by
    rw [show u = v ≫ i from rfl,Category.assoc,o]
    apply base_ext
    intro s
    rw [Scheme.pt.pt_comp v,Scheme.pt.pt_comp p,hall_projection f]
    have z : p.pt (points (locus f) s).val = Sp.pt (.id ℂ) := (points (locus f) s).property
    rw [z]
    apply Scheme.pt.ext
    rw [Scheme.pt.hom_pt,Scheme.pt.hom_pt]
    change _ = Sp.map (RingHom.id ℂ) ≫ Sp.map H.a.toRingHom
    rw [Sp.map_id,Category.id_comp]
    exact point_over f s.prop
  let r : model (locus f) ⟶ model (Points d) :=
    ⟨a.alg.pb.lift u p hov,a.alg.pb.lift_snd ..⟩
  have rv : r.hom ≫ a.alg.hom = u := a.alg.pb.lift_fst ..
  refine ⟨r,funext ?_⟩
  intro s
  symm
  apply chart_ext d a
  have eq := congrArg Subtype.val (pt_points r s)
  change a.alg.hom.pt (points (Points d) (onPts r s)).val = a.alg.hom.pt (j s.val).val
  rw [← eq,h.at_pt s.prop]
  change a.alg.hom.pt (r.hom.pt (points (locus f) s).val) = _
  rw [← Scheme.pt.pt_comp,rv,show u = v ≫ i from rfl,Scheme.pt.pt_comp v,hall_projection f]

theorem Reads.chart (h : Reads d f a i j) [Mono i] (o : i ≫ B.alg.π = Sp.map f.ψ) :
    FiniteChart (locus f) j := by
  refine ⟨h.morph o,fun x => Set.Subsingleton.finite ?_⟩
  exact fun _ h₁ _ h₂ => h.injective h₁.1 h₂.1
    ((show j _ = x from h₁.2).trans (show j _ = x from h₂.2).symm)

end JSP1045.HallTile
