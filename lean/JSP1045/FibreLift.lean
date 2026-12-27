import JSP1045.FibreConstants

/-! Points of an irreducible locally closed set factor through the
same coefficient fibre of an immersion after matching one basepoint. -/
noncomputable section
namespace JSP1045.HallTile
open AlgebraicGeometry CategoryTheory Set
open OAI.NumberTheory.Transcendence
open PeriodBounds.MarkedSystems SFT
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
variable {G : AGp (Sp ℂ)} {d : G.SemiData} {H J : Hall} {B : AGp (Sp H.A)}
  {f : Hom J H} {a : AGp.Cart (Sp.map H.a.toRingHom) G B}
  {i : Sp J.A ⟶ B.alg.X} {j : J.Pt → Points d}

lemma Reads.over_pt (h : Reads d f a i j) (o : i ≫ B.alg.π = Sp.map f.ψ)
    {s : J.Pt} {x : Points d} (e : i.pt s.pt = a.alg.hom.pt (points (Points d) x).val) :
    s ∈ locus f ∧ j s = x := by
  have k := congrArg B.alg.π.pt e
  rw [← Scheme.pt.pt_comp,o,← Scheme.pt.pt_comp,a.alg.over,Scheme.pt.pt_comp G.alg.π] at k
  have z : G.alg.π.pt (points (Points d) x).val = Sp.pt (.id ℂ) := (points (Points d) x).prop
  rw [z] at k
  have l : s ∈ locus f := by
    have eq : Sp.pt (f.pt s).toRingHom = Sp.pt H.a.toRingHom := by
      apply Scheme.pt.ext
      have g := congrArg Scheme.pt.hom k
      rw [Scheme.pt.hom_pt,Scheme.pt.hom_pt] at g
      change Sp.map s.toRingHom ≫ Sp.map f.ψ = Sp.map (RingHom.id ℂ) ≫ Sp.map H.a.toRingHom at g
      rw [← Sp.map_comp,Sp.map_id,Category.id_comp] at g
      exact g
    have ce := congrArg Scheme.pt.toRingHom eq
    rw [Sp.toRingHom_pt,Sp.toRingHom_pt] at ce
    exact Sol.ext fun r => DFunLike.congr_fun ce r
  exact ⟨l,chart_ext d a ((h.at_pt l).trans e)⟩

set_option maxHeartbeats 600000 in
lemma Reads.covers (h : Reads d f a i j) [IsImmersion i]
    (o : i ≫ B.alg.π = Sp.map f.ψ)
    {S : Set (Points d)} [Fact (ZLC S)] (irr : ZI S)
    (p : (model S).X ⟶ Sp J.A)
    (hp : p ≫ i = (morph_val (s := S)).arrow.hom ≫ a.alg.hom)
    (x : S) (ex : i.pt J.a.pt = a.alg.hom.pt (points (Points d) x.val).val)
    (r : J.A) (nz : ∀ z : S, (p.pt (points S z).val).toRingHom r ≠ 0) :
    S ⊆ j '' (locus f ∩ {t | t r ≠ 0}) := by
  have eq (z : S) : i.pt (p.pt (points S z).val) =
      a.alg.hom.pt (points (Points d) z.val).val := by
    rw [← Scheme.pt.pt_comp,hp,Scheme.pt.pt_comp]
    exact congrArg a.alg.hom.pt (congrArg Subtype.val ((morph_val (s := S)).arrow_points z))
  have anch : p.pt (points S x).val = J.a.pt := i.pt_injective ((eq x).trans ex.symm)
  intro t ht
  let z : S := ⟨t,ht⟩
  obtain ⟨s,hs⟩ := constant_embedding p (zi_univ_subtype.mpr irr) x anch z
  obtain ⟨l,b⟩ := h.over_pt o ((congrArg i.pt hs).trans (eq z))
  have n := nz z
  rw [← hs,Sol.toRingHom_pt] at n
  exact ⟨s,⟨l,n⟩,b⟩

end JSP1045.HallTile
