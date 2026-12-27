import JSP1045.NaiveForms
import JSP1045.UniformPeriods

/-! Relative path integrals on the fibers of a spread through
a cartesian presentation of the fiber. -/
noncomputable section
namespace JSP1045.PanelGrowth

open AlgebraicGeometry CategoryTheory Module Opposite
open OAI.NumberTheory.Transcendence Geo Cell Cx Betti

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into
  LogFam.space LogFam.Map.space LogFam.spaceScalar dRforms
attribute [local implicit_reducible] SFT.baseChangeFunctor

variable {R : Type} [CommRing R] {K : Type} [Field K] [Comparison]
    {X D : SchFT R} {Y E : SchFT K} {f : D ⟶ X} {g : E ⟶ Y}
    {σ : R →+* K} {ι : K →+* ℂ} {s : R →+* ℂ}
    (e : ι.comp σ = s)
    (c : SFT.Cart (Sp.map σ) E D) (d : SFT.Cart (Sp.map σ) Y X)
    (h : c.Comm d g f)

theorem cart_value {x y : E.pt (Sp.pt ι)}
    (p : Path (g.an (Sp.pt ι) x) (g.an (Sp.pt ι) y))
    (q : Path (f.an (Sp.pt s) (c.an (hol_pt_comp e) x))
        (f.an (Sp.pt s) (c.an (hol_pt_comp e) y)))
    (eq : ∀ t, d.an (hol_pt_comp e) (p t) = q t) (v : (Cell.pair f).HN 1) :
    pathTest g ι p ((Cell.pair g).period ι 1
      ((Cell.pair g).fromN 1 ((Along.pairCart g f c d h).pullN 1 v))) =
      relValue (f.an (Sp.pt s)) q
        (pairB (Sp.pt s) ℂ 1 f ((Cell.pair f).periodN s 1 v)) := by
  have z := (Along.pairCart g f c d h).periodN_pullN e v
  rw [periodN_field] at z
  rw [z]
  have l := Along.pairB_pullB_cart ℂ 1 (hol_pt_comp e) g f c d h
    ((Cell.pair f).periodN s 1 v)
  exact (congrArg (relValue (g.an (Sp.pt ι)) p) l).trans
    (relValue_pull _ _ (d.an (hol_pt_comp e)) (c.an (hol_pt_comp e)) (h.an (hol_pt_comp e))
      p q eq _)

include h in
theorem classN_value {x y : D.pt (Sp.pt s)} (p : Path (f.an (Sp.pt s) x) (f.an (Sp.pt s) y))
    {a : ((NΓ R).obj (op X)).E 1} {b : ((NΓ R).obj (op D)).E (1-1)}
    (z : closedN f a b) :
    ∃ (x' y' : E.pt (Sp.pt ι)) (q : Path (g.an _ x') (g.an _ y')),
      c.an (hol_pt_comp e) x' = x ∧ c.an (hol_pt_comp e) y' = y ∧
      (∀ t, d.an (hol_pt_comp e) (q t) = p t) ∧
      pathTest g ι q ((Cell.pair g).period ι 1
        (pairForm g 1 ((Along.pullObj (NΓbase σ) d.hom d.over).f 1 a)
          ((Along.pullObj (NΓbase σ) c.hom c.over).f (1-1) b))) =
      relValue (f.an (Sp.pt s)) p
        (pairB (Sp.pt s) ℂ 1 f ((Cell.pair f).periodN s 1 (classN f 1 a b))) := by
  obtain ⟨x',rfl⟩ := (c.ptHomeo (hol_pt_comp e)).surjective x
  obtain ⟨y',rfl⟩ := (c.ptHomeo (hol_pt_comp e)).surjective y
  let F := d.ptHomeo (hol_pt_comp e)
  have r (u) : g.an (Sp.pt ι) u =
      F.symm (f.an (Sp.pt s) (c.ptHomeo (hol_pt_comp e) u)) :=
    F.eq_symm_apply.mpr (DFunLike.congr_fun (h.an (hol_pt_comp e)) u)
  let q := (p.map F.symm.continuous).cast (r x') (r y')
  have a1 (t) : d.an (hol_pt_comp e) (q t) = p t := F.apply_symm_apply _
  refine ⟨x',y',q,rfl,rfl,a1,?_⟩
  have hq := cart_value e c d h q p a1 (classN f 1 a b)
  rw [(specialize_pair c d h z).2] at hq
  exact hq

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.classN_value
