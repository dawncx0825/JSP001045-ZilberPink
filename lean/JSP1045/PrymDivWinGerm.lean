import JSP1045.PrymDivWindowCycle
import JSP1045.PrymDivRelMap
import OAI.NumberTheory.Transcendence.Geo.An.Etale
import OAI.NumberTheory.Transcendence.Geo.Point.Sub
import JSP1045.PrymDivFamilyClass
import OAI.NumberTheory.Transcendence.Geo.Point.LocalFamily

/-! Singular representatives of a patched de Rham class on the
actual family, with the specified local primitive on each window. -/
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 245000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite Function Filter Topology
open OAI.NumberTheory.Transcendence Geo Cx Cell LogFam Betti Analytic

variable {S T : Scheme.{0}} {X : SFT S} {Y : SFT T}
    {v : S ⟶ T} {s : S.pt ℂ} {t : T.pt ℂ}

lemma cart_hol (a : SFT.Cart v X Y) (h : v.pt s = t) (x : X.pt s) :
    HolIsoAt (a.an h) x := by
  exact ⟨a.pb.regAt_anHomeomorph h x, (a.ptHomeo h).symm,
    a.pb.regAt_anHomeomorph_symm h _,
    Eventually.of_forall (a.ptHomeo h).symm_apply_apply,
    Eventually.of_forall (a.ptHomeo h).apply_symm_apply⟩

section Complex
variable {R : Type} [CommRing R] {Z : SchFT R} (σ : R →+* ℂ)
    {U V : Opens Z.X} {u w : (omega Z).Raw} {g : Z.X.Raw}
    (a : Patched (od Z) U V u w g)
    {W : SchFT ℂ}
local notation "B" => Z.baseChange (Sp.map σ)
local notation "j₀" => Z.cart (Sp.map σ)
local notation "idC" => RingHom.id ℂ
local notation "s₀" => Sp.pt (RingHom.id ℂ)
local notation "e₀" => hol_pt_comp (RingHom.id_comp σ)

variable (j : W ⟶ Z.baseChange (Sp.map σ))
    (k : Sh.Piece (chartArrow σ j).base (part U) (Sh.const (TopSite W.X) Unit))

theorem readOne_germ (h : (omega Z).RegOn U u) (x : W.X) :
    let β := (du (j₀).over).rawMap u
    let e : j.hom ≫ (B).π = W.π ≫ 𝟙 _ := j.over.trans (Category.comp_id _).symm
    algFormGerm (readOne σ j k h) x =
      (algDiffStalk x).ι ((du e).rawMap β x) := by
  let e : j.hom ≫ (B).π = W.π ≫ 𝟙 _ := j.over.trans (Category.comp_id _).symm
  let d := LogFam.Map.allows (ordinaryMap (j₀).over) (j.hom x)
  let t := LogFam.Map.allows (ordinaryMap e) x
  let r := (j₀).hom (j.hom x)
  change t.map.f (d.map.f (((od Z).stalk r).ι (u r))) = _
  exact (congrArg t.map.f (d.map_ι (u r))).trans (t.map_ι _)

def localArrow : C(W.pt s₀,Z.pt (Sp.pt σ)) := ((j₀).an e₀).comp (j.an s₀)

theorem readZero_germ (h : Z.X.𝒪.RegOn U g) (x : W.X) :
    algFormGerm (readZero σ j k h) x =
      (algDiffStalk x).of ((j.hom.rawMap ((j₀).hom.rawMap g)) x) := by
  let e : j.hom ≫ (B).π = W.π ≫ 𝟙 _ := j.over.trans (Category.comp_id _).symm
  let d := LogFam.Map.allows (ordinaryMap (j₀).over) (j.hom x)
  let t := LogFam.Map.allows (ordinaryMap e) x
  let r := (j₀).hom (j.hom x)
  change t.map.f (d.map.f (((od Z).stalk r).of (g r))) = _
  exact (congrArg t.map.f (d.map_of (g r))).trans (t.map_of _)


theorem readZero_value (h : Z.X.𝒪.RegOn U g) (x : W.pt s₀) :
    (asForm idC (readZero σ j k h)).value x = (localArrow σ j x).val.eval g := by
  have hg := readZero_germ σ j k h x.val.support
  have ht : SmoothAt (fun _ : ℝ => x) 0 := regAt_const
  rw [Form.value,eval_asForm idC ht rfl,hg,plotEval_of,AlgHom.commutes]
  change x.val.eval (j.hom.rawMap ((j₀).hom.rawMap g)) =
    ((j₀).hom.pt (j.hom.pt x.val)).eval g
  rw [Scheme.pt.eval_pt,Scheme.pt.eval_pt]


end Complex
end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.readOne_germ
#print axioms JSP1045.Prym.Graph.readZero_germ
#print axioms JSP1045.Prym.Graph.readZero_value
end
