import JSP1045.AffineModerate
import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.NForms

/-! Degree-zero terms in the affine global differential complex
specialize to evaluation of regular functions. -/
noncomputable section
namespace JSP1045.PanelGrowth

open AlgebraicGeometry CategoryTheory Module Opposite SFT Set
open OAI.NumberTheory.Transcendence Geo Cell Betti Analytic Effective
open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi.GrowthData

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into Geo.toForm
  LogFam.space LogFam.Map.space LogFam.spaceScalar dRforms
attribute [local implicit_reducible] SFT.baseChangeFunctor

variable {H : Hall} {X : SchFT H.A}

lemma eval_sa {Y : Scheme.{0}} {T : Type} [SACoord T]
    {f : T → Y.pt ℂ} (sf : SA univ f) (a : Γ(Y,⊤)) :
    SA univ (fun t => (f t).evalΓ a) :=
  (sf.rawOf ⊤ a).congr fun _ => Scheme.pt.eval_rawOf_top _ _

lemma word_zero {A L : Type} [CommRing A] [Ring L] (f : A →+* L)
    (d : A → L) (l : DWords A) (h : l.Deg 0) :
    l.eval f d = f (l.map Prod.fst).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rcases p with ⟨x,u⟩
    rw [DWords.deg_cons] at h
    obtain ⟨hu,h⟩ := h
    have : u = [] := List.length_eq_zero_iff.mp (by omega)
    subst u
    simp [ih h]

lemma word_zero_value {Y : SchFT ℂ} (l : DWords Γ(Y.X,⊤)) (h : l.Deg 0)
    (z : Y.pt (Sp.pt (RingHom.id ℂ))) :
    (asForm (.id ℂ) (NForms.mk Y l h)).value z = z.val.evalΓ (l.map Prod.fst).sum := by
  have e (p : Y.X) : algFormGerm (NForms.mk Y l h) p =
      (algDiffStalk p).of (Y.X.germOs ⊤ p trivial (l.map Prod.fst).sum) := by
    change NForms.value Y (NForms.mk Y l h) p = _
    rw [← NForms.raw_apply,NForms.raw_mk]
    exact word_zero ((NForms.D Y p).of.comp (Y.X.germOs ⊤ p trivial))
      (fun a => (NForms.D Y p).Dx (Y.X.germOs ⊤ p trivial a)) l h
  rw [asForm_of _ e, Form.value_ofFun]
  exact trivial

theorem value_cost (X : SchFT H.A) [IsAffine X.X] : HasValueCost (H := H) X := by
  intro b
  change ((NΓ H.A).obj (op X)).E 0 at b
  obtain ⟨l,h,rfl⟩ := NForms.mk_surj X b
  let a := (l.map Prod.fst).sum
  refine ⟨fun z => ‖z.val.evalΓ a‖,(eval_sa SA.self.val a).norm,fun t z => ?_⟩
  rw [fiberForm_eq,NForms.base_mk,word_zero_value]
  unfold DWords.subst
  simp only [List.map_map,Function.comp_def]
  change ‖_‖ ≤ ‖((X.cart (Sp.map t.toRingHom)).hom.pt z.val).evalΓ a‖
  rw [Scheme.pt.evalΓ_pt]
  simp only [a,map_list_sum,List.map_map,Function.comp_def]
  exact le_rfl

end JSP1045.PanelGrowth
#print axioms JSP1045.PanelGrowth.value_cost
