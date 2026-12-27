import JSP1045.PrymVanPoints
import OAI.NumberTheory.Transcendence.Geo.An.Affine

/-! Analytification of the projective double cover of a family of curves
with affine parameter space. -/
noncomputable section
namespace JSP1045.Prym.DoubleCover
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence LineBundle
open Set Filter Topology

variable {X T S : Scheme.{0}} {L : X.Line} {a : T ⟶ X} {d : T.Raw}
    (π : X ⟶ S) (s : S.pt ℂ) (D : DoubleCover (a.lineMap L) d)

abbrev Space := (D.p ≫ a ≫ π).An s

def base : C(Space π s D,(a ≫ π).An s) :=
  ⟨D.p.an rfl,D.p.continuous_an _⟩

lemma proper_base : IsProperMap (base π s D) := by
  have := IsProjective.isProper D.p
  exact D.p.isProperMap_an rfl

def curve : C(Space π s D,π.An s) :=
  ⟨a.an rfl ∘ base π s D,(a.continuous_an _).comp (base π s D).continuous⟩

def root (z : Space π s D) := z.val.eval D.y

lemma square (z : Space π s D) : root π s D z ^ 2 = (base π s D z).val.eval d :=
  D.universal.pt_eq _

lemma full (x : (a ≫ π).An s) (w : ℂ) (hw : w ^ 2 = x.val.eval d) :
    ∃ z, base π s D z = x ∧ root π s D z = w := by
  obtain ⟨y,hy,ey⟩ := D.universal.pt_full _ _ hw
  exact ⟨⟨y,by rw [Scheme.pt.pt_comp,hy,x.prop]⟩,Subtype.ext hy,ey⟩

lemma determine (x y : Space π s D) (e : base π s D x = base π s D y)
    (u : root π s D x = root π s D y) : x = y :=
  Subtype.ext (D.universal.pt_ext _ _ (congrArg Subtype.val e) u)

def involution : C(Space π s D,Space π s D) :=
  let h : D.universal.deck ≫ D.p ≫ a ≫ π = D.p ≫ a ≫ π := by
    rw [← Category.assoc,D.universal.deck_p]
  ⟨D.universal.deck.an h,D.universal.deck.continuous_an _⟩

lemma involution_base (z) : base π s D (involution π s D z) = base π s D z :=
  Subtype.ext (D.universal.pt_deck _).1

lemma involution_root (z) : root π s D (involution π s D z) = -root π s D z :=
  (D.universal.pt_deck _).2

lemma involution_sq (z) : involution π s D (involution π s D z) = z :=
  determine π s D _ _ (by rw [involution_base,involution_base])
    (by rw [involution_root,involution_root,neg_neg])

def mult (e : X.Rawˣ) (x : π.An s) := x.val.eval (e⁻¹).val

lemma mult_ne (e : X.Rawˣ) (x : π.An s) : mult π s e x ≠ 0 :=
  ((e⁻¹).isUnit.map x.val.eval).ne_zero

lemma cont_coef (e : X.Rawˣ) (x : π.An s) (he : L.RegAt x.val.support e.val)
    {w : X.Raw} (hw : (L^2).Reg w) :
    ContinuousAt (fun b : π.An s => mult π s e b ^ 2 * b.val.eval w) x := by
  have h : X.RegAt x.val.support ((e⁻¹).val ^ 2 * w) := by
    apply LineBundle.RegAt.scheme
    simpa using (he.inv.pow 2).mul (hw _)
  refine (Scheme.pt.continuousAt_eval (x := x.val) h).comp
    continuous_subtype_val.continuousAt |>.congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun z => by simp [mult]

lemma cont_root (e : X.Rawˣ) (x : Space π s D)
    (he : L.RegAt (curve π s D x).val.support e.val) :
    ContinuousAt (fun b => mult π s e (curve π s D b) * root π s D b) x := by
  have hh : L.RegAt ((D.p ≫ a) x.val.support) e.val := he
  have h : D.Y.RegAt x.val.support ((D.p ≫ a).rawMap (e⁻¹).val * D.y) := by
    apply LineBundle.RegAt.scheme
    simpa using (hh.inv.pull (D.p ≫ a) x.val.support).mul (D.universal.reg _)
  refine (Scheme.pt.continuousAt_eval (x := x.val) h).comp
    continuous_subtype_val.continuousAt |>.congr_of_eventuallyEq ?_
  refine Eventually.of_forall fun z => ?_
  change ((D.p ≫ a).pt z.val).eval (e⁻¹).val * z.val.eval D.y = z.val.eval _
  rw [Scheme.pt.eval_pt,map_mul]

lemma local_frames (x : π.An s) :
    ∃ e : X.Rawˣ, ∀ᶠ z : π.An s in 𝓝 x, L.RegAt z.val.support e.val := by
  obtain ⟨e,h⟩ := L.exists_frame' x.val.support
  exact ⟨e,((Scheme.pt.continuous_support.comp continuous_subtype_val).tendsto x).eventually
    h.eventually⟩

section Affine
open AffineSpace
variable {ι : Type}

def pa (x : ((𝔸(ι;X) ↘ X) ≫ π).An s) : π.An s × (ι → ℂ) :=
  ((𝔸(ι;X) ↘ X).an (π' := π) rfl x,ptCoord x.val)

def pb (z : π.An s × (ι → ℂ)) : ((𝔸(ι;X) ↘ X) ≫ π).An s :=
  ⟨pt z.1.val z.2,by rw [Scheme.pt.pt_comp,pt_over,z.1.prop]⟩

def parameters :
    ((𝔸(ι;X) ↘ X) ≫ π).An s ≃ₜ π.An s × (ι → ℂ) where
  toFun := pa π s
  invFun := pb π s
  left_inv x := Subtype.ext (pt_ptCoord x.val)
  right_inv z := Prod.ext (Subtype.ext (pt_over z.1.val z.2)) (ptCoord_pt z.1.val z.2)
  continuous_toFun := ((𝔸(ι;X) ↘ X).continuous_an (π' := π) (s := s) rfl).prodMk
    (((ptHomeomorph ι X).continuous.comp continuous_subtype_val).snd)
  continuous_invFun := IsInducing.subtypeVal.continuous_iff.mpr
    ((ptHomeomorph ι X).symm.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))

variable {δ : 𝔸(ι;X).Raw} (C : DoubleCover ((𝔸(ι;X) ↘ X).lineMap L) δ)

def params : C(Space π s C, ι → ℂ) :=
  ⟨fun z => ptCoord (base π s C z).val,
    ((parameters π s (ι := ι)).continuous.comp (base π s C).continuous).snd⟩

lemma proper_curve_params :
    IsProperMap (fun z => (curve π s C z,params π s C z)) :=
  (parameters π s (ι := ι)).isProperMap.comp (proper_base π s C)

lemma equation (z) :
    root π s C z ^ 2 = (pt (curve π s C z).val (params π s C z)).eval δ := by
  rw [square]
  exact congrArg (fun x : 𝔸(ι;X).pt ℂ => x.eval δ) (pt_ptCoord _).symm

lemma realize (x : π.An s) (t : ι → ℂ) (w : ℂ)
    (hw : w ^ 2 = (pt x.val t).eval δ) :
    ∃ z, curve π s C z = x ∧ params π s C z = t ∧ root π s C z = w := by
  let F := parameters π s (ι := ι)
  obtain ⟨z,hz,ez⟩ := full π s C (F.symm (x,t)) w hw
  have e : (curve π s C z,params π s C z) = (x,t) :=
    (congrArg F hz).trans (F.apply_symm_apply _)
  exact ⟨z,(Prod.mk.inj e).1,(Prod.mk.inj e).2,ez⟩

lemma recognize (z z' : Space π s C) (eq : curve π s C z = curve π s C z')
    (et : params π s C z = params π s C z') (ew : root π s C z = root π s C z') :
    z = z' :=
  determine π s C _ _ ((parameters π s (ι := ι)).injective (Prod.ext eq et)) ew

end Affine
end JSP1045.Prym.DoubleCover
#print axioms JSP1045.Prym.DoubleCover.proper_curve_params
#print axioms JSP1045.Prym.DoubleCover.realize
