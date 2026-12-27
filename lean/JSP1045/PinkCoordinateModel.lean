import JSP1045.PinkCoordinates
import JSP1045.PinkSheet
import JSP1045.PinkUnionMap
import OAI.NumberTheory.Transcendence.Geo.An.StalkSmooth

noncomputable section
namespace JSP1045.PinkBridge
open Set Topology Filter OAI.AlgebraicGeometry.ZilberPink AG Pink
open OAI.NumberTheory.Transcendence Groups Analytic
open _root_.AlgebraicGeometry
variable {D : Datum} {K : D.Level}

namespace Coordinates
variable (A : Coordinates D K)

abbrev domain (i : A.I) := ↥(connectedComponent (A.x i))

def s (i : A.I) : A.domain i → Double D K := sheet K (A.a i) (A.x i)

theorem assemble_model (X : A.I → Type) [∀ i, Var (X i)]
    (sm : ∀ i, Smooth (model (X i)).π) (qp : ∀ i, IsQuasiProjective (model (X i)).π)
    (p : ∀ i, X i → A.target) (mp : ∀ i, Morph (p i)) (fp : ∀ i y, (p i ⁻¹' {y}).Finite)
    (g : ∀ i, A.domain i → X i) (sur : ∀ i, Function.Surjective (g i))
    (iso : ∀ i u, HolIsoAt (g i) u) (eq : ∀ i, p i ∘ g i = A.f ∘ A.s i)
    (inv : ∀ i u v, A.s i u = A.s i v ↔ g i u = g i v) :
    ∃ P : Pink.Space D K, Represents A P := by
  obtain ⟨Z,w,j,b,sz,qz,oj,cj,mb,fb,ej,dj⟩ := union_map X sm qp p mp fp
  choose k t ht using (show ∀ z, ∃ i u, A.s i u = z from A.cover)
  let e (z) := j (k z) (g (k z) (t z))
  have es (i) (u : A.domain i) : e (A.s i u) = j i (g i u) := by
    have aux (a) (v : A.domain a) (h : A.s a v = A.s i u) : j a (g a v) = j i (g i u) := by
      obtain rfl := A.disjoint a i v u h
      rw [(inv _ v u).mp h]
    exact aux _ _ (ht _)
  have be (z) : b (e z) = A.f z := by
    change (b ∘ j (k z)) _ = _
    rw [ej]
    exact (congrFun (eq (k z)) (t z)).trans (congrArg A.f (ht z))
  have inj : Function.Injective e := by
    have aux (i l) (u : A.domain i) (v : A.domain l) (h : j i (g i u) = j l (g l v)) :
        A.s i u = A.s l v := by
      by_cases hl : i = l
      · subst l
        exact (inv i u v).mpr ((oj i).imm.injective h)
      · exact (Set.disjoint_left.mp (dj hl) ⟨_,h⟩ (mem_range_self _)).elim
    intro z u h
    exact (ht z).symm.trans ((aux _ _ (t z) (t u) h).trans (ht u))
  have onto : Function.Surjective e := by
    intro z
    obtain ⟨i,v,rfl⟩ := cj z
    obtain ⟨u,rfl⟩ := sur i v
    exact ⟨A.s i u,es i u⟩
  let F a := e ∘ proj D K a
  have hol (a x) : HolIsoAt (F a) x := by
    obtain ⟨i,u,h⟩ := A.cover (proj D K a x)
    obtain ⟨r,hr,er,ev⟩ := sheet_transition K (A.a i) a (A.x i) x u h
    have hf : HolIsoAt (j i ∘ g i) (r x) := ((oj i).holIsoAt _).comp (iso i _)
    apply (hf.comp hr).congr
    filter_upwards [ev] with z hz
    exact (es i (r z)).symm.trans (congrArg e hz)
  have ce : Continuous e := by
    apply continuous_def.mpr
    intro S ho
    apply isOpen_iff_forall_mem_open.mpr
    intro z hz
    obtain ⟨⟨a,x⟩,rfl⟩ := (quotient D K).surjective z
    let U := (F a) ⁻¹' S
    have ou : IsOpen U := ho.preimage (HolIsoAt.isLocalHomeomorph (hol a)).continuous
    refine ⟨_,?_,open_double K a _ ou,x,hz,rfl⟩
    rintro _ ⟨u,hu,rfl⟩
    exact hu
  have oe : IsOpenMap e := by
    intro S ho
    apply isOpen_iff_forall_mem_open.mpr
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨⟨a,x⟩,rfl⟩ := (quotient D K).surjective z
    have ct : Continuous (proj D K a) :=
      (quotient D K).continuous.comp (continuous_const.prodMk continuous_id)
    refine ⟨_,?_,(HolIsoAt.isLocalHomeomorph (hol a)).isOpenMap _ (ho.preimage ct),x,hz,rfl⟩
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨_,hu,rfl⟩
  have q : IsQuotientMap (Function.uncurry F) :=
    (oe.isQuotientMap ce onto).comp (quotient D K)
  have hF (a x) : HolIsoAt (points Z ∘ F a) x := (holIsoAt_points _).comp (hol a x)
  let P : Pink.Space D K :=
    { carrier := Z
      normal := normalVar_of_smooth sz
      qp := qz
      proj := F
      quotient := q
      proj_eq := fun x y a b => inj.eq_iff.trans (proj_eq K x y a b)
      hol := fun a x => (hF a x).holAt
      stalk := fun a x _ => (hF a x).bijective_pull.comp ((model Z).π.bijective_anHolOs _) }
  exact ⟨P,b,mb,fb,fun a x => be _⟩

end Coordinates
end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.Coordinates.assemble_model
