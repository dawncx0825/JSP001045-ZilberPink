import JSP1045.HallTile
/-! Local presentations from a slice of the space of points of a hall. -/
noncomputable section
namespace JSP1045.HallTile
open AlgebraicGeometry Set OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
open OAI.AlgebraicGeometry.ZilberPink.Period

variable {i : FI} {X : AffineSystem (one i)} {G : AGp (Sp ℂ)} {d : G.SemiData}
    {Y O : Set (Points d)}

section
attribute [local instance high] zar

lemma image_zc (g : X.Good) {S : Set X.H.Pt} (h : ZC S) :
    ZC (emb X '' S) := (ci X g).zIsClosedEmbedding.isClosedMap _ h
end

structure Slice (X : AffineSystem (one i)) (d : G.SemiData) (Y O : Set (Points d)) where
  g : X.Good
  tat : X.HasTate
  L : Set i
  S : Set X.H.Pt
  c : ZC S
  j : X.H.Pt → Points d
  chart : letI : Fact (ZLC S) := ⟨c.zlc⟩; FiniteChart S j
  cov : O ⊆ j '' S
  eq : ∀ s ∈ S, j s ∈ Y ↔ s ∈ vanishing X L
  tag : ∀ σ : QGal, (qconj σ '' S ∩ S).Nonempty →
      qconj σ '' S ⊆ S ∧ ∃ a : Transport d d,
        a.e '' Y = Y ∧ ∀ y ∈ S, a.e (j y) = j (qconj σ y)
  I : FI
  ι : I → i
  t : I → ℂ
  gen : GenericPoint univ t
  fixed : ∀ y ∈ S, ∀ k, X.coords y (0,ι k) = t k

namespace Slice
variable (p : Slice X d Y O)

open scoped Classical
def mapPt (z : Ambient X) : Points d :=
  if h : ∃ x, emb X x = z then p.j h.choose else 0

lemma map_emb (s : X.H.Pt) : p.mapPt (emb X s) = p.j s := by
  have h : ∃ x, emb X x = emb X s := ⟨s,rfl⟩
  rw [mapPt,dif_pos h,(ci X p.g).imm.injective h.choose_spec]

lemma cut : ZC (vanishing X p.L) ∧ Defined (vanishing X p.L) := by
  let r : X.H.Pt → p.L → ℂ := fun s k => X.coords s (0,k)
  have h : QMorph r := QMorph.pi fun k => qmorph_hall _ _
  have e : vanishing X p.L = r ⁻¹' {0} := by
    ext s
    exact ⟨fun hs => funext fun k => hs k k.prop,fun hs k hk => congrFun (show r s = 0 from hs) ⟨k,hk⟩⟩
  rw [e]
  refine ⟨zc_singleton.preimage h.morph,Defined.preimage ?_ h⟩
  intro σ y hy
  rw [mem_singleton_iff] at hy ⊢
  subst y
  funext k
  exact ((qmorph_apply k).qconj_apply σ (0 : p.L → ℂ)).symm.trans
    ((qconj_complex σ (0 : ℂ)).trans (map_zero σ))

def pack : Presentation d Y O where
  T := T X
  r := 1
  J := nil
  X := X
  good := p.g
  tate := p.tat
  base := base X
  n := 1
  D := emb X '' vanishing X p.L
  inp := equations X p.L
  cd := image_zc p.g p.cut.1
  dd := p.cut.2.image (qm X)
  F := emb X '' p.S
  closed := image_zc p.g p.c
  j := p.mapPt
  morph := by
    let : Fact (ZLC (emb X '' p.S)) := ⟨(image_zc p.g p.c).zlc⟩
    let : Fact (ZLC p.S) := ⟨p.c.zlc⟩
    exact p.chart.image (ci X p.g).imm (fun s _ => p.map_emb s)
  cov := fun _ h => by
    obtain ⟨s,hs,rfl⟩ := p.cov h
    exact ⟨_,mem_image_of_mem _ hs,p.map_emb s⟩
  agree := by
    rintro _ ⟨s,hs,rfl⟩ a
    rw [p.map_emb] at a
    exact mem_image_of_mem _ ((p.eq s hs).mp a)
  tag := by
    rintro σ ⟨_,⟨_,⟨s,hs,rfl⟩,rfl⟩,t,ht,e⟩
    rw [(qm X).qconj_apply] at e
    obtain rfl := (ci X p.g).imm.injective e
    obtain ⟨h,a,b,c⟩ := p.tag σ ⟨_,mem_image_of_mem _ hs,ht⟩
    refine ⟨?_,a,b,?_⟩
    · rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩
      rw [(qm X).qconj_apply]
      exact mem_image_of_mem _ (h (mem_image_of_mem _ hu))
    · rintro _ ⟨u,hu,rfl⟩
      rw [(qm X).qconj_apply,p.map_emb,p.map_emb,c u hu]
  I := p.I
  ι := fun k => Sum.inl (0,p.ι k)
  t := p.t
  gen := p.gen
  fixed := by
    rintro _ ⟨s,hs,rfl⟩ k
    exact p.fixed s hs k

end Slice
end JSP1045.HallTile
