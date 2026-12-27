import JSP1045.ConjugateLift

/-! Local arithmetic and geometric data for a complex input. The data are
independent of every special witness, exceptional component and root chart. -/
noncomputable section
namespace JSP1045
open AlgebraicGeometry Set Module Matrix Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
open OAI.AlgebraicGeometry.ZilberPink.Period
open OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
open OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

variable {G : AGp (Sp ℂ)} {d : G.SemiData} {Y O : Set (Points d)}

structure Presentation (d : G.SemiData) (Y O : Set (Points d)) where
  T : Tile
  r : ℕ
  J : FI
  X : AffineSystem (T.ipow r)
  good : X.Good
  tate : X.HasTate
  base : X.base = T.base r
  n : ℕ
  D : Set (T.Ext r J)
  inp : T.IntInput n D
  cd : ZC D
  dd : Defined D
  F : Set (T.Ext r J)
  closed : ZC F
  j : T.Ext r J → Points d
  morph : letI : Fact (ZLC F) := ⟨closed.zlc⟩; FiniteChart F j
  cov : O ⊆ j '' F
  agree : ∀ x ∈ F, j x ∈ Y → x ∈ D
  tag : ∀ σ : QGal, (qconj σ '' F ∩ F).Nonempty →
      qconj σ '' F ⊆ F ∧ ∃ a : Transport d d,
        a.e '' Y = Y ∧ ∀ y ∈ F, a.e (j y) = j (qconj σ y)
  I : FI
  ι : I → T.iext r J
  t : I → ℂ
  gen : GenericPoint univ t
  fixed : ∀ y ∈ F, ∀ i, y (ι i) = t i

section
attribute [local instance high] zar
theorem Transport.closed {G' : AGp (Sp ℂ)} {d' : G'.SemiData}
    (a : Transport d d') (c : ZC Y) : ZC (a.e '' Y) := a.e.isClosedMap _ c
end

namespace Presentation
variable (p : Presentation d Y O)

def b : p.T.Ext p.r p.J →L[ℂ] (p.I → ℂ) := .pi fun i => .proj (p.ι i)

structure Fibre (σ : QGal) where
  G' : AGp (Sp ℂ)
  d' : G'.SemiData
  a : Transport d d'
  j' : p.T.Ext p.r p.J → Points d'
  morph : letI : Fact (ZLC (qconj σ '' p.F)) := ⟨(conj_zc σ p.closed).zlc⟩
          FiniteChart (qconj σ '' p.F) j'
  comm : ∀ y ∈ p.F, a.e (p.j y) = j' (qconj σ y)
  around : ∀ z ∈ qconj σ '' p.F, z ∈ p.D →
    ∀ᶠ y in 𝓝 z, y ∈ p.D → p.b y = p.b z → y ∈ qconj σ '' p.F ∧ j' y ∈ a.e '' Y
  compat : ∀ k, ∀ y ∈ qconj σ '' p.F, p.T.fst y ∈ p.X.U k → ∀ v, expG d' v = j' y →
    ∃ A : Matrix (Option (BettiFrame.Index G')) p.X.n ℂ,
      Function.Surjective A.mulVecLin ∧
      (p.X.V.fiber (p.X.lift k (p.T.fst y))).IsHom
        ((BettiFrame.data d').homology.markedMHS v) A

theorem finite (cy : ZC Y) (op : ZO O) (l : Bridges)
    (fin : Native Finished p.X) (fibres : ∀ σ, Nonempty (p.Fibre σ)) :
    {W | Maximal (Atypical (torsionCoset d) Y) W ∧ (W ∩ O).Nonempty}.Finite := by
  let _ : Fact (ZLC p.F) := ⟨p.closed.zlc⟩
  have sub (S) (h : Lifted d Y p.F p.j S) : S ⊆ p.F ∩ p.D := by
    refine subset_inter h.1 (fun x hx => p.agree x (h.1 hx) ?_)
    exact (maximal_coset_optimal d cy h.2.2.2).subset (subset_zcl (mem_image_of_mem p.j hx))
  refine Lifted.to_finite cy p.closed p.morph op p.cov
    (complex_fibre_finite l p.good p.tate p.base fin p.inp p.cd p.dd p.closed
      (Lifted.countable p.morph) (fun _ h => h.2.2.1) (fun _ h => h.2.1)
      sub (fun _ h _ k => Lifted.anti h k p.morph) (fun _ h => Lifted.returns p.tag h)
      p.b p.ι (fun _ _ => rfl) p.gen (fun y hy => funext (p.fixed y hy)) ?_)
  intro S h e k z _ _ σ y hy hk
  obtain ⟨f⟩ := fibres σ
  have hs := Lifted.transport (show Lifted d Y p.F p.j S from h) σ f.a
    Subset.rfl rfl f.comm
  have yd := spread_min ((sub S h).trans inter_subset_right) p.cd p.dd (conj_subset_spread σ hy)
  have cc : ZC (f.a.e '' Y) := f.a.closed cy
  refine ⟨⟨f.G',f.d',_,⟨(conj_zc σ p.closed).zlc⟩,f.j',f.morph,_,_,hs.1,rfl,
    cc,hs.2.2.2,f.around y (hs.1 hy) yd,?_⟩⟩
  exact fun x hx => f.compat k x hx.1 hx.2

end Presentation
end JSP1045
