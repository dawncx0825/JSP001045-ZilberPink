import JSP1045.PrymRationalPair
import JSP1045.PrymNodeUniversal

/-! Allow all zeros to move, including those in the boundary, while
keeping the very same initial branch section over the whole given base.
No genericity requirement on the original anchor is needed here. -/
noncomputable section
set_option maxHeartbeats 290000
namespace JSP1045.Prym.NodeOrbit
open AlgebraicGeometry CategoryTheory Set SFT
open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems

variable {K : Hall} {I : Type} {X : SNC K.A} {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}

abbrev completed (X : SNC K.A) := SnPair.compact X.bar

lemma no_boundary : (range (completed X).j.hom)ᶜ = ∅ := by
  ext x
  exact iff_of_false (fun h => h ⟨x,rfl⟩) (notMem_empty _)

def forgetMarks (m : MarkedPolynomial X z N) :
    MarkedPolynomial (completed X) (unmarked (completed X)) N :=
  ⟨m.ι,m.D,m.n,m.high,m.pos,m.P,m.Q,m.hp,m.hq,
    m.transverse,by simp [targets]⟩

theorem movable_compact (m : MarkedPolynomial X z N) (dim : ∀ x, X.U.π.rdim x = 1)
    (high : 2 < m.n) :
    ∃ M : Moving (completed X) (unmarked (completed X)) N (Sp.pt K.a.toRingHom),
      M.m = forgetMarks m := by
  let v := K.a.toRingHom
  let Y := X.bar.baseChange (Sp.map v)
  let r := X.bar.cart (Sp.map v)
  let D := m.D.pull r
  have hd : ∀ x, Y.π.rdim x = 1 := fun x =>
    (Scheme.Hom.rdim_baseChange r.pb x).trans (compact_dim X dim _)
  have : Smooth Y.π :=
    MorphismProperty.of_isPullback (P := @Smooth) r.pb inferInstance
  have : IsProjective Y.π := IsProjective.of_isPullback r.pb inferInstance
  have : IsProper Y.π := IsProjective.isProper _
  have H := m.transverse.pull r.pb
  let T := interiorZeros Y (r.hom.rawMap m.s) ∅
  have ht : T.Finite :=
    ((finite_support (X := Y) H hd).preimage Y.support_injective.injOn).subset fun _ h => h.2
  obtain ⟨c,d,hc,hd',den,sep⟩ := rational_pair D hd ht high
  let i := algebraMap ℚ K.A
  have pull (p : MvPolynomial m.ι ℚ) :
      r.hom.rawMap (m.D.eval (MvPolynomial.map i p)) =
        D.eval (MvPolynomial.map (algebraMap ℚ ℂ) p) := by
    rw [← m.D.pull_eval r,MvPolynomial.map_map,show v.comp i = algebraMap ℚ ℂ from Subsingleton.elim ..]
  have t : FiberSep X.bar (Sp.pt v) m.s (m.D.eval (MvPolynomial.map i c))
      (m.D.eval (MvPolynomial.map i d)) ∅ := by
    apply fiber_down r
    rw [preimage_empty,pull,pull]
    exact ⟨by simp,by simp,den,sep⟩
  refine ⟨⟨forgetMarks m,MvPolynomial.map i c,MvPolynomial.map i d,hc.map i,hd'.map i,?_,?_,?_⟩,rfl⟩
  · exact fun x h => (h ⟨x,rfl⟩).elim
  · exact fun x h => (h ⟨x,rfl⟩).elim
  · rw [no_boundary]
    exact t

end JSP1045.Prym.NodeOrbit
#print axioms JSP1045.Prym.NodeOrbit.movable_compact
