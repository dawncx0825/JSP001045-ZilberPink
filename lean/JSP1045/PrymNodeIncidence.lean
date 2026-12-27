import JSP1045.PrymNodeMoves

/-! Ordered pairs of nodes. A path-connected parameter space covering
all pairs over the base point handles every permutation test. Surjectivity
on based loops to the square of the fixed curve handles the translations. -/
noncomputable section
namespace JSP1045.Prym.NodeOrbit
open AlgebraicGeometry CategoryTheory SFT
open OAI.NumberTheory.Transcendence Betti
open PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies

variable {S R : Scheme.{0}} {U D : SFT S} {Y : SFT R} {f : S ⟶ R}
    {T B : Type} [TopologicalSpace T] [TopologicalSpace B]
    {s : C(T,S.pt ℂ)} {x : T} {b : Cart f U Y} {u : D ⟶ U}

def LoopSurj {A : Type} [TopologicalSpace A] (p : C(B,A)) (y : B) : Prop :=
  ∀ γ : Path (p y) (p y), ∃ q : Path y y, (q.map p.continuous).Homotopic γ

structure Incidence (B : Type) [TopologicalSpace B] (D : SFT S) (f : S ⟶ R)
    (s : C(T,S.pt ℂ)) (x : T) where
  base : C(B,T)
  l : C(B,D.X.pt ℂ)
  r : C(B,D.X.pt ℂ)
  vert (z) : f.pt (s (base z)) = f.pt (s x)
  le (z) : D.π.pt (l z) = s (base z)
  re (z) : D.π.pt (r z) = s (base z)
  atPair (i j : D.pt (s x)) : i ≠ j → ∃ z, base z = x ∧ l z = i.val ∧ r z = j.val

namespace Incidence
variable (a : Incidence B D f s x) (b : Cart f U Y) (u : D ⟶ U)
    {z w : B} {i j : D.pt (s x)}

def arrow (q : Path z w) (e : a.base z = x) (d : a.base w = x) : Path x x :=
  (q.map a.base.continuous).cast e.symm d.symm

def rise (q : Path z w) (e : a.base z = x) (d : a.base w = x)
    (p : C(B,D.X.pt ℂ)) (hp : ∀ v, D.π.pt (p v) = s (a.base v))
    (g : p z = i.val) (h : p w = j.val) : Rise (a.arrow q e d) i j :=
  ⟨(q.map p.continuous).cast g.symm h.symm,fun t => hp (q t)⟩

private lemma mem (p : C(B,D.X.pt ℂ)) (hp : ∀ v, D.π.pt (p v) = s (a.base v)) (z) :
    Y.π.pt (b.hom.pt (u.hom.pt (p z))) = f.pt (s x) := by
  have h : U.π.pt (u.hom.pt (p z)) = s (a.base z) := by
    rw [← Scheme.pt.pt_comp,u.over,hp]
  rw [← Scheme.pt.pt_comp,b.over,Scheme.pt.pt_comp,h,a.vert]

def image (p : C(B,D.X.pt ℂ)) (hp : ∀ v, D.π.pt (p v) = s (a.base v)) :
    C(B,Y.pt (f.pt (s x))) :=
  ⟨fun z => ⟨_,a.mem b u p hp z⟩,
    (b.hom.continuous_pt.comp (u.hom.continuous_pt.comp p.continuous)).subtype_mk _⟩

def points : C(B,Y.pt (f.pt (s x)) × Y.pt (f.pt (s x))) :=
  (a.image b u a.l a.le).prodMk (a.image b u a.r a.re)


private lemma detect {A W : Type} [TopologicalSpace A] [TopologicalSpace W]
    (e : A ≃ₜ W) {a : A} {b : W} (p q : Path a a) (r l : Path b b)
    (eq : ∀ t, e (p t) = r t) (el : ∀ t, e (q t) = l t)
    (h : r.Homotopic l) : loopClass p = loopClass q := by
  have d := h.map (show C(W,A) from ⟨e.symm,e.symm.continuous⟩)
  have be : e.symm b = a := by simpa using congrArg e.symm (eq 0).symm
  have g : (r.map e.symm.continuous).cast be.symm be.symm = p :=
    Path.ext (funext fun t => (congrArg e.symm (eq t)).symm.trans (e.symm_apply_apply _))
  have g' : (l.map e.symm.continuous).cast be.symm be.symm = q :=
    Path.ext (funext fun t => (congrArg e.symm (el t)).symm.trans (e.symm_apply_apply _))
  have hc : Path.Homotopic.Quotient.mk p = Path.Homotopic.Quotient.mk q := by
    rw [← g,← g',Path.Homotopic.Quotient.mk_cast,Path.Homotopic.Quotient.mk_cast,
      show Path.Homotopic.Quotient.mk (r.map e.symm.continuous) =
        .mk (l.map e.symm.continuous) from Quotient.sound d]
  exact congrArg (fun v => Additive.ofMul (FundamentalGroup.fromPath v)) hc

set_option maxHeartbeats 550000 in
theorem sweeps [PathConnectedSpace B] {i j : D.pt (s x)}
    (hz : a.base z = x) (hi : a.l z = i.val) (hj : a.r z = j.val)
    (surj : LoopSurj (a.points b u) z) : Sweeps b u s x where
  pair i j k l ij kl := by
    obtain ⟨p,hp,g,h⟩ := a.atPair i j ij
    obtain ⟨v,hv,d,e⟩ := a.atPair k l kl
    let q := PathConnectedSpace.somePath p v
    exact ⟨a.arrow q hp hv,fun t => a.vert (q t),
      ⟨a.rise q hp hv a.l a.le g d⟩,⟨a.rise q hp hv a.r a.re h e⟩⟩
  motion := by
    refine ⟨i,j,fun γ => ?_⟩
    let e := b.pb.anHomeomorph (show f.pt (s x) = f.pt (s x) from rfl)
    have he : a.points b u z = (e (u.an (s x) i),e (u.an (s x) j)) := by
      apply Prod.ext <;> apply Subtype.ext
      · exact congrArg (fun y => b.hom.pt (u.hom.pt y)) hi
      · exact congrArg (fun y => b.hom.pt (u.hom.pt y)) hj
    let c := Path.refl (u.an (s x) j)
    let α := ((γ.map e.continuous).prod (c.map e.continuous)).cast he he
    obtain ⟨q,hq⟩ := surj α
    let l := a.rise q hz hz a.l a.le hi hi
    let r := a.rise q hz hz a.r a.re hj hj
    have hv : ∀ t, f.pt (s (a.arrow q hz hz t)) = f.pt (s x) := fun t => a.vert (q t)
    refine ⟨_,hv,l,r,?_,?_⟩
    · exact detect e _ γ _ _ (fun t => Subtype.ext (seen b u hv l t))
        (fun t => rfl) (hq.map ContinuousMap.fst)
    · exact (detect e _ c _ _ (fun t => Subtype.ext (seen b u hv r t))
        (fun t => rfl) (hq.map ContinuousMap.snd)).trans loopClass_refl

end Incidence
end JSP1045.Prym.NodeOrbit
#print axioms JSP1045.Prym.NodeOrbit.Incidence.sweeps
