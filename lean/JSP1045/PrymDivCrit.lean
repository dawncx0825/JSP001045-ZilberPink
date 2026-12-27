import JSP1045.PrymDivFiber

/-! A Morse function on a smooth finite type scheme has a finite
critical locus, even when the scheme is not proper. -/
noncomputable section
set_option maxHeartbeats 90000
namespace JSP1045.Prym
open AlgebraicGeometry CategoryTheory Scheme Set
open OAI.NumberTheory.Transcendence

variable {k : Type} [Field k] [IsAlgClosed k] {X : SchFT k}

lemma finite_of_etale_pts (Y : SchFT k)
    (he : ∀ y : Y.ratPt, Y.π.EtaleAt y.val.support) : Finite Y.ratPt := by
  have : Etale Y.π := by
    apply Hom.etale_iff_forall_etaleAt.mpr
    intro y
    by_contra hn
    have h : IsOpen {x | Y.π.EtaleAt x} :=
      isOpen_iff_mem_nhds.mpr fun _ => Hom.EtaleAt.eventually
    obtain ⟨x,hx⟩ := SFT.exists_ratPt_mem (X := Y) ⟨y,hn⟩ h.isClosed_compl.isLocallyClosed
    exact hx (he x)
  have : LocallyQuasiFinite Y.π := by
    constructor
    intro U hU V hV hVU
    let := (Y.π.appLE U V hVU).hom.toAlgebra
    have := (Etale.etale_appLE (f := Y.π) hU hV hVU).toAlgebra
    exact inferInstanceAs (Algebra.QuasiFinite Γ(Sp k, U) Γ(Y.X, V))
  have : Finite Y.X := by
    apply finite_univ_iff.mp
    exact (Y.π.finite_preimage_singleton (Sp.pt (RingHom.id k)).support).subset
      fun y _ => Subsingleton.elim _ _
  exact Finite.of_injective _ Y.support_injective

theorem finite_morse [Smooth X.π] {g : X.X.Raw} (rg : X.X.RegOn univ g)
    (m : X.SimpleMorse g) :
    {x : X.ratPt | X.π.Critical x.val g}.Finite := by
  obtain ⟨C,i,ci⟩ := X.π.exists_critScheme rg
  have := ci.closed
  have : IsSFT i := {}
  let Y : SchFT k := ⟨C,i ≫ X.π⟩
  let j : Y ⟶ X := ⟨i,rfl⟩
  have : Finite Y.ratPt := finite_of_etale_pts Y fun y =>
    (ci.etaleAt_iff y.val).mpr (m.morse (j.pt y) (ci.critical y.val))
  apply (finite_range (j.pt (s := Sp.pt (RingHom.id k)))).subset
  intro x hx
  obtain ⟨q,hq⟩ := (ci.critical_iff _).mp hx
  have he := j.pt_over q
  change X.π.pt (i.pt q) = Y.π.pt q at he
  rw [hq,x.property] at he
  exact ⟨⟨q,he.symm⟩,Subtype.ext hq⟩

namespace BranchSystem

variable {L : X.X.Line} {s h : X.X.Raw} {W : BranchSystem L s h X.π}
    {u v : W.ι → k}

def critical (W : BranchSystem L s h X.π) (u v : W.ι → k) :=
  {x : (W.away v).ratPt | (W.away v).π.Critical x.val (-W.ratio u v)}

def time (W : BranchSystem L s h X.π) (u v : W.ι → k) (x : (W.away v).ratPt) :=
  x.val.eval (-W.ratio u v)

def exceptional (W : BranchSystem L s h X.π) (u v : W.ι → k) :=
  W.time u v '' W.critical u v

lemma Pencil.finite_critical [Smooth X.π] (p : W.Pencil u v) : (W.critical u v).Finite := by
  have : Smooth (W.away v).π := by
    rw [← (W.inc v).over]
    infer_instance
  exact finite_morse (W.ratio_reg u v).neg p.time

lemma Pencil.finite_exceptional [Smooth X.π] (p : W.Pencil u v) :
    (W.exceptional u v).Finite := p.finite_critical.image _

lemma Pencil.distinct (p : W.Pencil u v) : InjOn (W.time u v) (W.critical u v) :=
  fun x hx y hy => p.time.inj x y hx hy

end BranchSystem
end JSP1045.Prym
#print axioms JSP1045.Prym.BranchSystem.Pencil.finite_exceptional
