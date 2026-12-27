import JSP1045.PinkJacobiPrime
import JSP1045.PinkBranchMap

/-! Paired dimension for the full mixed construction from pure systems. -/
noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink AG Pink Pink.PointedDomain PurePeriod
open OAI.NumberTheory.Transcendence Groups QGrp Hodge Analytic Set
open JSP1045.Jacobi PolarOrigin JSP1045.PinkGrowth

namespace JacobiData
variable {m n : PointedDomain} (a : JacobiData m) (b : JacobiData n)
    (P : PureModel a.base) (Q : PureModel b.base) (f : m.Hom n)

theorem pair_display :
    ∃ D : Reduction m.dom, Nonempty (Display D
      (fun x => (a.eval P.branch x,b.eval Q.branch (f.onDom x)))) := by
  obtain ⟨j,-,eq⟩ := descend_pure a.pure b.pure b.inj f
  let N := QGrp.Level.cut P.K j.φ Q.K
  obtain ⟨K,nk,hs,ar⟩ := a.refine_level N
  obtain ⟨L,-,ht,-⟩ := b.refine_level Q.K
  let J := QGrp.Level.cut K f.φ L
  have jk : J.val ≤ K.val := inf_le_left
  have neat : DefinedOver.LevelNeat J.val := by
    intro u
    apply (nk u).mono
    intro g hg
    obtain ⟨r,w⟩ := DefinedOver.mem_levelAt.mp hg
    exact DefinedOver.mem_levelAt.mpr ⟨r,jk w⟩
  obtain ⟨D,M,h⟩ := a.choose_descent N J neat
  have r : ∀ g ∈ m.Gamma J, a.q.φ g ∈ a.base.Gamma N :=
    fun g hg => ar g (Gamma_mono jk hg)
  have s : ∀ g ∈ a.base.Gamma N, g ∈ a.base.Gamma P.K :=
    fun _ hg => Gamma_mono (show N.val ≤ P.K.val from inf_le_left) hg
  have t : ∀ g ∈ a.base.Gamma N, j.φ g ∈ b.base.Gamma Q.K :=
    fun _ hg => cut_level j (J := P.K) (L := Q.K) le_rfl hg
  let i := PointedDomain.Hom.id m
  have u := folded a i D hs (K := J) (fun _ hg => Gamma_mono jk hg) h.move
  have v := folded b f D ht (K := J) (fun _ hg => cut_level f (J := K) (L := L) le_rfl hg) h.move
  obtain ⟨A⟩ := a.pure_display h r P (PointedDomain.Hom.id _) s
  obtain ⟨B⟩ := a.pure_display h r Q j t
  obtain ⟨C⟩ := a.fibre_display i h.toLifted u
  obtain ⟨E⟩ := b.fibre_display f h.toLifted v
  have e : Q.eval ∘ j.onDom ∘ a.q.onDom = Q.eval ∘ b.q.onDom ∘ f.onDom :=
    funext fun x => congrArg Q.eval (eq x)
  rw [e] at B
  exact ⟨D,⟨(A.pair C).pair (B.pair E)⟩⟩

theorem pair_dim (u : m.dom) (d : ℕ) (h : HasDim u d) :
    dimZ (range (fun x => (a.eval P.branch x,b.eval Q.branch (f.onDom x)))) ≤ d := by
  obtain ⟨D,⟨w⟩⟩ := a.pair_display b P Q f
  have := m.connected
  have := m.manifold
  apply w.dim u
  intro x
  exact hasDim_iff.mpr (((IsLocallyConstant.iff_eventually_eq _).mpr cdim_eventually).apply_eq_of_preconnectedSpace x u |>.trans h.cdim_eq)

end JacobiData

abbrev PureQuotientModels := ∀ m : PointedDomain, m.P.Red → PureModel m

def mixedModels (a : ∀ m, JacobiData m) (p : PureQuotientModels) : Branches :=
  extendBranches a (fun m h => (p m h).branch)

theorem models_bound (a : ∀ m, JacobiData m) (p : PureQuotientModels) :
    BranchBound (mixedModels a p) := by
  intro m n f u d h
  exact (a m).pair_dim (a n) (p _ (a m).red) (p _ (a n).red) f u d h

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.JacobiData.pair_display
#print axioms JSP1045.PinkBridge.models_bound
