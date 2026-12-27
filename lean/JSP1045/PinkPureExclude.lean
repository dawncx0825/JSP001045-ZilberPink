import JSP1045.PinkPureFaithful
import JSP1045.PinkPureSlash

noncomputable section
namespace JSP1045.PinkBridge
open OAI.AlgebraicGeometry.ZilberPink Pink PointedDomain
open OAI.NumberTheory.Transcendence Groups Set Filter Topology Matrix Modularity

theorem exclude_level (m : PointedDomain) (K : m.Level) {I : Type} [Finite I]
    (g : I → m.P) (hg : ∀ i, g i ∈ m.Gamma K) (ne : ∀ i, g i ≠ 1) :
    ∃ J : m.Level, J.val ≤ K.val ∧ ∀ i, g i ∉ m.Gamma J := by
  let r (i) : m.P.pts ℚ := ⟨_,m.Gamma_rat K (hg i)⟩
  have h : (K.val : Set m.P.af) ∩ ⋂ i, {m.P.diag (r i)}ᶜ ∈ 𝓝 1 := by
    refine inter_mem (QGrp.Level.nhds K) (iInter_mem.mpr fun i => isClosed_singleton.isOpen_compl.mem_nhds ?_)
    intro e
    have t : m.P.diag (r i) = m.P.diag 1 := (show 1 = m.P.diag (r i) from e).symm.trans
      (map_one _).symm
    exact ne i (congrArg Subtype.val (faithful_diagonal m.P.rational t))
  obtain ⟨J,_,sub⟩ := QGrp.exists_small_neat h
  refine ⟨J,fun _ z => (sub z).1,fun i u => ?_⟩
  obtain ⟨_,_,v⟩ := (mem_Gamma _).mp u
  exact mem_iInter.mp (sub v).2 i rfl

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.exclude_level
