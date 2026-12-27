import JSP1045.PrymNodeLogRepresentative
import JSP1045.PrymDivWindowOpen

/-! Identify the open restriction used in the Hodge comparison
with the ordinary one-form used by the two-window construction. -/
noncomputable section
set_option maxHeartbeats 315000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open OAI.NumberTheory.Transcendence LogSch LogFam Geo Cx Cell DiffSpace
variable {K : Type} [Field K] (P : SNC K)

lemma log_restrict_eq {l : (logOmega P).Raw} (h : ∀ t, (logOmega P).RegAt t l) :
    ((logsOpen sections K).app (op P)).f 1 (globalOne P.family.diff h) =
      onOpen P (l := l) (fun {t} _ => h t) := by
  apply CxSh.section_ext
  intro x u
  cases u
  rfl

theorem relative_flag_represent [HodgeComparison] {D : SchFT K} [Smooth D.π]
    [IsProjective D.π] (j : D ⟶ P.U) (σ : K →+* ℂ) (x : (pair j).HD 1)
    (hx : x ∈ (pair j).FD 1 1) :
    ∃ l : (logOmega P).Raw, ∃ h : ∀ t, (logOmega P).RegAt t l,
      pairForm j 1 (onOpen P (l := l) (fun {t} _ => h t)) 0 = x := by
  obtain ⟨l,h,_,e⟩ := log_global_represent P j σ x hx
  exact ⟨l,h,by rw [← log_restrict_eq P h]; exact e⟩

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.relative_flag_represent
