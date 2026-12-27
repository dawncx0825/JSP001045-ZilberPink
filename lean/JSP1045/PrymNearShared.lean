import JSP1045.PrymNearUnique

/-! The full specialization is unchanged when replacing the selected
set of nodes by an arbitrary other subset. -/
noncomputable section
namespace JSP1045.Prym.Near
open Set Function Filter Topology
open OAI.NumberTheory.Transcendence Betti MumfordTate.M

variable {X : Type} [TopologicalSpace X] [T2Space X] {p : C(X,ℂ)}
    {d e : C(X,X)} {D E N M : Set X} {V W : Set ℂ}

lemma Nodal.unique_full (h : Nodal p N) (v : V ∈ 𝓝 (0 : ℂ)) (w : W ∈ 𝓝 (0 : ℂ)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ S R : H p 0 →ₗ[ℚ] H p ε,
      Specializes p V ε S → Specializes p W ε R → S = R := by
  obtain ⟨U,u,t⟩ := h.admits
  obtain ⟨J,j,cl,sub⟩ := exists_mem_nhds_isClosed_subset (inter_mem (inter_mem v w) u)
  filter_upwards [t J (fun _ a => (sub a).2) j cl] with ε a
  obtain ⟨_,b⟩ := a
  intro S R hs hr
  have f := hs.shrink b (fun _ a => (sub a).1.1)
  have g := hr.shrink b (fun _ a => (sub a).1.2)
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := f.all x
  rw [f.factor,g.factor]

theorem Corners.shared (A : Corners p d D N) (B : Corners p e E M)
    (h : Nodal p N) (v : V ∈ 𝓝 (0 : ℂ)) (w : W ∈ 𝓝 (0 : ℂ)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (L : A.Comparison V ε) (R : B.Comparison W ε), L.S = R.S := by
  filter_upwards [h.unique_full v w] with ε eq
  exact fun L R => eq L.S R.S L.spec R.spec

end JSP1045.Prym.Near
#print axioms JSP1045.Prym.Near.Corners.shared
