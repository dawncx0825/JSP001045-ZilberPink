import JSP1045.MovingPlane
import JSP1045.VelocityGlobal

/-! Constancy of the projected logarithmic Gauss map along a dense analytic
motion forces constancy of its image on an open patch. -/
noncomputable section
namespace JSP1045
open AlgebraicGeometry Set Filter Topology Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG

variable {G : AGp (Sp ℂ)} (d : G.SemiData)
variable {X ι : Type} [Var X] [Fintype ι] {z : X → ι → ℂ} {j : X → Points d}
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
variable (P : LieG G →ₗ[ℂ] F)
variable {E : Type} [TopologicalSpace E] {t : E} {p : E → X} {u : E → LieG G}

theorem log_plane_on_motion (hj : Morph j) (hz : EtaleCoord z (p t))
    (hp : ContinuousAt p t) (hu : ContinuousAt u t)
    (he : ∀ᶠ y in 𝓝 t, expG d (u y) = j (p y))
    (hflat : ∀ᶠ y in 𝓝 t, P (u y) = P (u t))
    (hr : ∀ᶠ x in 𝓝 (p t), finrank ℂ (plane d P j z x).range =
      finrank ℂ (plane d P j z (p t)).range) :
    ∀ᶠ y in 𝓝 t, (plane d P j z (p y)).range = (plane d P j z (p t)).range := by
  have ht : Tendsto (fun y => u y - u t) (𝓝 t) (𝓝 0) := by
    simpa only [sub_self] using hu.tendsto.sub_const (u t)
  obtain ⟨ha,hg⟩ := local_log d hj (p t)
  have h := plane_constant d P hz.holIsoAt ha hg hr
  have hl (y) (h1 : expG d (u y) = j (p y))
      (h2 : logZero d (expG d (u y - u t)) = u y - u t) :
      logZero d (difference d j (p y,p t)) = u y - u t := by
    rw [map_sub,h1,he.self_of_nhds,sub_eq_add_neg] at h2
    exact h2
  have h0 := hl t he.self_of_nhds (by simpa only [sub_self] using (logZero_exp d).self_of_nhds)
  filter_upwards [hp.tendsto.eventually h,he,hflat,ht.eventually (logZero_exp d)] with y hy h1 h2 h3
  apply hy
  rw [hl y h1 h3,h0,map_sub,h2,sub_self,sub_self,map_zero]

theorem gauss_motion [ConnectedSpace X] (sm : Smooth (model X).π)
    (hj : Morph j) (hz : ∀ x, EtaleCoord z x)
    {U : Set E} (hu : IsOpen U) (hne : U.Nonempty)
    (hp : ∀ t ∈ U, ContinuousAt p t) (ha : ∀ t ∈ U, ContinuousAt u t)
    (he : ∀ t ∈ U, expG d (u t) = j (p t))
    (hflat : ∀ t ∈ U, ∀ y ∈ U, P (u y) = P (u t))
    (hd : ∀ t ∈ U, ∀ V ∈ 𝓝 t, zcl (p '' V) = univ) :
    ∃ t ∈ U, ∀ x y : X, ∃ v, P v ∈ (plane d P j z (p t)).range ∧ expG d v = j y - j x := by
  let A := plane d P j z
  let r := fun x => finrank ℂ (A x).range
  have hreg := plane_regular d P sm hj hz
  have bb : BddAbove ((r ∘ p) '' U) := by
    refine ⟨finrank ℂ F,?_⟩
    rintro _ ⟨s,hs,rfl⟩
    exact Submodule.finrank_le _
  obtain ⟨t,ht,hm⟩ := Nat.sSup_mem (hne.image (r ∘ p)) bb
  have upper (x) : r x ≤ r (p t) := by
    refine finrank_range_le_zcl A hreg (S := p '' U) ?_ ?_
    · rintro _ ⟨y,hy,rfl⟩
      exact (le_csSup bb (mem_image_of_mem (r ∘ p) hy)).trans hm.ge
    · rw [hd t ht _ (hu.mem_nhds ht)]; trivial
  have hlow : ∀ᶠ x in 𝓝 (p t), r (p t) ≤ r x := (zo_finrank_range_ge A hreg (r (p t))).isOpen.mem_nhds
    (show r (p t) ≤ r (p t) from le_rfl)
  have hr : ∀ᶠ x in 𝓝 (p t), r x = r (p t) :=
    Filter.Eventually.mono hlow fun x hx => (upper x).antisymm hx
  have m := log_plane_on_motion d P hj (hz (p t)) (hp t ht) (ha t ht)
    (Filter.Eventually.mono (hu.mem_nhds ht) he)
    (Filter.Eventually.mono (hu.mem_nhds ht) (hflat t ht)) hr
  let V := {y | (A (p y)).range = (A (p t)).range}
  have incl (x) : (A x).range ≤ (A (p t)).range := by
    refine range_le_zcl A hreg (S := p '' V) ?_ ?_
    · rintro _ ⟨y,hy,rfl⟩
      exact le_of_eq hy
    · rw [hd t ht V m]; trivial
  let D := (A (p t)).range.comap P
  have sub (x v) : velocity d j z x v ∈ D := incl x ⟨v,rfl⟩
  exact ⟨t,ht,exp_sub_of_velocity d hj hz D sub⟩

end JSP1045
