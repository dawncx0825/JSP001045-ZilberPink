import JSP1045.AdeleCompact
import JSP1045.AdeleInvariantCorrection
import JSP1045.AdeleLattice

/-! Compact adelic representatives for every rational reductive linear group. -/
noncomputable section
namespace JSP1045.Adelic
open Set Matrix Filter OAI.AlgebraicGeometry.ZilberPink.Pink
open OAI.NumberTheory.Transcendence Groups Modularity ClassNumber

theorem reductive_reps (G : QGrp) (hr : Reductive G.sub) : CompactReps G := by
  have := assemblyStepChevalley
  obtain ⟨P⟩ := exists_orbitPresentation G.closed G.rational hr
  obtain ⟨C,hc,red⟩ := reduce G.n
  apply compact_of_escape
  intro a U
  choose q d intq bd using fun i => red (a i).val
  let c := GeneralLinearGroup.map (n := G.n) (algebraMap ℚ ℂ)
  let t := GeneralLinearGroup.map (n := G.n) Af.rat
  have b : Reduced (fun i => c (q i)) d := ⟨C,hc,bd⟩
  have disc {w : Weight G.n} {f : GL G.n ℂ → ℂ}
      (hf : IsHomogeneousInvariant G.sub w f) : LocFinite (fun i => f (c (q i))) := by
    intro R
    obtain ⟨S,s,h⟩ := invariant_finite (G := G) hf R
    exact ⟨S,s,fun i => h _ _ (intq i)⟩
  obtain ⟨h,v,hv⟩ := b.corrected U P disc
  obtain ⟨T,ht,tc⟩ := correction_compact (G := G) P h
  choose u eu hu using fun i => tc (q i) (a i) (intq i)
  let m (x : GL G.n Af × GL G.n Af) := x.1 * x.2
  have cm : Continuous m := continuous_fst.mul continuous_snd
  have co := (ht.prod (glLevel_isCO (n := G.n)).isCompact).image cm
  refine compact_of_constant P U a (fun i => u i * q i) _ co ?_ v ?_
  · intro i
    exact ⟨(t (u i),t (q i) * (a i).val),⟨hu i,intq i⟩,by
      change t (u i) * (t (q i) * (a i).val) = t (u i * q i) * (a i).val
      rw [map_mul,mul_assoc]⟩
  · filter_upwards [hv] with i hi
    rw [map_mul,eu]
    exact hi

end JSP1045.Adelic
#print axioms JSP1045.Adelic.reductive_reps
