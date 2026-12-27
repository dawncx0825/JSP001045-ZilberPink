import JSP1045.PinkLift
import JSP1045.PinkStalkSurj
import JSP1045.PinkAnalyticInject

/-! Construct arbitrary levels and all functorial maps from neat levels. -/
noncomputable section
namespace JSP1045.PinkBridge
open Set Topology OAI.AlgebraicGeometry.ZilberPink AG Pink
open OAI.NumberTheory.Transcendence Groups Analytic

variable {D : Datum} {N : NeatModels}

theorem NeatMaps.extend_one (H : NeatMaps N) (K : D.Level) :
    ∃ (P : Pink.Space D K) (J : D.Level) (nj : DefinedOver.LevelNeat J.val)
      (q : N D J nj → P), Morph q ∧ ∀ a x, q ((N D J nj).proj a x) = P.proj a x := by
  obtain ⟨J,nj,h,_,hs⟩ := shrink_normal K K
  let F := N D J nj
  let A := modelAction H nj hs
  obtain ⟨Y,v,q,nor,qp,pr,sur,ker⟩ := normal_orbit A F.normal F.qp
  let p (a : D.P.af) := q ∘ F.proj a
  have quot : IsQuotientMap (Function.uncurry p) :=
    (pr.isProperMap.isClosedMap.isQuotientMap pr.morph.continuous sur).comp F.quotient
  have eq (x y : D.X) (a b : D.P.af) :
      p a x = p b y ↔ ∃ g : D.P.pts ℚ, D.rationalLift g • x = y ∧
        b⁻¹ * D.P.diag g * a ∈ K.val := by
    apply Iff.trans (ker (F.proj a x) (F.proj b y))
    rw [← proj_eq K x y a b]
    change _ ↔ forgetLevel h (proj D J a x) = forgetLevel h (proj D J b y)
    rw [orbit_iff h hs]
    apply exists_congr
    intro k
    let e := spaceHomeo F
    change e (shift hs k (e.symm (e (proj D J b y)))) = e (proj D J a x) ↔ _
    rw [Homeomorph.symm_apply_apply,e.injective.eq_iff]
  have hol (a x) : HolAt (points Y ∘ p a) x := by
    have hf : HolAt (F.proj a) x := ((Var.hol_points_symm _).comp (F.hol a x)).congr
      (.of_forall fun _ => (points F).symm_apply_apply _)
    exact (Var.hol_points _).comp ((pr.morph.holAt _).comp hf)
  have stalk (a x) (h : IsLocalHomeomorphOn (p a) ({x} : Set D.X)) :
      Function.Bijective ((HolOs.pull _ (hol a x)).comp ((model Y).π.anHolOs _)) := by
    obtain ⟨sm,iso⟩ := lift_local F a x q h
    obtain ⟨d,hd,le⟩ := lift_dimension pr sur F.normal (A.fibres ker) _ sm
    exact normal_stalk nor (iso.hasDim_iff.mpr hd) (hol a x) h le
      (A.stalk_surj pr sur nor F.qp ker (F.proj a) sm iso (hol a x) h)
  exact ⟨⟨Y,nor,qp,p,quot,eq,hol,stalk⟩,J,nj,q,pr.morph,fun _ _ => rfl⟩

theorem NeatMaps.extend (H : NeatMaps N) : ∃ S : Models, Covers N S ∧ Graphs S := by
  choose S J nj q mq eq using fun (D : Datum) (K : D.Level) => H.extend_one K
  have cov : Covers N S := fun D K => ⟨J D K,nj D K,q D K,mq D K,eq D K⟩
  exact ⟨S,cov,graphs_of_neat H cov⟩

theorem system_from_neat (H : NeatMaps N) : ∃ s : Pink.System, Covers N s.S := by
  obtain ⟨S,c,g⟩ := H.extend
  exact ⟨assemble g,c⟩

theorem finite_from_neat (proved : Statement.Mixed) (H : NeatMaps N) :
    ∃ S : Models, Covers N S ∧ Graphs S ∧
    ∀ (D : Datum) (K : D.Level) {X : Type} [Var X] (i : X → S D K),
      Imm i → ZC (range i) → ZO (range i) →
      Statement.Conclusion X (fun T => ∃ (E : Datum) (f : E.Hom D), f.Emb ∧
        ∃ r : D.P.af, AG.Comp {z | ∃ a x, (∃ b y, (S D K).proj (f.φ.af b * 1) (f.map y) =
          (S D K).proj a x) ∧ (S D K).proj (a*r) x = z} (i '' T)) := by
  obtain ⟨S,c,g⟩ := H.extend
  refine ⟨S,c,g,?_⟩
  intro D K X v i hi hc ho
  exact proved _ _ ⟨assemble g,D,K,i,hi,hc,ho,fun _ => Iff.rfl⟩

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.NeatMaps.extend_one
#print axioms JSP1045.PinkBridge.system_from_neat
#print axioms JSP1045.PinkBridge.finite_from_neat
