import JSP1045.PinkTower
import OAI.AlgebraicGeometry.ZilberPink.Pink.LinearCharts
import OAI.AlgebraicGeometry.ZilberPink.AG.HolExtend

/-! Checking maps by locally chosen correspondences. -/
noncomputable section
namespace JSP1045.PinkBridge
open Set Topology OAI.AlgebraicGeometry.ZilberPink AG Pink
open OAI.NumberTheory.Transcendence Groups Analytic
open AlgebraicGeometry
variable {D E : Datum} {J : D.Level} {L : E.Level}

theorem hol_datum (f : D.Hom E) (x : D.X) : HolAt f.map x := by
  let m := PointedDomain.mk D x
  let n := PointedDomain.mk E (f.map x)
  let F := f.toPointedDomain (m := m) (n := n) m.pt mem_connectedComponent
  have e := HolIsoAt.subtype_val (p := m.pt) ((D.component_open x).mem_nhds mem_connectedComponent)
  exact (e.regAt_comp_iff (g := f.map)).mp (regAt_subtype_val.comp (F.hol m.pt))

def Charted (P : Pink.Space D J) : Prop :=
  ∀ a x, IsLocalHomeomorphOn (P.proj a) ({x} : Set D.X)

theorem Charted.smooth {P : Pink.Space D J} (u : Charted P) :
    Smooth (model P).π := by
  apply smooth_iff.mpr
  intro z
  obtain ⟨⟨a,x⟩,rfl⟩ := P.quotient.surjective z
  exact (lift_local P a x id (u a x)).1

def Correspondences (N : NeatModels) : Prop :=
  ∀ {D E : Datum} (J : D.Level) (L : E.Level) (nj : DefinedOver.LevelNeat J.val)
    (nl : DefinedOver.LevelNeat L.val) (f : D.Hom E) (r : E.P.af),
    (∀ k ∈ J.val, r⁻¹ * f.φ.af k * r ∈ L.val) →
    ∃ R : ℕ → Set (N D J nj × N E L nl), (∀ i, ZK (R i)) ∧
      (∀ i z, {w | (z,w) ∈ R i}.Countable) ∧
      ∀ a x, ∃ i, ((N D J nj).proj a x,(N E L nl).proj (f.φ.af a * r) (f.map x)) ∈ R i

theorem maps_of_correspondences {N : NeatModels}
    (charts : ∀ D J nj, Charted (N D J nj)) (C : Correspondences N) : NeatMaps N := by
  intro D E J L nj nl f r hf
  let P := N D J nj
  let Q := N E L nl
  let F (a : D.P.af) (x : D.X) := Q.proj (f.φ.af a * r) (f.map x)
  have well (a x b y) (e : P.proj a x = P.proj b y) : F a x = F b y := by
    obtain ⟨g,hg,hk⟩ := (P.proj_eq x y a b).mp e
    refine (Q.proj_eq ..).mpr ⟨f.φ.pts ℚ g,?_,?_⟩
    · rw [← hg,f.equivariant]
      rfl
    · simpa only [mul_inv_rev,f.φ.af_mul,f.φ.af_inv,f.φ.af_diag,mul_assoc] using hf _ hk
  choose lift hl using P.quotient.surjective
  let g := Function.uncurry F ∘ lift
  have eq (a x) : g (P.proj a x) = F a x := well _ _ _ _ (hl (P.proj a x))
  have hol (z) : HolAt g z := by
    obtain ⟨⟨a,x⟩,rfl⟩ := P.quotient.surjective z
    have iso := (lift_local P a x id (charts D J nj a x)).2
    apply (iso.regAt_comp_iff (g := g)).mp
    rw [show g ∘ P.proj a = F a from funext (eq a)]
    have h : HolAt (Q.proj (f.φ.af a * r)) (f.map x) :=
      ((Var.hol_points_symm _).comp (Q.hol _ _)).congr
        (.of_forall fun _ => (points Q).symm_apply_apply _)
    exact h.comp (hol_datum f x)
  obtain ⟨R,hR,hc,h⟩ := C J L nj nl f r hf
  refine ⟨g,morph_of_hol_countable (charts D J nj).smooth hol R hR hc ?_,eq⟩
  intro z
  obtain ⟨⟨a,x⟩,rfl⟩ := P.quotient.surjective z
  change ∃ i, (P.proj a x,g (P.proj a x)) ∈ R i
  rw [eq]
  exact h a x

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.hol_datum
#print axioms JSP1045.PinkBridge.maps_of_correspondences
