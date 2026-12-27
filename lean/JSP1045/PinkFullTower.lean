import JSP1045.PinkAlgebraicJets
import JSP1045.PinkMapTest

/-! Full agreement of the analytic sheaf at every level, including
points where the map from a neat level is ramified. -/
noncomputable section
namespace JSP1045.PinkBridge
open Set Topology Filter OAI.AlgebraicGeometry.ZilberPink AG Pink
open OAI.NumberTheory.Transcendence Groups Analytic
open _root_.AlgebraicGeometry

variable {D : Datum} {J : D.Level} {N : NeatModels}

/-- Orbit descent detects all germs, even with nontrivial stabilizers. -/
theorem Charted.orbit_sheaf {P : Pink.Space D J} (C : Charted P)
    {G Y : Type} [Group G] [Var Y] (A : OrbitAction G P)
    {q : P → Y} (hq : ProperMorph q) (sur : Function.Surjective q) (hn : NormalVar Y)
    (ker : ∀ a b, q a = q b ↔ ∃ k, A.t k b = a) :
    SheafAgreement (D := D) (fun a => q ∘ P.proj a) := by
  have sm := C.smooth
  have fin (y : Y) : (q ⁻¹' {y}).Finite := by
    obtain ⟨u,rfl⟩ := sur y
    refine (A.fin.image (fun t => t u)).subset ?_
    intro z hz
    obtain ⟨k,hk⟩ := (ker z u).mp hz
    exact ⟨A.t k, mem_range_self _, hk⟩
  constructor
  · intro y
    obtain ⟨z,rfl⟩ := (points Y).surjective y
    exact anHolOs_injective_of_finite hq sur fin hn z (fun x _ => smoothPt x)
  · intro y f
    constructor
    · rintro ⟨r,hr⟩
      have hf : HolAt f y := (HolOs.holAt_rep _).congr hr
      filter_upwards [hf.eventually] with z hz a x e
      have ht : HolAt (points Y ∘ (q ∘ P.proj a)) x :=
        (Var.hol_points _).comp ((hq.morph.holAt _).comp (lift_local P a x id (C a x)).2.holAt)
      have hfz : HolAt f ((points Y ∘ (q ∘ P.proj a)) x) := by
        change HolAt f (points Y ((q ∘ P.proj a) x))
        rwa [e]
      exact hfz.comp ht
    · intro hf
      obtain ⟨z,rfl⟩ := (points Y).surjective y
      obtain ⟨u,rfl⟩ := sur z
      obtain ⟨⟨a,x⟩,rfl⟩ := P.quotient.surjective u
      obtain ⟨hsm,iso⟩ := lift_local P a x id (C a x)
      apply (A.analytic_iff hq sur hn P.qp ker (P.proj a x) hsm f).mpr
      exact (iso.regAt_comp_iff (g := f ∘ (points Y ∘ q))).mp (hf.self_of_nhds a x rfl)

/-- Construct one level with its quotient projection from a neat model. -/
theorem NeatMaps.full_one (H : NeatMaps N) (C : ∀ D J nj, Charted (N D J nj))
    (K : D.Level) :
    ∃ (R : Realization D K) (J : D.Level) (nj : DefinedOver.LevelNeat J.val)
      (q : N D J nj → R.carrier), Morph q ∧
        ∀ a x, q ((N D J nj).proj a x) = R.e (proj D K a x) := by
  obtain ⟨J,nj,h,_,hs⟩ := shrink_normal K K
  let P := N D J nj
  let A := modelAction H nj hs
  obtain ⟨Y,v,q,nor,qp,pr,sur,ker⟩ := normal_orbit A P.normal P.qp
  let p (a : D.P.af) := q ∘ P.proj a
  have quot : IsQuotientMap (Function.uncurry p) :=
    (pr.isProperMap.isClosedMap.isQuotientMap pr.morph.continuous sur).comp P.quotient
  have eq (x y : D.X) (a b : D.P.af) :
      p a x = p b y ↔ proj D K a x = proj D K b y := by
    apply Iff.trans (ker (P.proj a x) (P.proj b y))
    change _ ↔ forgetLevel h (proj D J a x) = forgetLevel h (proj D J b y)
    rw [orbit_iff h hs]
    apply exists_congr
    intro k
    let e := spaceHomeo P
    change e (shift hs k (e.symm (e (proj D J b y)))) = e (proj D J a x) ↔ _
    rw [Homeomorph.symm_apply_apply,e.injective.eq_iff]
  let f : Double D K → Y := Quotient.lift (Function.uncurry p) (by
    rintro ⟨a,x⟩ ⟨b,y⟩ r
    exact (eq x y a b).mpr (Quotient.sound r))
  have hf : IsQuotientMap f := IsQuotientMap.of_comp_isQuotientMap (quotient D K) quot
  have hi : Function.Injective f := by
    intro z w
    obtain ⟨⟨a,x⟩,rfl⟩ := (quotient D K).surjective z
    obtain ⟨⟨b,y⟩,rfl⟩ := (quotient D K).surjective w
    exact (eq x y a b).mp
  let e := (isHomeomorph_iff_isQuotientMap_injective.mpr ⟨hf,hi⟩).homeomorph f
  have sh : SheafAgreement (D := D) p := (C D J nj).orbit_sheaf A pr sur nor ker
  exact ⟨⟨Y,nor,qp,e,sh⟩,J,nj,q,pr.morph,fun _ _ => rfl⟩

theorem NeatMaps.full_tower (H : NeatMaps N) (C : ∀ D J nj, Charted (N D J nj)) :
    ∃ R : Family, Covers N (spaces R) ∧ Graphs (spaces R) := by
  choose R J nj q mq eq using fun (D : Datum) (K : D.Level) => H.full_one C K
  have cov : Covers N (spaces R) := fun D K => ⟨J D K,nj D K,q D K,mq D K,eq D K⟩
  exact ⟨R,cov,graphs_of_neat H cov⟩

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.Charted.orbit_sheaf
#print axioms JSP1045.PinkBridge.NeatMaps.full_tower
