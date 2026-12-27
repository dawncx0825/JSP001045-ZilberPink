import JSP1045.PinkPair

/-! A single reference level for each datum suffices. Coordinate targets and
their dimension estimates are fixed throughout the change of level. -/
noncomputable section
namespace JSP1045.PinkBridge
open Set Topology Filter OAI.AlgebraicGeometry.ZilberPink AG Pink
open OAI.NumberTheory.Transcendence Groups Analytic
open _root_.AlgebraicGeometry

structure Reference where
  level (D : Datum) : D.Level
  coords (D : Datum) : Coordinates D (level D)

namespace Reference
variable (B : Reference) {D E : Datum} {J K : D.Level}

def Bound : Prop :=
  ∀ {D E : Datum} (f : D.Hom E) (r : E.P.af) (a : D.P.af) (x : D.X) (d : ℕ),
    HasDim x d → dimZ (range fun u : ↥(connectedComponent x) =>
      ((B.coords D).f (proj D (B.level D) a u.val),
       (B.coords E).f (proj E (B.level E) (f.φ.af a * r) (f.map u.val)))) ≤ d

def Small (J : D.Level) := DefinedOver.LevelNeat J.val ∧ J.val ≤ (B.level D).val

abbrev ModelsBelow := ∀ (D : Datum) (K : D.Level), B.Small K → Pink.Space D K

def Projects (N : B.ModelsBelow) : Prop :=
  ∀ D K nk, ∃ b : N D K nk → (B.coords D).target,
    Morph b ∧ (∀ y, (b ⁻¹' {y}).Finite) ∧ ∀ a x,
    b ((N D K nk).proj a x) = (B.coords D).f (proj D (B.level D) a x)

variable {B} {N : B.ModelsBelow}

def MapsBelow (N : B.ModelsBelow) : Prop :=
  ∀ {D E : Datum} (J : D.Level) (L : E.Level)
    (nj : B.Small J) (nl : B.Small L)
    (f : D.Hom E) (r : E.P.af),
    (∀ k ∈ J.val, r⁻¹ * f.φ.af k * r ∈ L.val) →
    ∃ g : N D J nj → N E L nl, Morph g ∧
      ∀ a x, g ((N D J nj).proj a x) = (N E L nl).proj (f.φ.af a * r) (f.map x)

def CoversBelow (N : B.ModelsBelow) (S : Models) : Prop :=
  ∀ (D : Datum) (K : D.Level), ∃ (J : D.Level) (nj : B.Small J)
    (u : N D J nj → S D K), Morph u ∧
      ∀ a x, u ((N D J nj).proj a x) = (S D K).proj a x

theorem maps_of_bound (H : B.Bound) (R : B.Projects N) : MapsBelow N := by
  have charts : ∀ D J nj, Charted (N D J nj) := fun _ _ nj => charted_neat _ nj.1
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
  obtain ⟨b,mb,fb,eb⟩ := R D J nj
  obtain ⟨c,mc,fc,ec⟩ := R E L nl
  refine ⟨g,?_,eq⟩
  apply Morph.of_morphAt
  intro z
  obtain ⟨⟨a,x⟩,rfl⟩ := P.quotient.surjective z
  let U := connectedComponent (P.proj a x)
  have o : ZO U := zo_connectedComponent _
  refine ⟨U,o,mem_connectedComponent,?_⟩
  have sm := o.openImm_val.smooth (charts D J nj).smooth
  have : ConnectedSpace U := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have ir := zi_univ_of_smooth sm
  apply morph_of_hol_dimZ ir sm (fun t : U => (hol t.val).comp regAt_subtype_val)
  let T := (fun t : U × Q => (b t.1.val,c t.2))
  have mt : Morph T := ((mb.comp morph_val).comp morph_fst).prodMk (mc.comp morph_snd)
  let s := range fun u : U => (u,g u.val)
  have cf (y) (_ : y ∈ T '' s) : (univ ∩ T ⁻¹' {y}).Countable := by
    have k : ((Subtype.val : U → P) ⁻¹' (b ⁻¹' {y.1})).Finite :=
      (fb y.1).preimage Subtype.val_injective.injOn
    refine (k.prod (fc y.2)).countable.mono ?_
    intro u hu
    have e : T u = y := hu.2
    exact ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩
  let z : U := ⟨P.proj a x,mem_connectedComponent⟩
  have dz := (AG.smooth_iff.mp sm z).hasDim ir
  have iso := (lift_local P a x id (charts D J nj a x)).2
  have dx := iso.hasDim_iff.mpr ((o.openImm_val.holIsoAt z).hasDim_iff.mp dz)
  change dimZ s ≤ _
  rw [← mt.dimZ_image_countable zk_univ (subset_univ s) cf]
  refine (dimZ_mono ?_).trans (H f r a x _ dx)
  rintro _ ⟨_,⟨u,rfl⟩,rfl⟩
  have hu : u.val ∈ connectedComponent (P.proj a x) := u.property
  rw [P.component] at hu
  obtain ⟨v,hv,ev⟩ := hu
  refine ⟨⟨v,hv⟩,?_⟩
  change (_,_) = (b u.val,c (g u.val))
  rw [← ev,eq,eb]
  exact Prod.ext rfl (ec _ _).symm

theorem MapsBelow.hecke (H : MapsBelow N) (J L : D.Level)
    (nj : B.Small J) (nl : B.Small L)
    (r : D.P.af) (h : ∀ k ∈ J.val, r⁻¹ * k * r ∈ L.val) :
    ∃ g : N D J nj → N D L nl, Morph g ∧
      ∀ a x, g ((N D J nj).proj a x) = (N D L nl).proj (a * r) x := by
  have hh : ∀ k ∈ J.val, r⁻¹ * D.P.id.af k * r ∈ L.val := by
    simpa only [QGrp.id_af] using h
  obtain ⟨g,mg,eg⟩ := H J L nj nl (Datum.Hom.id D) r hh
  refine ⟨g,mg,?_⟩
  change ∀ a x, g ((N D J nj).proj a x) = (N D L nl).proj (D.P.id.af a * r) x at eg
  simpa only [QGrp.id_af] using eg

/-- An actual shift transported to any compatible model is algebraic. -/
theorem MapsBelow.morph_shift (H : MapsBelow N) {J K : D.Level}
    (nj : B.Small J) (hs : Stable J K) (k : K.val)
    (e : Double D J ≃ₜ N D J nj)
    (he : ∀ a x, e (proj D J a x) = (N D J nj).proj a x) :
    Morph (fun z => e (shift hs k (e.symm z))) := by
  obtain ⟨g,mg,eg⟩ := H.hecke J J nj nj k.val (hs k)
  apply mg.congr
  intro z
  obtain ⟨⟨a,x⟩,rfl⟩ := (N D J nj).quotient.surjective z
  change g ((N D J nj).proj a x) = e (shift hs k (e.symm ((N D J nj).proj a x)))
  rw [eg, ← he a x, e.symm_apply_apply]
  exact (he (a * k.val) x).symm

theorem MapsBelow.shift_on_model (H : MapsBelow N) {J K : D.Level}
    (nj : B.Small J) (hs : Stable J K) (k : K.val) :
    Morph (fun z => spaceHomeo (N D J nj) (shift hs k ((spaceHomeo (N D J nj)).symm z))) :=
  H.morph_shift nj hs k _ (spaceHomeo_proj _)

def actionBelow (H : MapsBelow N) (nj : B.Small J) (hs : Stable J K) :
    OrbitAction K.val (N D J nj) :=
  let e := spaceHomeo (N D J nj)
  let f (t : Double D J → Double D J) := fun z => e (t (e.symm z))
  { t := fun k => f (shift hs k)
    one := by funext z; simp only [f,shift_one,id_eq,Homeomorph.apply_symm_apply]
    mul := by
      intro k l
      funext z
      simp only [f, Function.comp_apply,Homeomorph.symm_apply_apply,← shift_mul hs k l]
    fin := by
      rw [show (fun k => f (shift hs k)) = f ∘ shift hs from rfl,range_comp]
      exact (finite_shifts hs).image f
    alg := H.shift_on_model nj hs }

theorem MapsBelow.full_one (H : MapsBelow N)
    (K : D.Level) :
    ∃ (R : Realization D K) (J : D.Level) (nj : B.Small J)
      (q : N D J nj → R.carrier), Morph q ∧
        ∀ a x, q ((N D J nj).proj a x) = R.e (proj D K a x) := by
  obtain ⟨J,n,h,k,hs⟩ := shrink_normal K (B.level D)
  have nj : B.Small J := ⟨n,k⟩
  let P := N D J nj
  let A := actionBelow H nj hs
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
  have sh : SheafAgreement (D := D) p := (charted_neat P n).orbit_sheaf A pr sur nor ker
  exact ⟨⟨Y,nor,qp,e,sh⟩,J,nj,q,pr.morph,fun _ _ => rfl⟩

variable {S : Models}

/-- Cut both neat covering levels back to a common neat source. Chevalley's
theorem applies to the image even without any compatibility at the final levels. -/
theorem MapsBelow.image (H : MapsBelow N) (C : CoversBelow N S) (K : D.Level) (L : E.Level)
    (f : D.Hom E) (r : E.P.af) :
    ZK (relation (S D K) fun a x => (S E L).proj (f.φ.af a * r) (f.map x)) := by
  obtain ⟨B₀,nb,u,mu,eu⟩ := C D K
  obtain ⟨A,na,v,mv,ev⟩ := C E L
  let T : E.Level := ⟨_,A.property.conj r⁻¹⟩
  let P : D.Level := B₀.cut f.φ T
  obtain ⟨J,n,hc⟩ := QGrp.exists_small_neat P.nhds
  have nj : B.Small J := ⟨n,fun _ hk => nb.2 (hc hk).1⟩
  have hb : ∀ k ∈ J.val, (1 : D.P.af)⁻¹ * k * 1 ∈ B₀.val := by
    intro k hk
    simpa only [inv_one, one_mul, mul_one] using (show k ∈ B₀.val from (hc hk).1)
  have ha (k) (hk : k ∈ J.val) : r⁻¹ * f.φ.af k * r ∈ A.val := by
    have t := (hc hk).2
    change r⁻¹ * f.φ.af k * r⁻¹⁻¹ ∈ A.val at t
    rwa [inv_inv] at t
  obtain ⟨l,ml,el⟩ := H.hecke J B₀ nj nb 1 hb
  obtain ⟨m,mm,em⟩ := H J A nj na f r ha
  have he (a x) : (u (l ((N D J nj).proj a x)), v (m ((N D J nj).proj a x))) =
      ((S D K).proj a x, (S E L).proj (f.φ.af a * r) (f.map x)) := by
    rw [el, mul_one, eu, em, ev]
  have eq : relation (S D K) (fun a x => (S E L).proj (f.φ.af a * r) (f.map x)) =
      (fun z => (u (l z), v (m z))) '' univ := by
    apply Set.Subset.antisymm
    · rintro _ ⟨⟨a,x⟩,rfl⟩
      exact ⟨(N D J nj).proj a x, trivial, he a x⟩
    · rintro _ ⟨z,_,rfl⟩
      obtain ⟨⟨a,x⟩,rfl⟩ := (N D J nj).quotient.surjective z
      exact ⟨(a,x), (he a x).symm⟩
  rw [eq]
  exact zk_univ.image ((mu.comp ml).prodMk (mv.comp mm))

theorem graphs_below (H : MapsBelow N) (C : CoversBelow N S) : Graphs S where
  hecke D K L r _ := by
    have h := H.image C K L (Datum.Hom.id D) r
    change ZK (relation (S D K) fun a x => (S D L).proj (D.P.id.af a * r) x) at h
    simpa only [QGrp.id_af] using h
  map f K L _ := by
    simpa only [mul_one] using H.image C K L f 1

theorem extend (H : B.Bound) (R : B.Projects N) :
    ∃ F : Family, CoversBelow N (spaces F) ∧ Graphs (spaces F) := by
  have h : MapsBelow N := maps_of_bound H R
  choose F J nj q mq eq using fun (D : Datum) (K : D.Level) => h.full_one K
  have cov : CoversBelow N (spaces F) := fun D K => ⟨J D K,nj D K,q D K,mq D K,eq D K⟩
  exact ⟨F,cov,graphs_below h cov⟩

end Reference
end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.Reference.extend
