import JSP1045.PinkCoverModel
import OAI.AlgebraicGeometry.ZilberPink.AG.FiberUpper
import OAI.AlgebraicGeometry.ZilberPink.AG.HolExtend

/-! Algebraicity of all maps from a bound on the dimension of paired coordinates.
Only the analytic image of each connected domain enters this bound. -/
noncomputable section
namespace JSP1045.PinkBridge
open Set Topology Filter OAI.AlgebraicGeometry.ZilberPink AG Pink
open OAI.NumberTheory.Transcendence Groups Analytic
open _root_.AlgebraicGeometry

def PairBound (A : Data) : Prop :=
  ∀ {D E : Datum} (J : D.Level) (L : E.Level) (nj : DefinedOver.LevelNeat J.val)
    (nl : DefinedOver.LevelNeat L.val) (f : D.Hom E) (r : E.P.af),
    (∀ k ∈ J.val, r⁻¹ * f.φ.af k * r ∈ L.val) →
    ∀ (a : D.P.af) (x : D.X) (d : ℕ), HasDim x d →
      dimZ (range fun u : ↥(connectedComponent x) =>
        ((A D J nj).f (proj D J a u.val),
        (A E L nl).f (proj E L (f.φ.af a * r) (f.map u.val)))) ≤ d

theorem maps_of_pair_bound {A : Data} {N : NeatModels} (H : PairBound A)
    (R : ∀ D K nk, Represents (A D K nk) (N D K nk)) : NeatMaps N := by
  have charts : ∀ D J nj, Charted (N D J nj) := fun _ _ nj => charted_neat _ nj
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
  refine (dimZ_mono ?_).trans (H J L nj nl f r hf a x _ dx)
  rintro _ ⟨_,⟨u,rfl⟩,rfl⟩
  have hu : u.val ∈ connectedComponent (P.proj a x) := u.property
  rw [P.component] at hu
  obtain ⟨v,hv,ev⟩ := hu
  refine ⟨⟨v,hv⟩,?_⟩
  change (_,_) = (b u.val,c (g u.val))
  rw [← ev,eq,eb]
  exact Prod.ext rfl (ec _ _).symm

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.maps_of_pair_bound
