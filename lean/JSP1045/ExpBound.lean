import JSP1045.SumHull
import JSP1045.AnalyticBound
import OAI.NumberTheory.Transcendence.MixedTate.AV.XConnectivity
import OAI.NumberTheory.Transcendence.MixedTate.AV.XExponential
import OAI.NumberTheory.Transcendence.Geo.An.Connectivity

noncomputable section
namespace JSP1045
open AlgebraicGeometry Set Module Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG

theorem expTheory : AGp.ExpTheory :=
  @AGp.ExpTheory.assemblyStep (@AGp.FibreConnectivity.assemblyStep Analytic.Connectivity.assemblyStep)

attribute [local instance] expTheory
variable {G : AGp (Sp ℂ)} (d : G.SemiData)

abbrev LieG (G : AGp (Sp ℂ)) := G.Lie (Sp.pt (.id ℂ))
def expG : LieG G →+ Points d := G.exp (Sp.pt (.id ℂ))

theorem sums_zk (H : AddSubgroup (Points d)) {A : Set (Points d)}
    (h : ZK (H : Set (Points d))) (a : ZK A) (n : ℕ) : ZK (sums d H A n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact (ih.prod a).image (add_morph d)

theorem dim_le_exp {S : Set (Points d)} (hi : ZI S) (hc : ZK S)
    (D : Submodule ℂ (LieG G)) (he : ∀ x ∈ S, ∃ v ∈ D, expG d v = x) :
    dimZ S ≤ finrank ℂ D := by
  let : Plots D := Plots.ofComplex D
  let : IsHolModel D := isHolModel_ofComplex _
  refine dim_le_cover hi hc (fun _ : Unit => fun v : D => expG d v) ?_ ?_
  · intro i v
    have ha : HolAt D.subtypeL v := holAt_iff.mpr (D.subtypeL.analyticAt v)
    exact (AGp.regAt_exp (G := G) (k := .hol) (s := Sp.pt (.id ℂ)) (v : LieG G)).comp ha
  · intro x hx
    obtain ⟨v,hv,h⟩ := he x hx
    exact ⟨(),⟨v,hv⟩,h⟩

theorem sums_in_exp (H : AddSubgroup (Points d)) {A : Set (Points d)}
    (D : Submodule ℂ (LieG G)) (hh : ∀ x ∈ H, ∃ v ∈ D, expG d v = x)
    (hA : ∀ x ∈ A, ∃ v ∈ D, expG d v = x) (n : ℕ) :
    ∀ x ∈ sums d H A n, ∃ v ∈ D, expG d v = x := by
  induction n with
  | zero => exact hh
  | succ n ih =>
    rintro _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    obtain ⟨v,hv,rfl⟩ := ih x hx
    obtain ⟨w,hw,rfl⟩ := hA y hy
    exact ⟨_,D.add_mem hv hw,map_add (expG d) v w⟩

theorem finrank_preimage_le {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (L : Submodule ℂ V) (B : Submodule ℂ (V ⧸ L)) :
    finrank ℂ (B.comap L.mkQ) ≤ finrank ℂ B + finrank ℂ L := by
  let f := L.mkQ.domRestrict (B.comap L.mkQ)
  rw [← f.finrank_range_add_finrank_ker]
  refine Nat.add_le_add (Submodule.finrank_mono ?_) ?_
  · rintro _ ⟨x,rfl⟩
    exact x.property
  · let i : f.ker →ₗ[ℂ] L := ((B.comap L.mkQ).subtype.comp f.ker.subtype).codRestrict L
      (fun x => (Submodule.Quotient.mk_eq_zero L).mp (LinearMap.mem_ker.mp x.property))
    exact LinearMap.finrank_le_finrank_of_injective (f := i)
      (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : L => (z : V)) h)))

/-- A logarithm can be chosen separately at each point, with arbitrary branching. -/
theorem cosetDim_le_log_span (H : AddSubgroup (Points d)) {U : Set (Points d)}
    (hu : ZI U) (cu : ZK U) (hc : ZC (H : Set (Points d)))
    (hk : @IsConnected _ (zar (Points d)) (H : Set (Points d)))
    {t : Points d} (ht : ∃ n : ℕ, 0 < n ∧ n • t = 0)
    (L : Submodule ℂ (LieG G)) (hh : ∀ x ∈ H, ∃ v ∈ L, expG d v = x)
    {ι : Type} (u : ι → LieG G) (cover : ∀ x ∈ U, ∃ i, expG d (u i) = x)
    (w : ι) (hw : expG d (u w) ∈ U)
    (ha : expG d (u w) ∈ (fun x => x + t) '' (H : Set (Points d))) :
    cosetDim d U ≤ finrank ℂ (Submodule.span ℂ (range fun i => L.mkQ (u i - u w))) +
      finrank ℂ L := by
  let B := Submodule.span ℂ (range fun i => L.mkQ (u i - u w))
  let D := B.comap L.mkQ
  have base : L ≤ D := fun v hv => by
    change L.mkQ v ∈ B
    rw [show L.mkQ v = 0 from (Submodule.Quotient.mk_eq_zero L).mpr hv]
    exact B.zero_mem
  refine (cosetDim_le_sum d H hu hc hk ht hw ha).trans (le_trans ?_ (finrank_preimage_le L B))
  refine dim_le_exp d (sums_irreducible d H (connected_subgroup_zi d H hc hk)
    (hu.image (translate_morph d _)) _) (sums_zk d H hc.zk (cu.image (translate_morph d _)) _) D
    (sums_in_exp d H D ?_ ?_ _)
  · intro x hx
    obtain ⟨v,hv,h⟩ := hh _ hx
    exact ⟨v,base hv,h⟩
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨i,rfl⟩ := cover x hx
    exact ⟨u i - u w,show L.mkQ (u i - u w) ∈ B from Submodule.subset_span ⟨i,rfl⟩,
      by rw [map_sub, sub_eq_add_neg]⟩

end JSP1045
