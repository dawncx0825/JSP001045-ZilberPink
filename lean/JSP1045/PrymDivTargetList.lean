import JSP1045.PrymDivColumnSelect
import JSP1045.MarkWeightCoordinates
import JSP1045.PrymDivWritten
import JSP1045.PrymNearOpenMark
import JSP1045.PrymNodeFrame

/-! Coordinates of target columns. A finite family over the
coefficient field spanning a filtration step works for every
embedding, with the Betti frame determined by that embedding. -/
noncomputable section
set_option maxHeartbeats 190000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Matrix Function Module Set
open OAI.NumberTheory.Transcendence Cell PeriodBounds GeometricFamilies MarkedSystems Geo Groups
open JSP1045.BettiFrame.Family

variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n]
    {X : Cell (SchFT H.A)} {K : Type} [Field K] {Y : Cell (SchFT K)}
    {Q : Panel 2 H n} {m : Marking H n X 1}
    {d : Basis n H.A (X.HN 1)}
    {φ : H.A →+* K} {f : Cell.Along Y X (Sp.map φ)}

def ReadsTarget (f : Cell.Along Y X (Sp.map φ)) (m : Marking H n X 1)
    (Q : Panel 2 H n) (z : Y.HD 1) (v : n → K) : Prop :=
  ∀ (s : H.Mark) (t : K →+* ℂ) (e : (Sp.map φ).pt (Sp.pt t) = H.seat (H.loc s)),
    f.pullB ℂ 1 e (betti (m.b s) ((Q.P s).val *ᵥ (t ∘ v))) = Y.period t 1 z

theorem target_pass [Mixed] [LogFam.EvalFacts] (hf : f.IsCart) (h : Compatible X)
    (fr : m.DefinesPeriodFrame d Q) (t₀ : K →+* ℂ) (sm : ∀ i, Smooth (Y.X i).π)
    (z : Y.HD 1) : ∃ v : n → K, ReadsTarget f m Q z v := by
  obtain ⟨a,rfl⟩ := (Y.fromN_bijective t₀ sm 1).surjective z
  obtain ⟨v,hv⟩ := measure_exists hf h d a
  refine ⟨v,fun s t e => ?_⟩
  rw [← periodN_field]
  exact hv (H.loc s).toRingHom t e (m.b s) (Q.P s) (fr.period s)

lemma target_span [Geo.Comparison] (hf : f.IsCart)
    {I : Type} {z : I → Y.HD 1} {v : I → n → K}
    (read : ∀ i, ReadsTarget f m Q (z i) (v i))
    (s : H.Mark) (t : K →+* ℂ) (e : (Sp.map φ).pt (Sp.pt t) = H.seat (H.loc s)) :
    ((Submodule.span K (range z)).spanMap (Y.period t 1)).comap
      ((f.pullB ℂ 1 e).comp (betti (m.b s))) =
      Submodule.span ℂ (range (fun i => (Q.P s).val *ᵥ (t ∘ v i))) := by
  let d := (f.pullB ℂ 1 e).comp (betti (m.b s))
  let w := fun i => (Q.P s).val *ᵥ (t ∘ v i)
  have inj : Injective d := (hf.bijective_pullB ℂ 1 e).injective.comp
    (betti_bijective (m.b s)).injective
  have eq : Y.period t 1 ∘ z = d ∘ w := funext fun i => (read i s t e).symm
  rw [Submodule.spanMap_span_range,eq,← Submodule.spanMap_span_range,
    Submodule.spanMap_eq_map]
  rw [Submodule.comap_map_eq_of_injective inj]

theorem target_full [Geo.Comparison] (hf : f.IsCart)
    {I : Type} {z : I → Y.HD 1} {v : I → n → K}
    (span : Submodule.span K (range z) = ⊤)
    (read : ∀ i, ReadsTarget f m Q (z i) (v i))
    (s : H.Mark) (t : K →+* ℂ) (e : (Sp.map φ).pt (Sp.pt t) = H.seat (H.loc s)) :
    Submodule.span ℂ (range (fun i => t ∘ v i)) = ⊤ := by
  have h := target_span hf read s t e
  rw [span,(Y.isBC_period t 1).spanMap_top,Submodule.comap_top] at h
  let u := (Q.P s).val.mulVecLin
  have ini : Injective u := minj_gl (Q.P s)
  have eq : (Submodule.span ℂ (range (fun i => t ∘ v i))).map u = ⊤ := by
    rw [← Submodule.spanMap_eq_map,Submodule.spanMap_span_range]
    exact h.symm
  have q := congrArg (Submodule.comap u) eq
  rwa [Submodule.comap_map_eq_of_injective ini,Submodule.comap_top] at q

theorem target_flag [Geo.Comparison] (hf : f.IsCart)
    (fr : m.DefinesPeriodFrame d Q)
    {I : Type} {z : I → Y.HD 1} {v : I → n → K}
    (span : Submodule.span K (range z) = Y.FD 1 1)
    (read : ∀ i, ReadsTarget f m Q (z i) (v i))
    (s : H.Mark) (t : K →+* ℂ) (e : (Sp.map φ).pt (Sp.pt t) = H.seat (H.loc s)) :
    (Q.fiber s).F 1 =
      Submodule.span ℂ (range (fun i => (Q.P s).val *ᵥ (t ∘ v i))) := by
  rw [← target_span hf read s t e,span,(fr.mhs s t f e hf).2 1] <;> rfl

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.target_pass
#print axioms JSP1045.Prym.Graph.target_full
#print axioms JSP1045.Prym.Graph.target_flag
end

/-! Choose a finite family over the generic coefficient field,
including a designated block spanning the first Hodge step at
every complex embedding. -/
noncomputable section
set_option maxHeartbeats 230000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Matrix Function Module
open OAI.NumberTheory.Transcendence Cell PeriodBounds GeometricFamilies MarkedSystems Geo Groups
open JSP1045.BettiFrame.Family

variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n]
    {X : Cell (SchFT H.A)} {K : Type} [Field K] {Y : Cell (SchFT K)}
    {Q : Panel 2 H n} {m : Marking H n X 1}
    {d : Basis n H.A (X.HN 1)}
    {φ : H.A →+* K} {f : Cell.Along Y X (Sp.map φ)}

private theorem generators {E : Type*} [AddCommGroup E] [Module K E] [Module.Finite K E]
    (V : Submodule K E) :
    ∃ (I : Type) (_ : Fintype I) (F : Set I) (z : I → E),
      Submodule.span K (Set.range z) = ⊤ ∧ Submodule.span K (z '' F) = V := by
  classical
  obtain ⟨A,a⟩ := Module.Finite.fg_top (R := K) (M := E)
  obtain ⟨B,b⟩ := IsNoetherian.noetherian V
  let z : (↥A ⊕ ↥B) → E := Sum.elim Subtype.val Subtype.val
  let F : Set (↥A ⊕ ↥B) := Set.range Sum.inr
  let q := Fintype.equivFin (↥A ⊕ ↥B)
  refine ⟨_,inferInstanceAs (Fintype (Fin (Fintype.card (↥A ⊕ ↥B)))), q '' F, z ∘ q.symm, ?_,?_⟩
  · rw [q.symm.surjective.range_comp]
    apply top_unique
    rw [← a]
    apply Submodule.span_mono
    intro x hx
    exact ⟨Sum.inl ⟨x,hx⟩, rfl⟩
  simp only [Set.image_image,Function.comp_apply,Equiv.symm_apply_apply]
  unfold F
  rw [← Set.range_comp]
  change Submodule.span K (Set.range (Subtype.val : ↥B → E)) = _
  rw [Subtype.range_val]
  exact b

theorem target_list [Mixed] [LogFam.EvalFacts]
    (hf : f.IsCart) (h : Compatible X)
    (fr : m.DefinesPeriodFrame d Q) (t₀ : K →+* ℂ) (sm : ∀ i, Smooth (Y.X i).π) :
    ∃ (I : Type) (_ : Fintype I) (F : Set I) (z : I → Y.HD 1) (v : I → n → K),
      (∀ i, ReadsTarget f m Q (z i) (v i)) ∧ (∀ i ∈ F, z i ∈ Y.FD 1 1) ∧
      ∀ (s : H.Mark) (t : K →+* ℂ), (Sp.map φ).pt (Sp.pt t) = H.seat (H.loc s) →
        Submodule.span ℂ (Set.range (fun i => t ∘ v i)) = ⊤ ∧
        (Q.fiber s).F 1 =
          Submodule.span ℂ ((fun i => (Q.P s).val *ᵥ (t ∘ v i)) '' F) := by
  letI := Y.finite_HD t₀ 1
  obtain ⟨I,fI,F,z,sp,sz⟩ := generators (Y.FD 1 1)
  choose v hv using fun i => target_pass hf h fr t₀ sm (z i)
  refine ⟨I,fI,F,z,v,hv,?_,fun s t e => ⟨target_full hf sp hv s t e,?_⟩⟩
  · intro i hi
    rw [← sz]
    exact Submodule.subset_span ⟨i,hi,rfl⟩
  have hf' : Submodule.span K (Set.range (z ∘ (Subtype.val : ↥F → I))) = Y.FD 1 1 := by
    rw [Set.range_comp,Subtype.range_val,sz]
  have q := target_flag hf fr (I := ↥F) (z := z ∘ Subtype.val)
    (v := v ∘ Subtype.val) hf' (fun i => hv i.val) s t e
  let r := fun i => (Q.P s).val *ᵥ (t ∘ v i)
  change (Q.fiber s).F 1 = Submodule.span ℂ (Set.range (r ∘ (Subtype.val : ↥F → I))) at q
  rw [Set.range_comp,Subtype.range_val] at q
  exact q

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.target_list
end

/-! Include the columns indexed by the points at infinity without
changing the target span. The factor two is the difference of the
two branches in the anti-invariant projection. -/
noncomputable section
set_option maxHeartbeats 130000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Matrix Function Module Set
open OAI.NumberTheory.Transcendence Cell PeriodBounds GeometricFamilies MarkedSystems Geo Groups

variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n]
    {X : Cell (SchFT H.A)} {K : Type} [Field K] {Y : Cell (SchFT K)}
    {Q : Panel 2 H n} {m : Marking H n X 1}
    {φ : H.A →+* K} {f : Cell.Along Y X (Sp.map φ)}

lemma reads_zero (f : Cell.Along Y X (Sp.map φ)) (m : Marking H n X 1)
    (Q : Panel 2 H n) : ReadsTarget f m Q 0 0 := by
  intro s t e
  have h : t ∘ (0 : n → K) = 0 := funext fun _ => map_zero t
  rw [h,mulVec_zero,map_zero,map_zero,map_zero]

variable {I δ : Type} (v : I → n → K) (F : Set I)

def doubled (δ : Type) : I ⊕ δ → n → K := Sum.elim (fun i => (2:K) • v i) (fun _ => 0)

lemma strong_span (t : K →+* ℂ)
    (all : Submodule.span ℂ (range (fun i => t ∘ v i)) = ⊤)
    {D : Matrix n (I ⊕ δ) ℂ} (e : ∀ i, D.col i = t ∘ doubled v δ i) :
    Submodule.span ℂ (range D.col) = ⊤ := by
  apply top_unique
  rw [← all]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  have h : D.col (.inl i) = (2:ℂ) • (t ∘ v i) := by
    rw [e]
    funext j
    simp [doubled,smul_eq_mul,map_ofNat]
  have m := Submodule.smul_mem (Submodule.span ℂ (range D.col)) (2:ℂ)⁻¹
    (Submodule.subset_span (mem_range_self (f := D.col) (.inl i)))
  rw [h,inv_smul_smul₀ two_ne_zero] at m
  exact m

lemma strong_flag (t : K →+* ℂ) (P : Matrix n n ℂ)
    {D : Matrix n (I ⊕ δ) ℂ} (e : ∀ i, D.col i = t ∘ doubled v δ i) :
    Submodule.span ℂ ((fun i => P *ᵥ (t ∘ v i)) '' F) ≤
      Submodule.span ℂ ((fun i => P *ᵥ D.col i) '' (Sum.inl '' F)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  have h : D.col (.inl i) = (2:ℂ) • (t ∘ v i) := by
    rw [e]
    funext j
    simp [doubled,smul_eq_mul,map_ofNat]
  have m := Submodule.smul_mem
    (Submodule.span ℂ ((fun i => P *ᵥ D.col i) '' (Sum.inl '' F))) (2:ℂ)⁻¹
    (Submodule.subset_span (show P *ᵥ D.col (.inl i) ∈
      (fun i => P *ᵥ D.col i) '' (Sum.inl '' F) from ⟨.inl i,⟨i,hi,rfl⟩,rfl⟩))
  rw [h,mulVec_smul,inv_smul_smul₀ two_ne_zero] at m
  exact m

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.strong_span
#print axioms JSP1045.Prym.Graph.strong_flag
end

/-! On the generic coefficient fibre, choose the marked divisor as
a pullback of the divisor used for the target period frame. Keep
the same open curve as in the compact model for the pencil. -/
noncomputable section
set_option maxHeartbeats 225000
namespace JSP1045.Prym.NodeOrbit.Family
open AlgebraicGeometry CategoryTheory SFT Function
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems PeriodBounds.GeometricFamilies
open JSP1045.BettiFrame.Family Central

variable {K J : Hall} {I : Type} {X : SNC K.A}
    {z : I → (base (Sp K.A) ⟶ X.U)} {N : ℕ}
    {M : Moving X z N (Sp.pt K.a.toRingHom)} (F : Family (K := K) M)
    (u : Pass J F.a.J) (E : F.Split)
    {Y : SNC J.A} {D : SchFT J.A} {i : D ⟶ Y.U}
    {r : Cart (Sp.map u.ψ) Y.U F.Z.U}
    {t : Cart (Sp.map u.ψ) D (nodes (X := F.Z.U) E F.regular)}
    (ht : t.Comm r i (glue E F.regular))
    {k : Type} [Field k] {φ : J.A →+* k} {P : SNC k}

include ht in
theorem mark_chart [IsAffineHom X.U.π] (dim : ∀ x, X.U.π.rdim x = 1)
    (b : Cart (Sp.map (φ.comp u.ψ)) P.U F.Z.U) :
    IsAffine P.U.X ∧ (∀ x, P.U.π.rdim x = 1) ∧ Compatible (Cell.pair i) ∧
    ∃ (D' : SchFT k) (j : D' ⟶ P.U) (q : Cart (Sp.map φ) D' D)
      (l : Cart (Sp.map φ) P.U Y.U),
      q.Comm l j i ∧ l.hom ≫ r.hom = b.hom ∧ Etale D'.π ∧
      IsProjective D'.π ∧ IsClosedImmersion j.hom ∧ IsAffine D'.X := by
  obtain ⟨et,pr,cl,_⟩ := F.pull_geometry dim E u r i t ht
  have fa : IsAffineHom F.Z.U.π :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) F.b.U.pb inferInstance
  have pa : IsAffineHom P.U.π :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) b.pb fa
  have af := isAffine_of_isAffineHom P.U.π
  have df (x) := (Scheme.Hom.rdim_baseChange F.b.U.pb x).trans (dim _)
  obtain ⟨l,hl⟩ := Graph.cart_factor r b
  let q := D.cart (Sp.map φ)
  let j := q.liftMap l i
  have hq : q.Comm l j i := q.comm_liftMap l i
  have closed : IsClosedImmersion j.hom :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) hq.pb cl
  exact ⟨af,fun x => (Scheme.Hom.rdim_baseChange b.pb x).trans (df _),
    node_compatible Y i,_,j,q,l,hq,hl,
    MorphismProperty.of_isPullback (P := @Etale) q.pb et,
    IsProjective.of_isPullback q.pb pr,closed,isAffine_of_isAffineHom j.hom⟩

end JSP1045.Prym.NodeOrbit.Family
#print axioms JSP1045.Prym.NodeOrbit.Family.mark_chart
end


