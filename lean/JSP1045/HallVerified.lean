import JSP1045.HallSlice
/-! Lift a marked comparison and separated coefficient tuple on a hall
to the local arithmetic presentation. -/
noncomputable section
namespace JSP1045.HallTile.Slice
open AlgebraicGeometry CategoryTheory Set Matrix Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open PeriodBounds.GeometricFamilies PeriodBounds.MarkedSystems
open Cell Geo MumfordTate SFT
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
open OAI.AlgebraicGeometry.ZilberPink.Period
open OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
open BettiFrame.Family

variable {i : FI} {X : AffineSystem (one i)} {G : AGp (Sp ℂ)} {d : G.SemiData}
    {Y O : Set (Points d)} (p : Slice X d Y O)

lemma reverse : ∀ x ∈ p.pack.F, x ∈ p.pack.D → p.pack.j x ∈ Y := by
  rintro _ ⟨s,hs,rfl⟩ ⟨t,ht,e⟩
  obtain rfl := (ci X p.g).imm.injective e
  change p.mapPt (emb X t) ∈ Y
  rw [p.map_emb]
  exact (p.eq t hs).mpr ht

lemma separated {J : FI} (κ : J → i) (u : J → ℂ)
    (finite : ((fun s : X.H.Pt => fun k => X.coords s (0,κ k)) ''
      {s | ∀ k, X.coords s (0,p.ι k) = p.t k}).Finite)
    (eq : ∀ s, s ∈ p.S ↔ (fun k => X.coords s (0,κ k)) = u) :
    p.pack.Separated := by
  let r : Ambient X → J → ℂ := fun z k => z (Sum.inl (0,κ k))
  refine ⟨J,r,u,Morph.pi (fun k => morph_apply _),?_,?_⟩
  · apply finite.subset
    rintro _ ⟨_,⟨⟨s,_,rfl⟩,h⟩,rfl⟩
    exact ⟨s,fun k => congrFun (show p.pack.b (emb X s) = p.t from h) k,rfl⟩
  · rintro _ ⟨s,_,rfl⟩
    change emb X s ∈ emb X '' p.S ↔ _
    refine Iff.trans ?_ (eq s)
    exact ⟨fun ⟨x,hx,e⟩ => (ci X p.g).imm.injective e ▸ hx,mem_image_of_mem _⟩

theorem verified (sep : p.pack.Separated) (fin : Native Finished X)
    {H : Hall} (P : SNC H.A)
    (y : Option (Fin 1) → (SFT.base (Sp H.A) ⟶ P.U)) (f : Pass X.H H)
    (model : ∀ s ∈ p.S, PresentsAt d P y (f.toHom.pt s) (p.j s))
    (compat : ∀ (t : X.H.Mark) {G' : AGp (Sp ℂ)} (d' : G'.SemiData)
      (x : G'.ratPt) (v : LieG G'),
      Presents d' P y (f.lift t) x → expG d' v = x →
      ∃ A : Matrix (Option (BettiFrame.Index G')) X.n ℂ,
        Function.Surjective A.mulVecLin ∧
        (X.V.fiber t).IsHom ((BettiFrame.data d').homology.markedMHS v) A) :
    p.pack.Verified := by
  refine ⟨sep,p.reverse,⟨⟨H,P,y,f,?_,compat⟩⟩,fin⟩
  rintro _ ⟨s,hs,rfl⟩
  refine ⟨s,rfl,?_⟩
  change PresentsAt d P y (f.toHom.pt s) (p.mapPt (emb X s))
  rw [p.map_emb]
  exact model s hs

end JSP1045.HallTile.Slice
