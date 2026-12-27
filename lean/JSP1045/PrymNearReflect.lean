import JSP1045.PrymNearBridge

/-! Pointwise compatibility over the zero scheme, with both the map
to the original compact curve and the chosen root coordinate. -/
noncomputable section
set_option maxHeartbeats 350000
namespace JSP1045.Prym.MarkedSmoothing
open AlgebraicGeometry CategoryTheory Scheme Function Set
open OAI.NumberTheory.Transcendence Cell PeriodBounds.MarkedSystems Betti
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Central Near WholeCover

variable {K : Hall} {X : SNC K.A} {ι : Type} {z : ι → (SFT.base (Sp K.A) ⟶ X.U)}
    {N : ℕ} (Z : MarkedSmoothing X z N) (F : WholeCover Z.W Z.u Z.C)
    (E : Z.Split)

abbrev pointBase : C((Sp Z.C.Y.A).pt ℂ,(Sp Z.B.A).pt ℂ) :=
  ⟨(Sp.map (Z.C.x.ψ.comp Z.u.ψ)).pt,(Sp.map _).continuous_pt⟩

def Reflects (x : F.curve.X.pt ℂ) (w : E.Y.pt ℂ) :=
  Z.Z.j.hom.pt (E.p.pt w) = (F.D.p ≫ F.q).pt x ∧ w.eval E.y = x.eval F.D.y

lemma reflects_unique {x : F.curve.X.pt ℂ} {w v : E.Y.pt ℂ}
    (h : Z.Reflects F E x w) (k : Z.Reflects F E x v) : w = v :=
  E.universal.pt_ext w v (Z.Z.j.hom.isEmbedding_pt.injective (h.1.trans k.1.symm))
    (h.2.trans k.2.symm)

lemma reflects_base {x : F.curve.X.pt ℂ} {w : E.Y.pt ℂ} (h : Z.Reflects F E x w) :
    (total (X := Z.Z.U) E Z.reg).π.pt w = Z.pointBase (F.curve.π.pt x) := by
  change (E.p ≫ Z.Z.U.π).pt w = (Sp.map (Z.C.x.ψ.comp Z.u.ψ)).pt ((F.D.p ≫ F.p).pt x)
  erw [← Z.Z.j.over,pt.pt_comp,pt.pt_comp Z.Z.j.hom,h.1,← pt.pt_comp,Category.assoc,
    F.pb.w,← Category.assoc,pt.pt_comp (F.D.p ≫ F.p)] <;> rfl

private lemma preimage_sq {L M T U : Scheme.{0}} {f : L ⟶ M} {g : L ⟶ T}
    {u : M ⟶ U} {v : T ⟶ U} (e : IsPullback f g u v)
    [IsOpenImmersion f] [IsOpenImmersion v] (x : M.pt ℂ) (h : u.pt x ∈ range v.pt) :
    x ∈ range f.pt := by
  rw [f.range_pt_support,SFT.range_cart_sq e]
  rw [v.range_pt_support] at h
  exact h

private lemma eval_map {L M : Scheme.{0}} {f : L ⟶ M} {r : M.Raw} {s : L.Raw}
    (h : f.rawMap r = s) (x : L.pt ℂ) : (f.pt x).eval r = x.eval s := by rw [pt.eval_pt,h]

lemma reflects_lift {T : Type} [TopologicalSpace T] (g : C(T,F.curve.X.pt ℂ))
    (ht : ∀ u, Near.time Z.C (F.curve.π.pt (g u)) = 0) (ho : ∀ u, g u ∈ Z.retained F) :
    ∃ f : C(T,E.Y.pt ℂ), ∀ u, Z.Reflects F E (g u) (f u) := by
  obtain ⟨D⟩ := Z.compact_split
  obtain ⟨i,op,co⟩ := Z.split_open D E
  obtain ⟨A,_,r,rt,cl,sub⟩ := closed_slice Z.C.t
  obtain ⟨B⟩ := F.face_cart Z.m.transverse.sr D r rt
  obtain ⟨l,hl⟩ := B.lift g (fun u => sub _ (ht u))
  let m : C(T,D.Y.pt ℂ) := ⟨fun u => B.c.hom.pt (l u),B.c.hom.continuous_pt.comp l.continuous⟩
  have eq (u : T) : D.p.pt (m u) = (F.D.p ≫ F.q).pt (g u) := by
    change D.p.pt (B.c.hom.pt (l u)) = _
    erw [← pt.pt_comp B.c.hom,← B.under,pt.pt_comp B.a.hom,hl] <;> rfl
  have sub' (u : T) : m u ∈ range i.hom.pt := @preimage_sq _ _ _ _ _ _ _ _ co.pb op inferInstance (m u) (by
    change D.p.pt (m u) ∈ range Z.Z.j.hom.pt
    rw [eq]
    exact ho u)
  obtain ⟨f,hf⟩ := through i.hom.isEmbedding_pt m sub'
  refine ⟨f,fun u => ⟨?_,?_⟩⟩
  · erw [← pt.pt_comp,← co.pb.w,pt.pt_comp i.hom,hf,eq] <;> rfl
  · exact (eval_map co.value (f u)).symm.trans
      ((congrArg (fun b : D.Y.pt ℂ => b.eval D.y) (hf u)).trans
        ((eval_map B.previous.value (l u)).trans ((eval_map B.value (l u)).symm.trans
          (congrArg (fun b : F.D.Y.pt ℂ => b.eval F.D.y) (hl u)))))

end JSP1045.Prym.MarkedSmoothing
#print axioms JSP1045.Prym.MarkedSmoothing.reflects_lift
