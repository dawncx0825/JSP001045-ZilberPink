import JSP1045.PrymNearTrace

/-! A probe in a Cartesian family is uniquely determined by its maps
to the ambient total space and to the interval. The resulting
transport statement needs no choice of local trivializations. -/
noncomputable section
namespace JSP1045.Prym.Central
open AlgebraicGeometry CategoryTheory Function Set
open OAI.NumberTheory.Transcendence Betti Cell
open scoped unitInterval

variable {T S : Scheme.{0}} {Y : SFT T} {X : SFT S} {e : T ⟶ S}
    (c : SFT.Cart e Y X)
    {B : Type} [TopologicalSpace B] {u v : B}
    (f : C(B,T.pt ℂ)) (γ : Path u v)

lemma trace_exists {A : Type} [TopologicalSpace A] (r : C(A,I)) (l : C(A,X.X.pt ℂ))
    (h : ∀ z, X.π.pt (l z) = e.pt (f (γ (r z)))) :
    ∃ j : C(A,traceSpace Y f γ), ∀ z, (j z).val.2 = r z ∧ c.hom.pt (j z).val.1 = l z := by
  let k : C(A,Function.Pullback X.π.pt e.pt) :=
    ⟨fun z => ⟨(l z,f (γ (r z))),h z⟩,
      (l.continuous.prodMk (f.continuous.comp (γ.continuous.comp r.continuous))).subtype_mk _⟩
  let a : C(A,Y.X.pt ℂ) := ⟨c.pb.ptHomeomorph.symm ∘ k,c.pb.ptHomeomorph.symm.continuous.comp k.continuous⟩
  have q (z) : (c.hom.pt (a z),Y.π.pt (a z)) = (l z,f (γ (r z))) :=
    congrArg Subtype.val (c.pb.ptHomeomorph.apply_symm_apply (k z))
  exact ⟨⟨fun z => ⟨(a z,r z),(Prod.mk.inj (q z)).2⟩,
    (a.continuous.prodMk r.continuous).subtype_mk _⟩,fun z => ⟨rfl,(Prod.mk.inj (q z)).1⟩⟩

lemma trace_unique {z w : traceSpace Y f γ}
    (a : c.hom.pt z.val.1 = c.hom.pt w.val.1) (b : z.val.2 = w.val.2) : z = w := by
  refine Subtype.ext (Prod.ext (c.pb.ptHomeomorph.injective (Subtype.ext (Prod.ext a ?_))) b)
  exact z.prop.trans ((congrArg (fun i => f (γ i)) b).trans w.prop.symm)

variable {A L M : Type} [TopologicalSpace A] [TopologicalSpace L] [TopologicalSpace M]
    {m : C(L,ℂ)} {n : C(M,ℂ)} {t : C(A,ℂ)} {ε : ℂ} {l : C(L,A)} {r : C(M,A)}
open Near
theorem cart_across (st : (single Y).Stiff (SFT.anOver T) f)
    (b : C(A,I)) (j : C(A,X.X.pt ℂ))
    (h : ∀ z : fiber t ε, X.π.pt (j z.val) = e.pt (f (γ (b z.val))))
    (ml : ∀ z, t (l z) = m z) (mr : ∀ z, t (r z) = n z)
    (bl : ∀ z, b (l z) = 0) (br : ∀ z, b (r z) = 1)
    (g : C(fiber m ε,Y.pt (f u))) (k : C(fiber n ε,Y.pt (f v)))
    (gl : ∀ z, c.hom.pt (g z).val = j (l z.val)) (kr : ∀ z, c.hom.pt (k z).val = j (r z.val))
    (x : (single Y).HB (f u) ℚ 1) :
    Across ml mr (pullH ℚ g 1 (singleB (f u) ℚ 1 Y x))
      (pullH ℚ k 1 (singleB (f v) ℚ 1 Y (st.tr ℚ 1 (.mk γ) x))) := by
  obtain ⟨a,ha⟩ := trace_exists c f γ (b.comp (subVal _)) (j.comp (subVal _)) h
  obtain ⟨w,lw,rw⟩ := probe_single st γ x
  have le : a.comp (onLevel (U := {ε}) l ml) = (enter Y f γ 0 γ.source).comp g := by
    apply ContinuousMap.ext
    intro z
    let q := onLevel (U := {ε}) l ml z
    exact trace_unique c f γ ((ha q).2.trans (gl z).symm) ((ha q).1.trans (bl _))
  have re : a.comp (onLevel (U := {ε}) r mr) = (enter Y f γ 1 γ.target).comp k := by
    apply ContinuousMap.ext
    intro z
    let q := onLevel (U := {ε}) r mr z
    exact trace_unique c f γ ((ha q).2.trans (kr z).symm) ((ha q).1.trans (br _))
  have lw' : pullH ℚ (enter Y f γ 0 γ.source) 1 w = singleB (f u) ℚ 1 Y x := lw
  have rw' : pullH ℚ (enter Y f γ 1 γ.target) 1 w =
      singleB (f v) ℚ 1 Y (st.tr ℚ 1 (.mk γ) x) := rw
  rw [← lw',← rw']
  exact across_of_pull ml mr a g k _ _ le re w

end JSP1045.Prym.Central
#print axioms JSP1045.Prym.Central.cart_across
