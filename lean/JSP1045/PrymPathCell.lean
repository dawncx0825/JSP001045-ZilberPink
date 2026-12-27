import JSP1045.PrymPathScalars
import JSP1045.PrymArithmeticMatch
import OAI.NumberTheory.Transcendence.Geo.An.Eval
import OAI.NumberTheory.Transcendence.Geo.Betti.Wrapper
import OAI.NumberTheory.Transcendence.Lefschetz.ProbeB

/-! The geometric shear calculation applies to actual Betti transport
on a pair cell along loops vertical for the family of ambient curves. -/
noncomputable section
namespace JSP1045.Prym.PathShear
open AlgebraicGeometry CategoryTheory SFT
open OAI.NumberTheory.Transcendence Betti Cell
open scoped unitInterval

variable {S R : Scheme.{0}} {U D : SFT S} {Y : SFT R} {f : S ⟶ R}
    {T : Type} [TopologicalSpace T] {s : C(T,S.pt ℂ)} {x : T}
    {u : D ⟶ U} (K : Type) [Field K]

def act (h : (Cell.pair u).Stiff (anOver _) s) (q : Path x x) :
    relCohom K (u.an (s x)) 1 ≃ₗ[K] relCohom K (u.an (s x)) 1 :=
  ((pairB (s x) K 1 u).symm.trans (h.tr K 1 (.mk q))).trans (pairB (s x) K 1 u)

abbrev enter (U : SFT S) (q : Path x x) (t : I) (a : q t = x) :
    C(U.pt (s x),(anProbe (s.comp q.toContinuousMap)).obj U) :=
  ((SpaceOver.ev _ t (congrArg s a)).app ((anOver _).obj U)).hom

private lemma projected (b : Cart f U Y) (q : Path x x) (vert : ∀ t, f.pt (s (q t)) = f.pt (s x))
    (z : U.X.pt ℂ × I) (eq : U.π.pt z.1 = s (q z.2)) :
    Y.π.pt (b.hom.pt z.1) = f.pt (s x) := by
  rw [← Scheme.pt.pt_comp,b.over,Scheme.pt.pt_comp,eq,vert]

private def down (b : Cart f U Y) (q : Path x x) (vert : ∀ t, f.pt (s (q t)) = f.pt (s x)) :
    C({z : U.X.pt ℂ × I // U.π.pt z.1 = s (q z.2)},Y.pt (f.pt (s x))) :=
  ⟨fun z => ⟨b.hom.pt z.val.1,projected b q vert z.val z.property⟩,
    (b.hom.continuous_pt.comp continuous_subtype_val.fst).subtype_mk _⟩

def project (b : Cart f U Y) (q : Path x x) (vert : ∀ t, f.pt (s (q t)) = f.pt (s x)) :
    C((anProbe (s.comp q.toContinuousMap)).obj U,U.pt (s x)) :=
  let e := b.pb.anHomeomorph (show f.pt (s x) = f.pt (s x) from rfl)
  (show C(Y.pt (f.pt (s x)), U.pt (s x)) from ⟨e.symm,e.symm.continuous⟩).comp (down b q vert)

lemma project_enter (b : Cart f U Y) (q : Path x x) (vert : ∀ t, f.pt (s (q t)) = f.pt (s x))
    (t : I) (a : q t = x) : (project b q vert).comp (enter U q t a) = .id _ := by
  ext z : 1
  exact (b.pb.anHomeomorph (show f.pt (s x) = f.pt (s x) from rfl)).symm_apply_apply z

private lemma injective (h : (single U).Stiff (anOver _) s) (q : Path x x) :
    Function.Injective (pullH K (enter (s := s) U q 0 q.source) 1) := by
  let B := singleS (anProbe (s.comp q.toContinuousMap)) K 1 U
  intro a b e
  obtain ⟨z,rfl⟩ := B.surjective a
  obtain ⟨w,rfl⟩ := B.surjective b
  apply congrArg B
  apply (h.bijective K 1 q.toContinuousMap 0 (.interval _) (congrArg s q.source)).1
  apply (singleB (s x) K 1 U).injective
  let η := Functor.whiskerLeft (anOver S)
    (SpaceOver.ev (s.comp q.toContinuousMap) 0 (congrArg s q.source))
  exact (singleS_natS (anFunctor (s x)) K η z).trans
    (e.trans (singleS_natS (anFunctor (s x)) K η w).symm)

set_option maxHeartbeats 450000 in
def along (h : (Cell.pair u).Stiff (anOver _) s) (m : (single U).Stiff (anOver _) s)
    (b : Cart f U Y) (q : Path x x) (vert : ∀ t, f.pt (s (q t)) = f.pt (s x)) :
    PathShear (u.an (s x)) (act K h q) where
  Z := (anProbe (s.comp q.toContinuousMap)).obj U
  R := (anProbe (s.comp q.toContinuousMap)).obj D
  v := ((anProbe (s.comp q.toContinuousMap)).map u).hom
  p := project b q vert
  i := enter U q 0 q.source
  j := enter U q 1 q.target
  a := enter D q 0 q.source
  b := enter D q 1 q.target
  da := rfl
  db := rfl
  pi := project_enter b q vert _ _
  pj := project_enter b q vert _ _
  inj := injective K m q
  carry c := by
    obtain ⟨z,a,d⟩ := h.trPath_exists K 1 q ((pairB (s x) K 1 u).symm c)
    let η (t : I) (e : q t = x) := Functor.whiskerLeft (anOver S)
      (SpaceOver.ev (s.comp q.toContinuousMap) t (congrArg s e))
    refine ⟨pairS (anProbe (s.comp q.toContinuousMap)) K 1 u z,?_,?_⟩
    · exact (pairS_natS (anFunctor (s x)) K u (η 0 q.source) z).symm.trans
        ((congrArg (pairB (s x) K 1 u) a).trans ((pairB (s x) K 1 u).apply_symm_apply c))
    · exact (pairS_natS (anFunctor (s x)) K u (η 1 q.target) z).symm.trans
        (congrArg (pairB (s x) K 1 u) d)

set_option maxHeartbeats 550000 in
theorem cell_scalars [CharZero K] [PathConnectedSpace (U.pt (s x))]
    [Finite (D.pt (s x))] [DiscreteTopology (D.pt (s x))]
    (h : (Cell.pair u).Stiff (anOver _) s) (m : (single U).Stiff (anOver _) s)
    (b : Cart f U Y) {G : Type} (q : G → Path x x)
    (vert : ∀ g t, f.pt (s (q g t)) = f.pt (s x))
    (perm : G → Equiv.Perm (D.pt (s x)))
    (tracks : ∀ g d, Joined (enter (s := s) D (q g) 0 (q g).source d)
      (enter (s := s) D (q g) 1 (q g).target (perm g d)))
    (pair : ∀ i j a b, i ≠ j → a ≠ b → ∃ g, perm g i = a ∧ perm g j = b)
    (i j : D.pt (s x))
    (moves : let C := fun g => along K h m b (q g) (vert g)
      ∀ γ : Path (u.an (s x) i) (u.an (s x) i), ∃ (g : G) (_ : perm g = 1)
        (l : Path ((C g).a i) ((C g).b i)) (r : Path ((C g).a j) ((C g).b j))
        (a : ℕ), 0 < a ∧ loopClass ((C g).track l) = a • loopClass γ ∧
        loopClass ((C g).track r) = 0) :
    Scalars K (fun z : Path.Homotopic.Quotient x x => h.tr K 1 z) := by
  let C := fun g => along K h m b (q g) (vert g)
  have sc := scalars C perm tracks pair i j moves
  apply sc.transport (fun g => .mk (q g)) (pairB (s x) K 1 u).symm
  intro g v
  exact (pairB (s x) K 1 u).symm_apply_apply _

end JSP1045.Prym.PathShear
#print axioms JSP1045.Prym.PathShear.along
#print axioms JSP1045.Prym.PathShear.cell_scalars
