import JSP1045.PrymPathCell
import OAI.NumberTheory.Transcendence.Geo.An.Etale
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Curves.Paths.Covering

/-! The permutation and the paths used by the graph calculation
come from the zero divisor, a proper étale family over the open base. -/
noncomputable section
namespace JSP1045.Prym.NodeOrbit
open AlgebraicGeometry CategoryTheory SFT
open OAI.NumberTheory.Transcendence Betti Cell PathShear
open scoped unitInterval

variable {S R : Scheme.{0}} {U D : SFT S} {Y : SFT R} {f : S ⟶ R}
    {T : Type} [TopologicalSpace T] {s : C(T,S.pt ℂ)} {x : T}

theorem cover (D : SFT S) [Etale D.π] [IsProper D.π] [Scheme.IsSeparated D.X] :
    Curves.FinCovering (D.π.pt : D.X.pt ℂ → _) :=
  .of_proper D.π.isProperMap_pt D.π.isLocalHomeomorph_pt

variable (s) (cov : IsCoveringMap (D.π.pt : D.X.pt ℂ → _))

def step (q : Path x x) : Equiv.Perm (D.pt (s x)) :=
  Equiv.ofBijective _ (cov.monodromy_bijective (.mk (q.map s.continuous)))

variable {s}

structure Rise (q : Path x x) (a b : D.pt (s x)) where
  path : Path a.val b.val
  eq (t) : D.π.pt (path t) = s (q t)

namespace Rise
variable {q r : Path x x} {a b c : D.pt (s x)}

theorem terminus (w : Rise q a b) : step s cov q a = b := by
  apply Subtype.ext
  let l := q.map s.continuous
  have e : w.path.toContinuousMap = cov.liftPath l a.val (l.source.trans a.property.symm) :=
    (cov.eq_liftPath_iff' _).mpr ⟨funext w.eq,w.path.source⟩
  exact (DFunLike.congr_fun e 1).symm.trans w.path.target

def raised (s : C(T,S.pt ℂ)) (q : Path x x) (a : D.pt (s x)) : Rise q a (step s cov q a) :=
  let l := q.map s.continuous
  let eq := l.source.trans a.property.symm
  ⟨⟨cov.liftPath l a.val eq,cov.liftPath_zero ..,rfl⟩,
    fun t => congrFun (cov.liftPath_lifts l a.val eq) t⟩

def join (w : Rise q a b) (v : Rise r b c) : Rise (q.trans r) a c where
  path := w.path.trans v.path
  eq t := by
    rw [Path.trans_apply,Path.trans_apply]
    split
    · exact w.eq _
    · exact v.eq _

def inProbe (w : Rise q a b) :
    Path (enter (s := s) D q 0 q.source a) (enter (s := s) D q 1 q.target b) where
  toFun t := ⟨(w.path t,t),w.eq t⟩
  continuous_toFun := (w.path.continuous.prodMk continuous_id).subtype_mk _
  source' := Subtype.ext (Prod.ext w.path.source rfl)
  target' := Subtype.ext (Prod.ext w.path.target rfl)

end Rise

lemma tracks (s : C(T,S.pt ℂ)) (q : Path x x) (a : D.pt (s x)) :
    Joined (enter (s := s) D q 0 q.source a) (enter (s := s) D q 1 q.target (step s cov q a)) :=
  ⟨(Rise.raised cov s q a).inProbe⟩

lemma step_join (s : C(T,S.pt ℂ)) (q r : Path x x) :
    step s cov (q.trans r) = step s cov r * step s cov q := by
  ext a : 1
  exact ((Rise.raised cov s q a).join (Rise.raised cov s r _)).terminus cov

variable (b : Cart f U Y) (u : D ⟶ U)

def see (s : C(T,S.pt ℂ)) {q : Path x x} (vert : ∀ t, f.pt (s (q t)) = f.pt (s x))
    {a c : D.pt (s x)} (w : Rise q a c) : Path (u.an (s x) a) (u.an (s x) c) :=
  let V := ((anProbe (s.comp q.toContinuousMap)).map u).hom
  (w.inProbe.map ((project b q vert).comp V).continuous).cast
    (DFunLike.congr_fun (project_enter b q vert 0 q.source).symm (u.an (s x) a))
    (DFunLike.congr_fun (project_enter b q vert 1 q.target).symm (u.an (s x) c))

lemma seen {q : Path x x} (vert : ∀ t, f.pt (s (q t)) = f.pt (s x))
    {a c : D.pt (s x)} (w : Rise q a c) (t) :
    (b.pb.anHomeomorph (show f.pt (s x) = f.pt (s x) from rfl) (see b u s vert w t)).val =
      b.hom.pt (u.hom.pt (w.path t)) := by
  exact congrArg Subtype.val ((b.pb.anHomeomorph (show f.pt (s x) = f.pt (s x) from rfl)).apply_symm_apply
    ⟨b.hom.pt (u.hom.pt (w.path t)),by
      have h : U.π.pt (u.hom.pt (w.path t)) = s (q t) := by
        rw [← Scheme.pt.pt_comp,u.over,w.eq]
      rw [← Scheme.pt.pt_comp,b.over,Scheme.pt.pt_comp,h,vert]⟩)

lemma vert_join {q r : Path x x} (hq : ∀ t, f.pt (s (q t)) = f.pt (s x))
    (hr : ∀ t, f.pt (s (r t)) = f.pt (s x)) (t) :
    f.pt (s ((q.trans r) t)) = f.pt (s x) := by
  rw [Path.trans_apply]
  split
  · exact hq _
  · exact hr _

lemma see_join {q r : Path x x} (hq : ∀ t, f.pt (s (q t)) = f.pt (s x))
    (hr : ∀ t, f.pt (s (r t)) = f.pt (s x)) {a c d : D.pt (s x)}
    (w : Rise q a c) (v : Rise r c d) :
    see b u s (vert_join hq hr) (w.join v) = (see b u s hq w).trans (see b u s hr v) := by
  apply Path.ext
  funext t
  apply (b.pb.anHomeomorph (show f.pt (s x) = f.pt (s x) from rfl)).injective
  apply Subtype.ext
  rw [seen,Path.trans_apply,show (w.join v).path = w.path.trans v.path from rfl,
    Path.trans_apply]
  split <;> rw [seen]

theorem repeat_rise {q : Path x x} (hq : ∀ t, f.pt (s (q t)) = f.pt (s x))
    {a c : D.pt (s x)} (w : Rise q a a) (v : Rise q c c)
    (n : ℕ) (hn : 0 < n) :
    ∃ (r : Path x x) (hr : ∀ t, f.pt (s (r t)) = f.pt (s x))
      (l : Rise r a a) (k : Rise r c c), step s cov r = step s cov q ^ n ∧
      loopClass (see b u s hr l) = n • loopClass (see b u s hq w) ∧
      loopClass (see b u s hr k) = n • loopClass (see b u s hq v) := by
  induction n,hn using Nat.le_induction with
  | base => exact ⟨q,hq,w,v,by rw [pow_one],(one_nsmul _).symm,(one_nsmul _).symm⟩
  | succ n _ ih =>
    obtain ⟨r,hr,l,k,e,g,j⟩ := ih
    refine ⟨q.trans r,vert_join hq hr,w.join l,v.join k,?_,?_,?_⟩
    · rw [step_join,e,pow_succ]
    · rw [see_join b u hq hr,loopClass_trans,g,succ_nsmul]
    · rw [see_join b u hq hr,loopClass_trans,j,succ_nsmul]

end JSP1045.Prym.NodeOrbit
#print axioms JSP1045.Prym.NodeOrbit.tracks
#print axioms JSP1045.Prym.NodeOrbit.seen
#print axioms JSP1045.Prym.NodeOrbit.repeat_rise
