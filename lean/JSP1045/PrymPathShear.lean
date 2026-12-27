import JSP1045.PrymShear
import OAI.NumberTheory.Transcendence.Geo.Betti.RelPath
import OAI.NumberTheory.Transcendence.Geo.Betti.PullH

/-! Transport of the relative first cohomology of a fixed space with
moving marks. Evaluate a class around the rectangle formed by a path
between two marks and the two trajectories of these marks. -/
noncomputable section
namespace JSP1045.Prym
open OAI.NumberTheory.Transcendence Betti

variable {K U T : Type} [Field K] [TopologicalSpace U] [TopologicalSpace T]

/-- A family pulled back to a path, together with projection to the
constant ambient space. The two end restrictions give the transport. -/
structure PathShear (u : C(T,U)) (A : relCohom K u 1 ≃ₗ[K] relCohom K u 1) where
  Z : Type
  R : Type
  [tz : TopologicalSpace Z]
  [tr : TopologicalSpace R]
  v : C(R,Z)
  p : C(Z,U)
  i : C(U,Z)
  j : C(U,Z)
  a : C(T,R)
  b : C(T,R)
  da : i.comp u = v.comp a
  db : j.comp u = v.comp b
  pi : p.comp i = .id U
  pj : p.comp j = .id U
  inj : Function.Injective (pullH K i 1)
  carry (c : relCohom K u 1) : ∃ z : relCohom K v 1,
    relPullH K u v i a da 1 z = c ∧ relPullH K u v j b db 1 z = A c

attribute [instance] PathShear.tz PathShear.tr

namespace PathShear
variable {u : C(T,U)} {A : relCohom K u 1 ≃ₗ[K] relCohom K u 1}
    (s : PathShear u A)

lemma left (x) : s.v (s.a x) = s.i (u x) := DFunLike.congr_fun s.da.symm x
lemma right (x) : s.v (s.b x) = s.j (u x) := DFunLike.congr_fun s.db.symm x

def track {x : T} (q : Path (s.a x) (s.b x)) : Path (u x) (u x) :=
  ((q.map s.v.continuous).map s.p.continuous).cast
    (by rw [s.left]; exact DFunLike.congr_fun s.pi.symm _)
    (by rw [s.right]; exact DFunLike.congr_fun s.pj.symm _)

lemma ambient (c : relCohom K u 1) (z : relCohom K s.v 1)
    (hz : relPullH K u s.v s.i s.a s.da 1 z = c) :
    πH K s.v 1 z = pullH K s.p 1 (πH K u 1 c) := by
  apply s.inj
  rw [← πH_relPullH K u s.v s.i s.a s.da,hz,← pullH_comp_apply,s.pi,pullH_id]
  rfl

include s in
lemma quotient (c : relCohom K u 1) : A c - c ∈ LinearMap.ker (πH K u 1) := by
  obtain ⟨z,hz,hz'⟩ := s.carry c
  rw [LinearMap.mem_ker,map_sub,← hz',πH_relPullH,s.ambient c z hz,
    ← pullH_comp_apply,s.pj,pullH_id,LinearMap.id_apply,sub_self]

set_option maxHeartbeats 450000 in
theorem rectangle (c : relCohom K u 1) {x y : T} (r : Path (u x) (u y))
    (q : Path (s.a x) (s.b x)) (q' : Path (s.a y) (s.b y)) :
    relValue u r (A c) - relValue u r c =
      loopValue (s.track q) (πH K u 1 c) - loopValue (s.track q') (πH K u 1 c) := by
  obtain ⟨z,hz,hz'⟩ := s.carry c
  let l := (r.map s.i.continuous).cast (s.left x) (s.left y)
  let h := (r.map s.j.continuous).cast (s.right x) (s.right y)
  let w := ((l.trans (q'.map s.v.continuous)).trans h.symm).trans (q.map s.v.continuous).symm
  have eq : relValue s.v w z = loopValue (w.map s.p.continuous) (πH K u 1 c) := by
    rw [relValue_loop,← loopValue_pull]
    exact congrArg (loopValue w) (s.ambient c z hz)
  have e₀ : relValue s.v l z = relValue u r c := by
    rw [← hz]
    exact (relValue_pull u s.v s.i s.a s.da r l (fun _ => rfl) z).symm
  have e₁ : relValue s.v h z = relValue u r (A c) := by
    rw [← hz']
    exact (relValue_pull u s.v s.j s.b s.db r h (fun _ => rfl) z).symm
  have pr : pathEval (A := K) (l.map s.p.continuous) = pathEval (h.map s.p.continuous) := by
    apply pathEval_congr
    intro t
    exact (DFunLike.congr_fun s.pi (r t)).trans (DFunLike.congr_fun s.pj.symm (r t))
  simp only [w,relValue_trans,relValue_symm,relValue_map,e₀,e₁,neg_zero,add_zero] at eq
  obtain ⟨b,hb,ec⟩ := Cx.cl_surj (πH K u 1 c)
  rw [← ec] at eq ⊢
  simp only [loopValue_cl _ hb,Path.map_trans,← Path.map_symm,pathEval_trans hb,
    pathEval_symm hb,pr] at eq
  rw [loopValue_cl _ hb,loopValue_cl _ hb,track,track,pathEval_cast,pathEval_cast]
  rw [← sub_eq_add_neg,add_comm (pathEval (h.map _) b),
    add_neg_cancel_right,← sub_eq_add_neg] at eq
  exact neg_inj.mp (by rw [neg_sub,neg_sub,eq])

lemma graph (pure : ∀ x, Joined (s.a x) (s.b x))
    {c : relCohom K u 1} (hc : c ∈ LinearMap.ker (πH K u 1)) : A c = c := by
  have h : πH K u 1 c = 0 := hc
  refine relValue_ext u ?_ fun x y r => sub_eq_zero.mp ?_
  · have z := LinearMap.mem_ker.mp (s.quotient c)
    rwa [map_sub,sub_eq_zero] at z
  · rw [s.rectangle c r (pure x).some (pure y).some,h,map_zero,map_zero,sub_self]

variable {G : Type} {act : G → relCohom K u 1 ≃ₗ[K] relCohom K u 1}

/-- The two chosen tracks only have to realize powers of one
arbitrary loop and one nullhomotopic loop. -/
theorem motions [PathConnectedSpace U] [CharZero K] (C : ∀ g, PathShear u (act g))
    (P : Set G) (pure : ∀ g ∈ P, ∀ x, Joined ((C g).a x) ((C g).b x))
    (x y : T) (moves : ∀ γ : Path (u x) (u x), ∃ (g : G) (_ : g ∈ P)
      (q : Path ((C g).a x) ((C g).b x)) (r : Path ((C g).a y) ((C g).b y))
      (m : ℕ), 0 < m ∧ loopClass ((C g).track q) = m • loopClass γ ∧
      loopClass ((C g).track r) = 0) :
    Motions act (LinearMap.ker (πH K u 1)) P where
  quotient g := (C g).quotient
  stationary c := by
    refine ⟨fun h g a => (C g).graph (pure g a) h,fun h => ?_⟩
    rw [LinearMap.mem_ker]
    apply loopValue_ext_based (x := u x)
    intro γ
    obtain ⟨g,a,q,r,m,pos,e,f⟩ := moves γ
    have w := (C g).rectangle c (PathConnectedSpace.somePath (u x) (u y)) q r
    rw [h g a,sub_self,← character_class,← character_class,e,f,map_zero,sub_zero,
      map_nsmul,character_class,nsmul_eq_mul] at w
    rw [map_zero]
    exact (mul_eq_zero.mp w.symm).resolve_left (Nat.cast_ne_zero.mpr pos.ne')

end PathShear
end JSP1045.Prym
#print axioms JSP1045.Prym.PathShear.rectangle
#print axioms JSP1045.Prym.PathShear.motions
