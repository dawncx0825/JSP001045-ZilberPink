import JSP1045.PrymNodeChart
import JSP1045.PrymComponents

/-! On the pair of split sheets the entire intersection detects the
zero equation, compatibly with arbitrary Cartesian restrictions. -/
noncomputable section
set_option maxHeartbeats 170000
namespace JSP1045.Prym.NodeOrbit
open AlgebraicGeometry CategoryTheory Set Scheme SFT
open OAI.NumberTheory.Transcendence
open Central

variable {S T : Scheme.{0}} {X D : SFT S} {Y E : SFT T} {L : X.X.Line}
    {s : X.X.Raw} {u : D ⟶ X} {v : E ⟶ Y}

def ExactZeros (u : D ⟶ X) (s : X.X.Raw) : Prop :=
  ∀ y : X.X.pt ℂ, y ∈ range u.hom.pt ↔ y.eval s = 0

theorem glue_exact (Q : DoubleCover L (s^2)) (hs : L.Reg s) :
    ExactZeros (glue (X := X) Q hs) s := by
  intro y
  have two : IsUnit (2 : (Sp ℂ).Raw) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (two_ne_zero : (2 : ℂ) ≠ 0)).map Sp.raw
  have eq : (bottom Q hs).pt y = (top Q hs).pt y ↔ y.eval s = 0 := by
    conv_rhs => rw [← Sp.raw_injective.eq_iff,map_zero,raw_eval,← agree Q y.hom hs two]
    exact ⟨fun h => congrArg Scheme.pt.hom h,Scheme.pt.ext⟩
  rw [← eq]
  constructor
  · rintro ⟨x,rfl⟩
    exact (square Q hs).pt_comm x
  · intro h
    exact ⟨(square Q hs).ptLift y y h,(square Q hs).ptLift_fst y y h⟩

lemma ExactZeros.pull {f : T ⟶ S} {a : Cart f E D} {b : Cart f Y X}
    (h : ExactZeros u s) (c : a.Comm b v u) : ExactZeros v (b.hom.rawMap s) := by
  intro y
  rw [← pt.eval_pt,← h]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨a.hom.pt x,(c.pb.pt_comm x)⟩
  · rintro ⟨x,hx⟩
    exact ⟨c.pb.ptLift x y hx,c.pb.ptLift_snd x y hx⟩

lemma ExactZeros.on_fiber (h : ExactZeros u s) {q : S.pt ℂ} (y : X.pt q) :
    y ∈ range u.pt ↔ y.val.eval s = 0 := by
  rw [← h]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x.val,rfl⟩
  · rintro ⟨x,hx⟩
    have e : D.π.pt x = q := by rw [← u.over,pt.pt_comp,hx,y.property]
    exact ⟨⟨x,e⟩,Subtype.ext hx⟩

end JSP1045.Prym.NodeOrbit
#print axioms JSP1045.Prym.NodeOrbit.glue_exact
#print axioms JSP1045.Prym.NodeOrbit.ExactZeros.pull
