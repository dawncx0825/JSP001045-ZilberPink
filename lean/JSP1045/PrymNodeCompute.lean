import JSP1045.PrymNodeCommon

/-! The common numerator formula is compatible with arbitrary base
change and with pullback to the smooth double cover. -/
noncomputable section
set_option maxHeartbeats 310000
namespace JSP1045.Prym.Graph
open AlgebraicGeometry CategoryTheory Scheme Filter Topology
open OAI.NumberTheory.Transcendence LogFam LogSch
variable {S T : Scheme.{0}} {X : SFT S} {Y : SFT T}
    {q : Y.X ⟶ X.X} {φ : T ⟶ S} {z : Y.X}
    {v s a : X.X.Raw} {m : (omega X).Raw}

lemma InBasis.pull (e : q ≫ X.π = Y.π ≫ φ) (h : InBasis X v s m a (q z)) :
    InBasis Y (q.rawMap v) (q.rawMap s) ((du e).rawMap m) (q.rawMap a) z := by
  let j := LogFam.Map.allows (ordinaryMap e) z
  have d := congrArg j.omegaMap h
  unfold InBasis at h ⊢
  erw [map_smulₛₗ j.omegaMap,map_smulₛₗ j.omegaMap,j.omegaMap_dx] at d
  exact d

lemma InBasis.sub {b : X.X.Raw} {n : (omega X).Raw} {x : X.X}
    (hm : InBasis X v s m a x) (hn : InBasis X v s n b x) :
    InBasis X v s (m-n) (a-b) x := by
  unfold InBasis at *
  rw [Pi.sub_apply,Pi.sub_apply,smul_sub,hm,hn,sub_smul]

lemma InBasis.scale {x : X.X} (hm : InBasis X v s m a x) (w : X.X.Raw) :
    InBasis X v s (w • m) (w*a) x := by
  unfold InBasis at *
  change v x • (w x • m x) = (w x * a x) • ((od X).stalk x).dx (s x)
  rw [smul_comm (v x),hm,mul_smul]

lemma InBasis.sum {ι : Type} [Fintype ι] {x : X.X}
    {m : ι → (omega X).Raw} {a : ι → X.X.Raw}
    (h : ∀ i, InBasis X v s (m i) (a i) x) :
    InBasis X v s (∑ i, m i) (∑ i, a i) x := by
  unfold InBasis at *
  rw [Finset.sum_apply,Finset.sum_apply,Finset.smul_sum,Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => h i

lemma InBasis.root {Z : SFT S} (p : Z ⟶ X) {u : Z.X} {y : Z.X.Raw}
    {n : (omega Z).Raw} (eq : y • n = (differential p).rawMap m)
    (h : InBasis X v s m a (p.hom u)) :
    InBasis Z (p.hom.rawMap v * y) (p.hom.rawMap s) n (p.hom.rawMap a) u := by
  let j := LogFam.Map.allows ((LogFam.ofSFT S).map p) u
  have d := congrArg j.omegaMap h
  erw [map_smulₛₗ j.omegaMap,map_smulₛₗ j.omegaMap,j.omegaMap_dx] at d
  have h' : y u • n u = j.omegaMap (m (p.hom u)) := congrFun eq u
  unfold InBasis
  rw [Pi.mul_apply,mul_smul,h']
  exact d

end JSP1045.Prym.Graph
#print axioms JSP1045.Prym.Graph.InBasis.root
#print axioms JSP1045.Prym.Graph.InBasis.pull
