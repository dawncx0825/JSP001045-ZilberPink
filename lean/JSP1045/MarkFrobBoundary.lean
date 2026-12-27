import JSP1045.MarkFrobPure

/-! The test on the boundary quotient is invariant under the passage
from scheme to cell cohomology. Only the image of compact cohomology
is needed, so no basis or splitting of the quotient is chosen. -/
noncomputable section
set_option maxHeartbeats 13500
namespace JSP1045.FrobWeight
open AlgebraicGeometry CategoryTheory Matrix Module
open OAI.NumberTheory.Transcendence Cell PeriodBounds GeometricFamilies MarkedSystems
  IteratedPeriods IteratedPeriods.Etale Deep

variable {p : ℕ} [Fact p.Prime] {q : ℕ} {i : ℤ}

def Shift {W Z : Type 1} [AddCommGroup W] [AddCommGroup Z]
    [Module ℚ_[p] W] [Module ℚ_[p] Z] (q : ℕ) (u : Z →ₗ[ℚ_[p]] W) (g : Module.End ℚ_[p] W) :
    Prop := ∀ x, ∃ y, u y = g x - (q:ℚ_[p]) • x

def ShiftTower {W Z : ATower.{1} p} (q : ℕ) (u : Z.Hom W) (g : W.Hom W) : Prop :=
  Shift q u.rat g.rat

lemma shift_tower {W Z W' Z' : ATower.{1} p} {u : Z.Hom W} {g : W.Hom W}
    {u' : Z'.Hom W'} {g' : W'.Hom W'} (a : W.Hom W') (b : Z.Hom Z')
    (ha : ∀ n, Function.Bijective (a.f n)) (hb : ∀ n, Function.Bijective (b.f n))
    (ea : a.comp g = g'.comp a) (eb : a.comp u = u'.comp b)
    (h : ShiftTower q u' g') : ShiftTower q u g := by
  intro x
  obtain ⟨y,hy⟩ := h (a.rat x)
  obtain ⟨z,rfl⟩ := (b.rat_bijective hb).surjective y
  refine ⟨z,(a.rat_bijective ha).injective ?_⟩
  have e := congrArg ATower.Hom.rat ea
  have d := congrArg ATower.Hom.rat eb
  rw [ATower.Hom.comp_rat,ATower.Hom.comp_rat] at e d
  rw [map_sub,map_smul,← LinearMap.comp_apply,d,LinearMap.comp_apply,
    ← LinearMap.comp_apply (g := g.rat),e,LinearMap.comp_apply]
  exact hy

section
variable {S : Scheme.{0}} {x : S.GeomPt} {X Y : SFT S}
    {A B : SFT x.idx.sp} {a : SFT.Cart x.hom A X} {b : SFT.Cart x.hom B Y}
    {u : X ⟶ Y} {v : A ⟶ B}

def singleRoutes (comm : a.Comm b v u) : ShearRoutes (singleMap u) x :=
  ⟨leg a,leg b,singleMap v,Along.comm_singleCart comm⟩

lemma pull_single (comm : a.Comm b v u) :
    (ordinaryTower a p i).comp ((singleRoutes comm).pull p i) =
      (Et.pullTower p i v.hom).comp (ordinaryTower b p i) :=
  singleEtTowerX_pullEtTowerX (SFT.forget x.idx.sp) p i v

lemma boundary_single (comm : a.Comm b v u) (g : EtEmbedding x x)
    (h : LisseCohomology (single X))
    (test : Shift q (Et.pullQ p i v.hom) (action a g p i)) :
    ShiftTower q ((singleRoutes comm).pull p i)
      (h.transportTower p i (leg a) (leg a) g.path) :=
  shift_tower (ordinaryTower a p i) (ordinaryTower b p i) (tower_bij a p i) (tower_bij b p i)
    (transport_single a g h p i) (pull_single comm) test
end

section
variable {W Z : Type 1} [AddCommGroup W] [AddCommGroup Z] [Module ℚ_[p] W] [Module ℚ_[p] Z]
    {m r : Type} [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r]
    {u : Z →ₗ[ℚ_[p]] W} {g : Module.End ℚ_[p] W} {G : Matrix m m ℚ_[p]}
    {U : Matrix m r ℚ_[p]} {c : m → W} {d : r → Z}

omit [DecidableEq r] in
lemma shift_matrix (hc : FormsBasis ℚ_[p] c) (hd : FormsBasis ℚ_[p] d)
    (e : Expresses U (u ∘ d) c) (a : Expresses G (g ∘ c) c) (h : Shift q u g) :
    ∃ A : Matrix r m ℚ_[p], U * A = G - (q:ℚ_[p]) • (1 : Matrix m m ℚ_[p]) := by
  choose y hy using fun j => h (c j)
  let A := hd.basis.toMatrix y
  have ba : Expresses A y d := hd.coe_basis ▸ Expresses.basis hd.basis y
  have xy := (ba.map u).trans e
  refine ⟨A,xy.unique ?_ hc.linearIndependent⟩
  constructor
  intro j
  rw [hy,show g (c j) = _ from a.eq j]
  simp only [Matrix.sub_apply,Matrix.smul_apply,sub_smul,Finset.sum_sub_distrib]
  simp [Matrix.one_apply,ite_smul]

end

end JSP1045.FrobWeight
#print axioms JSP1045.FrobWeight.shift_matrix
#print axioms JSP1045.FrobWeight.boundary_single
