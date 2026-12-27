import JSP1045.PinkCharts
import JSP1045.PinkFullTower

/-! A sufficient coordinate test. There are no algebraic structures on the
double quotients in these hypotheses, nor algebraic lifts of datum maps. -/
noncomputable section
namespace JSP1045.PinkBridge
open Set Topology Filter OAI.AlgebraicGeometry.ZilberPink AG Pink
open OAI.NumberTheory.Transcendence Groups Analytic
open _root_.AlgebraicGeometry

variable {D : Datum} {K : D.Level}

structure Coordinates (D : Datum) (K : D.Level) where
  target : Type
  [varInst : Var target]
  smooth : Smooth (model target).π
  qp : IsQuasiProjective (model target).π
  f : Double D K → target
  I : Type
  [finite : Finite I]
  a : I → D.P.af
  x : I → D.X
  cover : ∀ z, ∃ i u, proj D K (a i) (u : ↥(connectedComponent (x i))).val = z
  disjoint : ∀ i j (u : ↥(connectedComponent (x i))) (v : ↥(connectedComponent (x j))),
    proj D K (a i) u.val = proj D K (a j) v.val → i = j
  immersion : ∀ i, ∀ u : ↥(connectedComponent (x i)),
    HolImmersionAt (fun t : ↥(connectedComponent (x i)) => f (proj D K (a i) t.val)) u
  proper : ∀ i, ∀ C : Set target, IsCompact C →
    ∃ L : Set ↥(connectedComponent (x i)), IsCompact L ∧
    ∀ u : ↥(connectedComponent (x i)), f (proj D K (a i) u.val) ∈ C →
      ∃ v ∈ L, proj D K (a i) v.val = proj D K (a i) u.val
  dimension : ∀ i, ∃ d, (∀ u : ↥(connectedComponent (x i)), HasDim u d) ∧
    dimZ (range fun u : ↥(connectedComponent (x i)) => f (proj D K (a i) u.val)) ≤ d

attribute [instance] Coordinates.varInst Coordinates.finite
abbrev Data := ∀ (D : Datum) (K : D.Level), DefinedOver.LevelNeat K.val → Coordinates D K

def Compatible (A : Data) : Prop :=
  ∀ {D E : Datum} (J : D.Level) (L : E.Level) (nj : DefinedOver.LevelNeat J.val)
    (nl : DefinedOver.LevelNeat L.val) (f : D.Hom E) (r : E.P.af),
    (∀ k ∈ J.val, r⁻¹ * f.φ.af k * r ∈ L.val) →
    ∃ R : ℕ → Set ((A D J nj).target × (A E L nl).target), (∀ i, ZK (R i)) ∧
      (∀ i z, {w | (z,w) ∈ R i}.Countable) ∧
      ∀ a x, ∃ i, ((A D J nj).f (proj D J a x),
        (A E L nl).f (proj E L (f.φ.af a * r) (f.map x))) ∈ R i

def Represents (A : Coordinates D K) (P : Pink.Space D K) : Prop :=
  ∃ b : P → A.target, Morph b ∧ (∀ y, (b ⁻¹' {y}).Finite) ∧
    ∀ a x, b (P.proj a x) = A.f (proj D K a x)

theorem maps_from_coordinates {A : Data} {N : NeatModels}
    (H : Compatible A) (R : ∀ D K nk, Represents (A D K nk) (N D K nk)) : NeatMaps N := by
  apply maps_of_correspondences (fun _ _ nk => charted_neat _ nk)
  intro D E J L nj nl f r hf
  obtain ⟨b,mb,_,eb⟩ := R D J nj
  obtain ⟨c,mc,fc,ec⟩ := R E L nl
  obtain ⟨T,ht,hc,hs⟩ := H J L nj nl f r hf
  let u := fun z : N D J nj × N E L nl => (b z.1,c z.2)
  have mu : Morph u := (mb.comp morph_fst).prodMk (mc.comp morph_snd)
  refine ⟨fun i => u ⁻¹' T i,fun i => (ht i).preimage mu,?_,?_⟩
  · intro i z
    refine ((hc i (b z)).biUnion (fun w _ => (fc w).countable)).mono ?_
    intro v hv
    exact mem_biUnion (show (b z,c v) ∈ T i from hv) (show v ∈ c ⁻¹' {c v} from rfl)
  · intro a x
    obtain ⟨i,hi⟩ := hs a x
    refine ⟨i,?_⟩
    change (b _,c _) ∈ T i
    rwa [eb,ec]

theorem full_tower_of_neat {N : NeatModels} (H : NeatMaps N) :
    ∃ R : Family, Covers N (spaces R) ∧ Graphs (spaces R) :=
  H.full_tower (fun _ _ nk => charted_neat _ nk)

end JSP1045.PinkBridge
#print axioms JSP1045.PinkBridge.maps_from_coordinates
#print axioms JSP1045.PinkBridge.full_tower_of_neat
