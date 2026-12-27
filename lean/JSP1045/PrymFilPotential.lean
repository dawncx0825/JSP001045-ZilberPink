import JSP1045.PrymFilNodeClass
import JSP1045.PrymNormalizeGraph
import JSP1045.PrymNodeRoots

/-! Singular cochains adapted to two patches on a split nodal curve.
The primitives are allowed to be arbitrary functions, so no vanishing
order is required from the rational interpolation polynomial. -/
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 310000
namespace JSP1045.Prym.Central
open AlgebraicGeometry CategoryTheory Function Set
open OAI.NumberTheory.Transcendence Betti Cx Cell
local notation "η" => algebraMap ℚ ℂ
local notation "onec" X:arg => (cochain ℂ X).E 1

private lemma on_sheet {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (z : cohom ℚ Y 1) (hz : pullH ℚ f 1 z = 0)
    (c : onec Y) (hc : (cochain ℂ Y).Cycle c)
    (eq : (cochain ℂ Y).cl c = (Betti.post Y (η).toAddMonoidHom).H 1 z) :
    ∃ k : X → ℂ, ∀ {x y : X} (p : Path x y), pathEval (p.map f.continuous) c = k y - k x := by
  have bd := bdry_of_pathEval_loops (hc.map (Betti.pull ℂ f)) (by
    intro x p
    rw [pathEval_pull,← loopValue_cl _ hc,eq,loopValue_post,← loopValue_pull]
    rw [pullH_apply] at hz
    rw [hz,map_zero,map_zero])
  obtain ⟨b,hb⟩ := bd.exists_d_eq (i := 0) (by decide)
  exact ⟨evalZero b,fun {_ _} p => by rw [← pathEval_pull,← hb,pathEval_d]⟩

private lemma shift_cl {X : Type} [TopologicalSpace X] (z : onec X)
    (hz : (cochain ℂ X).Cycle z) (k : X → ℂ) :
    ∃ c : onec X, (cochain ℂ X).Cycle c ∧ (cochain ℂ X).cl c = (cochain ℂ X).cl z ∧
      ∀ {x y : X} (p : Path x y), pathEval p c = pathEval p z + (k y - k x) := by
  let b : (cochain ℂ X).E 0 := evalZero.symm k
  refine ⟨z + (cochain ℂ X).d (by decide) b,hz.add (cycle_d ..),?_,?_⟩
  · rw [cl_add hz (cycle_d ..),cl_d,add_zero]
  intro x y p
  rw [map_add,pathEval_d,show evalZero b = k from AddEquiv.apply_symm_apply _ _]

variable {T : Scheme.{0}} {X : SFT T} {L : X.X.Line} {a : X.X.Raw}
    (D : DoubleCover L (a^2)) (ha : L.Reg a) (s : T.pt ℂ)
local notation "R" => (right (X := X) D ha).an s
local notation "L₀" => (left (X := X) D ha).an s
local notation "N" => (nodes (X := X) D ha).pt s
local notation "Y" => (total (X := X) D ha).pt s
local notation "g" => (glue (X := X) D ha).an s

lemma same_at_node (x : X.pt s) (e : L₀ x = R x) : ∃ i : N, g i = x := by
  have h : (bottom D ha).pt x.val = (top D ha).pt x.val := congrArg Subtype.val e
  let u := (square D ha).ptLift x.val x.val h
  have eq : (node D ha).pt u = x.val := (square D ha).ptLift_fst _ _ h
  have hu : (nodes (X := X) D ha).π.pt u = s := by
    change (node D ha ≫ X.π).pt u = _
    rw [Scheme.pt.pt_comp,eq,x.prop]
  exact ⟨⟨u,hu⟩,Subtype.ext eq⟩

lemma extend_sheet (b k : X.pt s → ℂ) (agree : ∀ i : N, b (g i) = k (g i)) :
    ∃ v : Y → ℂ, ∀ x, v (R x) = b x ∧ v (L₀ x) = k x := by
  classical
  let π := (proj (X := X) D ha).an s
  have pr (x : X.pt s) : π (R x) = x := by
    apply Subtype.ext
    change D.p.pt ((top D ha).pt x.val) = x.val
    rw [← Scheme.pt.pt_comp,top_p,Scheme.pt.pt_id]
  have pl (x : X.pt s) : π (L₀ x) = x := by
    apply Subtype.ext
    change D.p.pt ((bottom D ha).pt x.val) = x.val
    rw [← Scheme.pt.pt_comp,bottom_p,Scheme.pt.pt_id]
  refine ⟨fun x => if x ∈ range R then b (π x) else k (π x),fun x => ?_⟩
  dsimp only
  refine ⟨by rw [if_pos (mem_range_self x),pr],?_⟩
  rw [pl]
  split
  · next m =>
      obtain ⟨y,e⟩ := m
      have h := congrArg π e
      rw [pl,pr] at h
      subst y
      obtain ⟨i,rfl⟩ := same_at_node (X := X) D ha s x e.symm
      exact agree i
  rfl

variable [PathConnectedSpace (X.pt s)] [Nonempty ((nodes (X := X) D ha).pt s)]
    [DiscreteTopology ((nodes (X := X) D ha).pt s)]
    (χ : (nodes (X := X) D ha).pt s → ℚ) (α β : X.pt s → ℂ)
    (hα : ∀ i : (nodes (X := X) D ha).pt s, α ((glue (X := X) D ha).an s i) = (algebraMap ℚ ℂ) (χ i))
    (hβ : ∀ i : (nodes (X := X) D ha).pt s, β ((glue (X := X) D ha).an s i) = (algebraMap ℚ ℂ) (χ i))

def node_complex : cohom ℂ Y 1 :=
  (Betti.post Y (η).toAddMonoidHom).H 1 (into (X := X) D ha s (nodeClass (X := X) D ha s χ))

lemma node_complex_value {i j : N} (p : Path (g i) (g j)) :
    loopValue (across (X := X) D ha s p) (node_complex (X := X) D ha s χ) = η (2 * (χ j - χ i)) := by
  rw [node_complex,loopValue_post,node_value] <;> rfl

private lemma primitives (c : onec Y) (hc : (cochain ℂ Y).Cycle c)
    (eq : (cochain ℂ Y).cl c = node_complex (X := X) D ha s χ) :
    ∃ r l : X.pt s → ℂ,
      (∀ {x y : X.pt s} (p : Path x y),
        pathEval (p.map (R).continuous) c = r y - r x ∧
        pathEval (p.map (L₀).continuous) c = l y - l x) ∧
      ∀ i, r (g i) - l (g i) = 2 * η (χ i) := by
  let z := into (X := X) D ha s (nodeClass (X := X) D ha s χ)
  have kr : pullH ℚ R 1 z = 0 := by unfold z; rw [right_into,node_forget,map_zero]
  have kl : pullH ℚ L₀ 1 z = 0 := by
    have e : right (X := X) D ha ≫ switch (X := X) D ha = left (X := X) D ha := by apply SFT.Hom.ext';rfl
    have neg := ((into_spec (X := X) D ha s).2 z).mp ⟨_,rfl⟩
    rw [← e,SFT.comp_an,pullH_comp_apply,neg,map_neg,kr,neg_zero]
  obtain ⟨r,hr⟩ := on_sheet R z kr c hc eq
  obtain ⟨l,hl⟩ := on_sheet L₀ z kl c hc eq
  obtain ⟨i⟩ := (inferInstance : Nonempty N)
  let a₀ := r (g i) - l (g i) - 2 * η (χ i)
  refine ⟨fun x => r x - a₀,l,fun {x y} p => ⟨by dsimp only;rw [hr];ring,hl p⟩,?_⟩
  intro j
  dsimp only
  let p := PathConnectedSpace.somePath (g i) (g j)
  have b := node_complex_value (X := X) D ha s χ p
  rw [← eq,loopValue_cl _ hc,across,pathEval_trans hc,pathEval_symm hc,outPath,
    pathEval_cast,hr,hl,map_mul,map_sub,map_ofNat] at b
  unfold a₀
  linear_combination b

include hα hβ in
theorem node_pair :
    ∃ (c d : onec Y) (j : Y → ℂ),
      (cochain ℂ Y).Cycle c ∧ (cochain ℂ Y).Cycle d ∧
      (cochain ℂ Y).cl c = node_complex (X := X) D ha s χ ∧
      (cochain ℂ Y).cl d = node_complex (X := X) D ha s χ ∧
      (∀ x y : X.pt s, ∀ p : Path x y,
        pathEval (p.map (R).continuous) c = α y - α x ∧
        pathEval (p.map (L₀).continuous) c = α x - α y ∧
        pathEval (p.map (R).continuous) d = β y - β x ∧
        pathEval (p.map (L₀).continuous) d = β x - β y) ∧
      (∀ x y : Y, ∀ p : Path x y, pathEval p c - pathEval p d = j y - j x) ∧
      (∀ x, j (R x) = α x - β x ∧ j (L₀ x) = β x - α x) := by
  obtain ⟨w,hw,eq⟩ := Cx.cl_surj (node_complex (X := X) D ha s χ)
  obtain ⟨r,l,values,diff⟩ := primitives (X := X) D ha s χ w hw eq
  have lift (f : X.pt s → ℂ) (hf : ∀ i, f (g i) = η (χ i)) :=
    extend_sheet (X := X) D ha s (fun x => f x - r x) (fun x => - f x - l x)
      (fun i => by rw [hf];linear_combination - diff i)
  obtain ⟨u,hu⟩ := lift α hα
  obtain ⟨v,hv⟩ := lift β hβ
  obtain ⟨c,hc,ec,mc⟩ := shift_cl w hw u
  obtain ⟨d,hd,ed,md⟩ := shift_cl w hw v
  refine ⟨c,d,fun z => u z - v z,hc,hd,ec.trans eq,ed.trans eq,?_,?_,?_⟩
  all_goals try dsimp only
  · intro x y p
    rw [mc,md,mc,md,(values p).1,(values p).2,(hu x).1,(hu y).1,(hu x).2,(hu y).2,
      (hv x).1,(hv y).1,(hv x).2,(hv y).2]
    exact ⟨by abel,by abel,by abel,by abel⟩
  · intro x y p
    rw [mc,md]
    abel
  intro x
  rw [(hu x).1,(hv x).1,(hu x).2,(hv x).2]
  exact ⟨by abel,by abel⟩

end JSP1045.Prym.Central
#print axioms JSP1045.Prym.Central.node_pair
