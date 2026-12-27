import JSP1045.PinkJacobiRead

noncomputable section
namespace JSP1045.Jacobi
open OAI.NumberTheory.Transcendence Analytic Set
open OAI.AlgebraicGeometry.ZilberPink AG

variable {X I : Type} [TopologicalSpace X] [Plots X] {D : Reduction X}

section FiniteProduct
variable [Fintype I] {K : I → Type} {v : ∀ i, X → K i → ℂ} {x : X}

lemma tensor_ne {e : ∀ i, K i} (n : ∀ i, v i x (e i) ≠ 0) :
    tensor v x e ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => n i

lemma tensor_read [DecidableEq I] {e : ∀ i, K i} (n : tensor v x e ≠ 0)
    {y : (∀ i, K i) → ℂ} (h : ∀ j, tensor v x j = tensor v x e * y j)
    (i : I) : v i x (e i) ≠ 0 ∧ ∀ k, v i x k = v i x (e i) * y (Function.update e i k) := by
  let b (j : ∀ i, K i) := ∏ l ∈ Finset.univ.erase i, v l x (j l)
  have a (j : ∀ i, K i) : tensor v x j = v i x (j i) * b j :=
    (Finset.mul_prod_erase _ (fun l => v l x (j l)) (Finset.mem_univ i)).symm
  rw [a,mul_ne_zero_iff] at n
  refine ⟨n.1,fun k => mul_right_cancel₀ n.2 ?_⟩
  have c : b (Function.update e i k) = b e := Finset.prod_congr rfl fun l hl =>
    congrArg (v l x) (Function.update_of_ne (Finset.mem_erase.mp hl).1 _ _)
  have q := h (Function.update e i k)
  rw [a,a,c,Function.update_self,mul_right_comm _ (b e)] at q
  exact q

variable {Y : I → Type} [∀ i, Var (Y i)] {f : ∀ i, X → Y i}

def Presentation.pi (p : ∀ i, Presentation D (f i)) :
    Presentation D (fun x i => f i x) where
  idx := ∀ i, (p i).idx
  u := tensor (fun i => (p i).u)
  w := fun x => ∏ i, (p i).w x
  control := ControlData.product fun i => (p i).control
  frames := by rw [weighted_tensor]; exact Frames.product fun i => (p i).frames
  nz x := by
    choose e h using fun i => (p i).nz x
    exact ⟨e,tensor_ne h⟩
  read e := by
    classical
    choose g m a using fun i => (p i).read (e i)
    let l (i : I) (y : (∀ i, (p i).idx) → ℂ) (k : (p i).idx) := y (Function.update e i k)
    have ml (i) : Morph (l i) := Morph.pi fun k => morph_apply _
    refine ⟨fun y i => g i (l i y),Morph.pi (fun i => (m i).comp (ml i)),fun x n y h => ?_⟩
    exact funext fun i => a i x (tensor_read n h i).1 _ (tensor_read n h i).2
end FiniteProduct

variable {Y Z : Type} [Var Y] [Var Z] {f : X → Y} {g : X → Z}

def Presentation.pair (p : Presentation D f) (q : Presentation D g) :
    Presentation D (fun x => (f x,g x)) := by
  let T : Bool → Type := fun b => if b then Y else Z
  letI V : ∀ i, Var (T i) := fun
    | true => (inferInstance : Var Y)
    | false => (inferInstance : Var Z)
  let a : ∀ i, X → T i := fun | true => f | false => g
  let P : ∀ i, Presentation D (a i) := fun | true => p | false => q
  let l : (∀ i, T i) → Y × Z := fun y => (y true,y false)
  have h : Morph l := (morph_apply true).prodMk (morph_apply false)
  exact (Presentation.pi P).map h

structure Display (D : Reduction X) (f : X → Y) where
  ambient : Type
  [var : Var ambient]
  j : Y → ambient
  emb : Imm j
  data : Presentation D (j ∘ f)

attribute [instance] Display.var

def Display.pair (p : Display D f) (q : Display D g) :
    Display D (fun x => (f x,g x)) where
  ambient := p.ambient × q.ambient
  j := Prod.map p.j q.j
  emb := p.emb.prodMap q.emb
  data := p.data.pair q.data

def Display.pi [Fintype I] {U : I → Type} [∀ i, Var (U i)] {a : ∀ i, X → U i}
    (p : ∀ i, Display D (a i)) : Display D (fun x i => a i x) where
  ambient := ∀ i, (p i).ambient
  j := Pi.map fun i => (p i).j
  emb := imm_piMap fun i => (p i).emb
  data := Presentation.pi fun i => (p i).data

theorem Display.dim (p : Display D f) (x₀ : X) {d : ℕ} (dm : ∀ x : X, HasDim x d) :
    dimZ (range f) ≤ d := by
  rw [← p.emb.dimZ_image,← range_comp]
  exact p.data.dim x₀ dm

end JSP1045.Jacobi
#print axioms JSP1045.Jacobi.Presentation.pi
#print axioms JSP1045.Jacobi.Display.pair
#print axioms JSP1045.Jacobi.Display.dim
