import OAI.NumberTheory.Transcendence.Exponential.Siegel.Inversion

/-! Integral symplectic row operations, retaining the theta multiplier
and its norm in both directions. -/
noncomputable section
namespace JSP1045.Jacobi.Sp
open Matrix OAI.NumberTheory.Transcendence.Exponential.Siegel
open scoped Matrix.Norms.Elementwise
variable {g : ℕ}
abbrev Vec (g : ℕ) := Idx g → ℤ
def x (v : Vec g) := fstV v
def y (v : Vec g) := sndV v
def act (P : Gamma g) (v : Vec g) := P.val *ᵥ v
def e (i : Idx g) : Vec g := Pi.single i 1
abbrev a (i : Fin g) := e (.inl i)
abbrev b (i : Fin g) := e (.inr i)
def ω (v w : Vec g) := v ⬝ᵥ J (Fin g) ℤ *ᵥ w

lemma vec_ext {v w : Vec g} (h : ∀ i, x v i = x w i) (k : ∀ i, y v i = y w i) : v = w :=
  funext fun i => Sum.rec h k i

@[simp] lemma ax (i j : Fin g) : x (a i) j = if j = i then 1 else 0 := by
  simp [x,a,e,fstV,Pi.single_apply,eq_comm]
@[simp] lemma ay (i j : Fin g) : y (a i) j = 0 := by simp [y,a,e,sndV]
@[simp] lemma bx (i j : Fin g) : x (b i) j = 0 := by simp [x,b,e,fstV]
@[simp] lemma by' (i j : Fin g) : y (b i) j = if j = i then 1 else 0 := by
  simp [y,b,e,sndV,Pi.single_apply,eq_comm]

lemma omega_a (i : Fin g) (w : Vec g) : ω w (a i) = y w i := by
  rw [ω,pair_blocks]
  simp [dotProduct,sndV,fstV,a,e,Pi.single_apply,eq_comm,y]
lemma omega_b (i : Fin g) (w : Vec g) : ω w (b i) = -x w i := by
  rw [ω,pair_blocks]
  simp [dotProduct,sndV,fstV,b,e,Pi.single_apply,eq_comm,x]
lemma omega_act (P : Gamma g) (v w : Vec g) : ω (act P v) (act P w) = ω v w := by
  rw [ω,act,act,pull_dot,mulVec_mulVec,mulVec_mulVec,SymplecticGroup.mem_iff'.mp P.property]; rfl
@[simp] lemma act_mul (P Q : Gamma g) (v : Vec g) : act (P*Q) v = act P (act Q v) :=
  (mulVec_mulVec ..).symm
@[simp] lemma act_one (v : Vec g) : act 1 v = v := one_mulVec _
lemma act_ext {P Q : Gamma g} (h : ∀ v, act P v = act Q v) : P = Q :=
  Subtype.ext (Matrix.ext_of_mulVec_single fun i => h (e i))

def ValidMove (P : Gamma g) := ∀ {τ}, IsSiegel τ → Good τ P
lemma ValidMove.mul {P Q : Gamma g} (p : ValidMove P) (q : ValidMove Q) : ValidMove (P*Q) :=
  fun h => (p h).trans (q (P.siegel h)) h

def moves (S : Set (Fin g)) : Submonoid (Gamma g) where
  carrier := {P | ValidMove P ∧ ValidMove P⁻¹ ∧ ∀ i ∈ S, act P (a i) = a i ∧ act P (b i) = b i}
  one_mem' := ⟨fun {_} _ => Good.one _,by rw [inv_one]; exact fun {_} _ => Good.one _,by simp⟩
  mul_mem' := by
    rintro P Q ⟨h,k,r⟩ ⟨h',k',s⟩
    refine ⟨h.mul h',by rw [_root_.mul_inv_rev]; exact k'.mul k,fun i hi => ?_⟩
    rw [act_mul,act_mul,(s i hi).1,(s i hi).2]; exact r i hi

variable {S : Set (Fin g)}
lemma shrink {T : Set (Fin g)} (h : S ⊆ T) : moves T ≤ moves S :=
  fun _ p => ⟨p.1,p.2.1,fun i hi => p.2.2 i (h hi)⟩

lemma flip_x (i : Fin g) (v : Vec g) (j : Fin g) :
    x (act (Gamma.flip i) v) j = if j = i then y v i else x v j := by
  simp [act,x,y,fstV,sndV,Gamma.flip,fromBlocks_mulVec,sub_mulVec,neg_mulVec,single_mulVec]
  split <;> simp_all
lemma flip_y (i : Fin g) (v : Vec g) (j : Fin g) :
    y (act (Gamma.flip i) v) j = if j = i then -x v i else y v j := by
  simp [act,x,y,fstV,sndV,Gamma.flip,fromBlocks_mulVec,sub_mulVec,neg_mulVec,single_mulVec]
  split <;> simp_all

lemma flip_mem {i : Fin g} (hi : i ∉ S) : Gamma.flip i ∈ moves S := by
  let F := Gamma.flip i
  have f : ValidMove F := fun {_} h => Good.flip i h
  have r : F⁻¹ = (F * F) * F := by
    apply inv_eq_of_mul_eq_one_right
    apply act_ext
    intro v
    apply vec_ext <;> intro j <;> by_cases h : j = i <;>
      simp [F,flip_x,flip_y,h]
  refine ⟨f,by change ValidMove F⁻¹; rw [r]; exact ValidMove.mul (ValidMove.mul f f) f,fun j hj => ?_⟩
  have n : i ≠ j := fun e => hi (e.symm ▸ hj)
  constructor <;> apply vec_ext <;> intro k <;> by_cases h : k = i <;> simp [flip_x,flip_y,h,n]

lemma shift_x {T : Matrix (Fin g) (Fin g) ℤ} (h : T.IsSymm) (v : Vec g) :
    x (act (Gamma.shift h) v) = x v := by
  ext; simp [x,act,Gamma.shift,shear,fromBlocks_mulVec,fstV]
lemma shift_y {T : Matrix (Fin g) (Fin g) ℤ} (h : T.IsSymm) (v : Vec g) :
    y (act (Gamma.shift h) v) = T *ᵥ x v + y v := by
  ext; simp [x,y,act,Gamma.shift,shear,fromBlocks_mulVec,fstV,sndV]

lemma shift_mem {T : Matrix (Fin g) (Fin g) ℤ} (h : T.IsSymm)
    (ht : ∀ j ∈ S, ∀ i, T i j = 0) : Gamma.shift h ∈ moves S := by
  have e : (Gamma.shift h)⁻¹ = Gamma.shift h.neg := by
    apply inv_eq_of_mul_eq_one_right
    apply act_ext
    intro v
    apply vec_ext <;> intro j <;> simp [shift_x,shift_y,neg_mulVec]
  refine ⟨fun {_} h' => Good.shift h' h,by rw [e]; exact fun {_} h' => Good.shift h' h.neg,
    fun j hj => ?_⟩
  have ea : x (a j) = Pi.single j 1 := by ext k; simp [Pi.single_apply,eq_comm]
  have eb : x (b j) = 0 := by ext; simp
  constructor <;> apply vec_ext <;> intro k <;>
    simp [shift_x,shift_y,ea,eb,mulVec_single_one,ht j hj]
end JSP1045.Jacobi.Sp
