import JSP1045.DirectFinite
import JSP1045.ArithUniformDetection
import JSP1045.GenericArea
import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.SafeRadius

/-! Finiteness in a chart for a family of semiabelian varieties. -/
noncomputable section
namespace JSP1045
open Set Module Matrix Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Groups
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.AG
open OAI.AlgebraicGeometry.ZilberPink.Period
open OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
open OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.Direct
open OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

variable {T : Tile} {r n : ℕ} {J : FI} {X : AffineSystem (T.ipow r)}
variable {Y : Set (T.Ext r J)} {P : Set (Set (T.Ext r J))}

def ask (X : AffineSystem (T.ipow r)) (J : FI) (n : ℕ) (e : TensorExpr)
    (Y Z : Set (T.Ext r J)) (j : X.patch) (z : T.Ext r J) : Question :=
  ⟨⟨T,r,X,e,J,n⟩,Y,Z,j,z,univ⟩

theorem finite_of_rigidity (l : Bridges) (good : X.Good) (tate : X.HasTate)
    (base : X.base = T.base r) (fin : Native Finished X)
    (inp : T.IntInput n Y)
    (data : ∀ Z ∈ P, Z ⊆ Y ∧ ZI Z ∧ ZC Z ∧ Defined Z)
    (rig : ∀ Z ∈ P, ∀ e j z, z ∈ Z → T.fst z ∈ X.U j → (ask X J n e Y Z j z).Rigid) :
    P.Finite := by
  obtain ⟨e,det⟩ := MumfordTate.Direct.sweep_exists X good tate
  obtain ⟨c,safe⟩ := exists_safe X good
  obtain ⟨m,hm⟩ := good.exists_size
  let s : Stage := ⟨T,r,X,e,J,n⟩
  let k := c + m + stock e + Fintype.card J + n
  apply (stage_finite l s k fin).subset
  intro Z hz
  obtain ⟨zy,iz,cz,dz⟩ := data Z hz
  obtain ⟨z,hz'⟩ := iz.nonempty
  have hbase : T.fst z ∈ X.base := by rw [base]; exact inp.subset (zy hz')
  obtain ⟨j,hj⟩ := good.cover _ hbase
  refine ⟨Y,j,z,univ,?_⟩
  change (ask X J n e Y Z j z).DirectRequest k
  exact {
    good := good
    base := base
    safe := fun t => (safe t).mono (show c ≤ k by unfold k; omega)
    sweep := det
    stock := show stock e ≤ k by unfold k; omega
    size := hm.mono (show m ≤ k by unfold k; omega)
    card := show Fintype.card J ≤ k by unfold k; omega
    cost := show n ≤ k by unfold k; omega
    input := inp
    subY := zy
    irr := iz
    closed := cz
    defined := dz
    point := ⟨hz',hj⟩
    mem := mem_univ _
    isOpen := isOpen_univ
    rigid := rig Z hz e j z hz' hj }

theorem finite_of_fibre_charts {B : Type}
    [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    (l : Bridges) (good : X.Good) (tate : X.HasTate) (base : X.base = T.base r)
    (fin : Native Finished X) (inp : T.IntInput n Y)
    (data : ∀ Z ∈ P, Z ⊆ Y ∧ ZI Z ∧ ZC Z ∧ Defined Z)
    (b : T.Ext r J →L[ℂ] B)
    (chart : ∀ Z ∈ P, ∀ e j z, z ∈ Z → T.fst z ∈ X.U j →
      ∀ w, GenericPoint Z w → T.fst w ∈ X.U j →
      Nonempty (FibreChart (ask X J n e Y Z j z) b w)) :
    P.Finite := by
  apply finite_of_rigidity l good tate base fin inp data
  intro Z hz e j z h h'
  exact generic_rigidity b good (chart Z hz e j z h h')

end JSP1045
