import JSP1045.PinkClassProof

/-! Choose a single level at which every connected component can use its
own preassigned arithmetic chart. The chart levels need not agree even
for different base points of the same datum. -/
noncomputable section
namespace JSP1045.PinkBridge
open Set Topology Filter OAI.AlgebraicGeometry.ZilberPink AG Pink
open OAI.NumberTheory.Transcendence Groups Analytic
open _root_.AlgebraicGeometry

structure Branch (m : PointedDomain) where
  level : m.Level
  Y : Type
  [varInst : Var Y]
  smooth : Smooth (model Y).π
  qp : IsQuasiProjective (model Y).π
  f : m.dom → Y
  imm (u : m.dom) : HolImmersionAt f u
  inv (g) : g ∈ m.Gamma level → ∀ u, f (m.act g u) = f u
  compact (C : Set Y) : IsCompact C → ∃ L : Set m.dom, IsCompact L ∧
    ∀ u, f u ∈ C → ∃ g ∈ m.Gamma level, m.act g u ∈ L

attribute [instance] Branch.varInst

abbrev Branches := ∀ m : PointedDomain, Branch m
variable {D : Datum}

def Aligned (B : Branches) (J : D.Level) (a : D.P.af) (x : D.X) :=
  ∀ k ∈ J.val, a * k * a⁻¹ ∈ (B ⟨D,x⟩).level.val

lemma aligned_invariant (B : Branches) (J : D.Level) (a : D.P.af) (x : D.X)
    (h : Aligned B J a x) (u v : ↥(connectedComponent x))
    (e : sheet J a x u = sheet J a x v) : (B ⟨D,x⟩).f u = (B ⟨D,x⟩).f v := by
  let m := PointedDomain.mk D x
  obtain ⟨g,eg,hg⟩ := (proj_eq J u.val v.val a a).mp e
  have gm : g.val ∈ m.moves :=
    (m.moves_iff (D.rationalLift g) u).mpr (eg.symm ▸ v.property)
  have ga : g.val ∈ m.Gamma (B m).level :=
    ⟨gm,g,show D.P.diag g ∈ (B m).level.val from by
      simpa only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left] using h _ hg,rfl⟩
  have ev : m.act g.val u = v := Subtype.ext ((PointedDomain.act_val gm u).trans eg)
  exact ((B m).inv _ ga u).symm.trans (congrArg (B m).f ev)

lemma branch_compact (B : Branches) (J : D.Level) (a : D.P.af) (x : D.X)
    (C : Set (B ⟨D,x⟩).Y) (hc : IsCompact C) :
    ∃ L : Set ↥(connectedComponent x), IsCompact L ∧
      ∀ u, (B ⟨D,x⟩).f u ∈ C → ∃ v ∈ L, sheet J a x v = sheet J a x u := by
  let m := PointedDomain.mk D x
  let A := B m
  obtain ⟨L,cL,hl⟩ := A.compact C hc
  let F (p : D.P.af × m.dom) := sheet J (p.1 * a) x p.2
  have cf : Continuous F := (quotient D J).continuous.comp
    ((continuous_fst.mul continuous_const).prodMk (continuous_subtype_val.comp continuous_snd))
  obtain ⟨W,cW,hw⟩ := compact_lift J a x _ ((A.level.property.1.prod cL).image cf)
  refine ⟨W,cW,fun u hu => hw u ?_⟩
  obtain ⟨g,⟨gm,k,hk,rfl⟩,hv⟩ := hl u hu
  refine ⟨(D.P.diag k,m.act k.val u),⟨hk,hv⟩,?_⟩
  exact ((proj_eq J ..).mpr ⟨k,(PointedDomain.act_val gm u).symm,by
    rw [mul_assoc,inv_mul_cancel]; exact J.val.one_mem⟩).symm



/-- Two sheets meeting each other have the same image. Index once by each
image and choose a representative of it. -/
private theorem reindex_branches {I : Type} [Finite I] (J : D.Level)
    (a : I → D.P.af) (x : I → D.X)
    (cover : ∀ z, ∃ i u, sheet J (a i) (x i) u = z) :
    ∃ (R : Type) (_ : Finite R) (r : R → I),
      (∀ z, ∃ i u, sheet J (a (r i)) (x (r i)) u = z) ∧
      ∀ i j u v, sheet J (a (r i)) (x (r i)) u = sheet J (a (r j)) (x (r j)) v → i = j := by
  let S := fun i => range (sheet J (a i) (x i))
  have eq (i) (z) (hz : z ∈ S i) : S i = connectedComponent z := by
    have : ConnectedSpace ↥(connectedComponent (x i)) := (PointedDomain.mk D (x i)).connected
    have cl : IsClopen (S i) := ⟨sheet_closed J (a i) (x i),(sheet_open J (a i) (x i)).isOpen_range⟩
    exact Set.Subset.antisymm
      ((isConnected_range (sheet_continuous J (a i) (x i))).2.subset_connectedComponent hz)
      (cl.connectedComponent_subset hz)
  choose r hr using (fun s : ↥(range S) => s.property)
  refine ⟨↥(range S),inferInstance,r,?_,?_⟩
  · intro z
    obtain ⟨i,u,e⟩ := cover z
    refine ⟨⟨S i,mem_range_self i⟩,?_⟩
    change z ∈ S _
    rw [hr]
    exact ⟨u,e⟩
  · intro i j u v e
    apply Subtype.ext
    rw [← hr i,← hr j]
    exact (eq _ _ ⟨u,e⟩).trans (eq _ _ ⟨v,rfl⟩).symm


structure Partition (B : Branches) (D : Datum) where
  J : D.Level
  I : Type
  [finite : Finite I]
  a : I → D.P.af
  x : I → D.X
  aligned (i) : Aligned B J (a i) (x i)
  cover : ∀ z, ∃ i u, sheet J (a i) (x i) u = z
  disjoint : ∀ i j u v, sheet J (a i) (x i) u = sheet J (a j) (x j) v → i = j

attribute [instance] Partition.finite

theorem partition (B : Branches) (D : Datum) : Nonempty (Partition B D) := by
  let K : D.Level := Classical.arbitrary D.P.Level
  obtain ⟨I,fin,a,x,cov,_⟩ := representatives K (adelic_finite D K)
  let N (i : I) : D.Level := ⟨_, (B ⟨D,x i⟩).level.property.conj (a i)⟩
  have nb : (⋂ i, ((N i).val : Set D.P.af)) ∈ 𝓝 1 :=
    iInter_mem.mpr fun i => (N i).nhds
  obtain ⟨C,hC⟩ := QGrp.exists_small nb
  obtain ⟨J,_,jk,jc,nj⟩ := shrink_normal K C
  obtain ⟨T,hT⟩ := finite_sheets jk
  let R := I × ↥T
  let b (r : R) := a r.1 * r.2.val.val
  let y (r : R) := x r.1
  have align (r : R) : Aligned B J (b r) (y r) := by
    intro k hk
    have hn := nj (r.2.val⁻¹) _ hk
    have t := mem_iInter.mp (hC (jc hn)) r.1
    change a r.1 * (r.2.val.val⁻¹⁻¹ * k * r.2.val.val⁻¹) * (a r.1)⁻¹ ∈
      (B ⟨D,x r.1⟩).level.val at t
    simpa only [b,y,inv_inv,mul_inv_rev,mul_assoc] using t
  have cover (z) : ∃ r u, sheet J (b r) (y r) u = z := by
    obtain ⟨i,u,e⟩ := cov (forgetLevel jk z)
    have hz : z ∈ forgetLevel jk ⁻¹' {proj D K (a i) u.val} := e.symm
    rw [hT] at hz
    obtain ⟨k,hk,ek⟩ := hz
    exact ⟨(i,⟨k,hk⟩),u,ek⟩
  obtain ⟨S,fs,r,cr,dr⟩ := reindex_branches J b y cover
  exact ⟨{ J := J, I := S, finite := fs, a := b ∘ r, x := y ∘ r
           aligned := fun i => align (r i), cover := cr, disjoint := dr }⟩

end JSP1045.PinkBridge
open JSP1045.PinkBridge
#print axioms aligned_invariant
#print axioms branch_compact
#print axioms partition
