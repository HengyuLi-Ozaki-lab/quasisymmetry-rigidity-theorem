import Assembly77
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 270000
set_option maxRecDepth 9000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K}
 {η : K}

/-- Well-definedness for any fixed weight, by stability of the vanishing ideal. -/
theorem Pair74.unique79 {h : Ready u m} (g : Tangent69 h O η)
    {N : K} {x d e : ResidueField O}
    (p : Pair74 h O η N x d) (q : Pair74 h O η N x e) : d = e := by
  apply sub_eq_zero.mp
  rw [sub_eq_add_neg]
  exact (p.add (negPair74 q)).zero g (add_neg_cancel _)

/-- The residue subfield of the intrinsic field, using only integral representatives. -/
noncomputable def residueField79 (co : ConstantsIn O) :
    letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
    IntermediateField ℂ (ResidueField O) :=
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  { carrier := {x | ∃ z ∈ intrinsic h, Reduces O z x}
    zero_mem' := ⟨0,zero_mem _,Reduces.zero O⟩
    one_mem' := ⟨1,one_mem _,Reduces.one O⟩
    add_mem' := by
      rintro _ _ ⟨z,hz,p⟩ ⟨t,ht,q⟩
      exact ⟨z+t,add_mem hz ht,p.add q⟩
    mul_mem' := by
      rintro _ _ ⟨z,hz,p⟩ ⟨t,ht,q⟩
      exact ⟨z*t,mul_mem hz ht,p.mul q⟩
    inv_mem' := by
      rintro x ⟨z,hz,p⟩
      by_cases nx : x = 0
      · rw [nx,inv_zero]
        exact ⟨0,zero_mem _,Reduces.zero O⟩
      exact ⟨z⁻¹,inv_mem hz,p.inv nx⟩
    algebraMap_mem' := fun c => ⟨_,(intrinsic h).algebraMap_mem c,co.specialize c⟩ }

/-- The operator ηδ descends to the actual residue subfield. -/
theorem residue_D79 (co : ConstantsIn O) (g : Tangent69 h O η) :
    letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
    ∃ (L : IntermediateField ℂ (ResidueField O)) (D : Derivation ℂ L L),
      (∀ x, x ∈ L ↔ ∃ z ∈ intrinsic h, Reduces O z x) ∧
      (∀ x : L, Pair74 h O η 1 (x:ResidueField O) (D x:ResidueField O)) := by
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  let L := residueField79 h co
  have lifts : ∀ x : L, ∃ y : L, Pair74 h O η 1 x y := by
    intro x
    obtain ⟨z,hz,p⟩ : ∃ z ∈ intrinsic h, Reduces O z x := x.property
    let t : O := ⟨_, g.regular z hz (Fast.as_member p)⟩
    have y : Reduces O (η*δ z) (residue O t) := Reduces.self t
    have mem : residue O t ∈ L :=
      ⟨_,mul_mem g.inside (intrinsic_stable h _ hz),y⟩
    exact ⟨⟨_,mem⟩,z,hz,by rw [one_mul];exact p,by rw [one_mul];exact y⟩
  choose d hd using lifts
  have eq (x y : L) (q : Pair74 h O η 1 x y) : d x = y :=
    Subtype.ext (Pair74.unique79 g (hd x) q)
  let D : Derivation ℂ L L := {
    toFun := d
    map_add' := fun x y => eq _ _ ((hd x).add (hd y))
    map_smul' := by
      intro c x
      apply eq
      have q := (Pair74.cst (h:=h) (η:=η) co c).times (hd x)
      rw [mul_zero,add_zero] at q
      exact q
    map_one_eq_zero' := by
      apply eq
      have q := Pair74.cst (h:=h) (η:=η) co 1
      rw [map_one] at q
      exact q
    leibniz' := fun x y => eq _ _ ((hd x).times (hd y)) }
  exact ⟨L,D,fun _ => Iff.rfl,hd⟩

end QSR.Integration.Ord.AxisField.Lower

