import PlaceN1o
import DiffN1o
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
open Polynomial in
theorem rootN1o {F : Type} [Field F] [Algebra ℂ F] {x : F} (alg : IsAlgebraic ℂ x) :
    ∃ q : ℂ, algebraMap ℂ F q = x := by
  have hi := alg.isIntegral
  have hq : (minpoly ℂ x).leadingCoeff = 1 := minpoly.monic hi
  have hd : (minpoly ℂ x).degree = 1 :=
    IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible hi)
  have a : aeval x (minpoly ℂ x) = 0 := minpoly.aeval ℂ x
  rw [eq_X_add_C_of_degree_eq_one hd,hq,C_1,one_mul,aeval_add,aeval_X,aeval_C,
    add_eq_zero_iff_eq_neg] at a
  exact ⟨-((minpoly ℂ x).coeff 0), (map_neg _ _).trans a.symm⟩

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}

theorem regularN1o (r : Remaining) (rows : FieldRows h r) (tw : Transcendental ℂ (W h))
    (base : ∀ z ∈ FW1g h, z∈O) (small : Reduces O (k h)⁻¹ 0)
    (reg : ∀ z ∈ intrinsic h, δ z / z ∈ O)
    (mx : X h∈O) (mu₀ : U h∈O) : Reduces O (U h) 0 := by
  have co : ConstantsIn O := fun z => base _ ((FW1g h).algebraMap_mem z)
  letI : CharZero (ResidueField O) := co.characteristic
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  have ww : W h ∈ FW1g h := IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self (0:Fin 1))
  let w := residue O (⟨_,base _ ww⟩ : O)
  have hw : Reduces O (W h) w := Reduces.self (⟨_,base _ ww⟩:O)
  have tr : Transcendental ℂ w⁻¹ := by
    intro alg
    obtain ⟨c,hc⟩ := rootN1o alg
    have hc' : putConstant co c⁻¹=w := by
      change putConstant co c=w⁻¹ at hc
      rw [map_inv₀,hc,inv_inv]
    have diff := hw.sub (co.specialize c⁻¹)
    rw [hc',sub_self] at diff
    have eq := sub_eq_zero.mp (injectW1f base (sub_mem ww ((FW1g h).algebraMap_mem c⁻¹)) diff)
    rw [eq] at tw
    exact tw (isAlgebraic_algebraMap _)
  have nw : w≠0 := by intro eq; rw [eq,inv_zero] at tr;exact tr isAlgebraic_zero
  let v := residue O (⟨_,mu₀⟩ : O)
  have hu : Reduces O (U h) v := Reduces.self (⟨_,mu₀⟩:O)
  by_cases nv : v=0
  · rwa [nv] at hu
  obtain ⟨_,_,jet⟩ := regular_xy68 h reg
  have datum (z : K) (m : z ∈ O) : ∃ a, Reduces O z a := ⟨_,Reduces.self (⟨z,m⟩ : O)⟩
  obtain ⟨x,hx⟩ := datum (X h) mx
  obtain ⟨y,hy⟩ := datum (y68 h) (jet 0).2
  obtain ⟨dx,hdx⟩ := datum (δ (X h)) (jet 1).1
  obtain ⟨dy,hdy⟩ := datum (δ (y68 h)) (jet 1).2
  obtain ⟨ddx,hddx⟩ := datum (δ (δ (X h))) (jet 2).1
  obtain ⟨ddy,hddy⟩ := datum (δ (δ (y68 h))) (jet 2).2
  obtain ⟨a,rr,g⟩ := faces68 h r rows co small reg hw hu hx hy hdx hdy hddx hddy nv rowG68
  obtain ⟨da,dda,dr⟩ := diff68 h co small reg hw hu hx hy hdx hdy hddy a rr
  let c := putConstant co (m.a:ℂ)*putConstant co (m.b:ℂ)
  have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mw : W h ∈ intrinsic h := l (first_coords h).2.1
  have mu : U h ∈ intrinsic h := l (first_coords h).2.2.1
  obtain ⟨mx,my,_⟩ := regular_xy68 h reg
  have q : q68 h ∈ intrinsic h :=
    mul_mem ((intrinsic h).algebraMap_mem _) ((intrinsic h).algebraMap_mem _)
  have rc : Reduces O (q68 h) c := (co.specialize (m.a:ℂ)).mul (co.specialize (m.b:ℂ))
  have cq : δ (q68 h) = 0 := by
    rw [q68,Derivation.leibniz,Derivation.map_algebraMap,Derivation.map_algebraMap,
      smul_zero,smul_zero,add_zero]
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have ru : Reduces O (δ (U h)) (v*(y-2*x)) := by
    rw [du68]
    exact hu.mul (hy.sub (two.mul hx))
  have rw' : Reduces O (δ (W h)) (-c-2*v-w^2) := by
    have er : Reduces O (error68 h) 0 := error_small68 h co small reg 0
    have rr := ((er.sub (two.mul hu)).sub rc).sub (hw.pow 2)
    rw [error68,add_sub_cancel_right,add_sub_cancel_right,add_sub_cancel_right] at rr
    convert rr using 1
    ring
  have nz := mul_ne_zero nv (pow_ne_zero 2 (inv_ne_zero nw))
  obtain ⟨py,px,f⟩ := scalarN1o nz (elim_scale_A68 nw a) (elim_scale_R68 nw rr)
    (elim_scale_DA68 nw da) (elim_scale_DDA68 nw dda) (elim_scale_DR68 nw dr) (elim_scale_G68 nw g)
  have d := transportN1o reg nw ⟨q68 h,q,rc,cq.symm ▸ Reduces.zero O⟩
    ⟨_,mw,hw,rw'⟩ ⟨_,mu,hu,ru⟩ py px f
  exfalso
  apply placeN1o (u:=v*(w⁻¹)^2) tr ((m.a:ℂ)*(m.b:ℂ))
  · rw [map_mul];exact f
  · rw [map_mul];exact d

end QSR.Integration.Ord.AxisField.Lower
