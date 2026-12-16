import Real0t
import Shift0t
import Algebra0t
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Time0t
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack Time0s EndW0r
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 80000000
set_option maxRecDepth 85000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}


def Shape (h : Ready u m) (r : Remaining) (O : ValuationSubring K)
    (co : ConstantsIn O) (Y : ResidueField O) : Prop :=
  let a := putConstant co (m.a:ℂ)
  let c := a*putConstant co (m.b:ℂ)
  let l := putConstant co (m.lam:ℂ)
  let p5 := putConstant co (r.K₀:ℂ)
  let p6 := putConstant co (r.p₂ 0:ℂ)
  let p7 := putConstant co (r.p₂ 1:ℂ)
  let p8 := putConstant co (r.p₂ 2:ℂ)
  ∃ κ R, Reduces O (k h) κ ∧ Reduces O (Z₀ h) R ∧ Y^2+a^2 = R*κ^2 ∧
    ((κ=0 ∧ Y≠0 ∧ W h∉O ∧ Y^2= -a^2 ∧ cubic a c l p6 p7 p8 Y R = 0) ∨
     (κ≠0 ∧ Reduces O (X h) 0 ∧ Reduces O (W h) (Y/κ^2) ∧
       unitLaw a c l p5 p6 p7 p8 Y (κ^2) R = 0))

theorem shape (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O)
    (reg : ∀ z∈intrinsic h, δ z/z∈O)
    (still : ∀ z∈intrinsic h, z∈O → Reduces O (δ z) 0)
    (ty : Transcendental ℂ (mass h)) {Y : ResidueField O} (hy : Reduces O (mass h) Y)
    (ik : k h∈O) : Shape h r O co Y := by
  letI : CharZero (ResidueField O) := co.characteristic
  let cst := fun a : ℝ => co.specialize (a:ℂ)
  have a : Reduces O (realInclusion m.a) _ := cst m.a
  have c : Reduces O (q68 h) _ := a.mul (cst m.b)
  have l : Reduces O (realInclusion m.lam) _ := cst m.lam
  have p5 : Reduces O (realInclusion r.K₀) _ := cst r.K₀
  have p6 : Reduces O (realInclusion (r.p₂ 0)) _ := cst (r.p₂ 0)
  have p7 : Reduces O (realInclusion (r.p₂ 1)) _ := cst (r.p₂ 1)
  have p8 : Reduces O (realInclusion (r.p₂ 2)) _ := cst (r.p₂ 2)
  obtain ⟨r0,s0,ρ,e1,e2,rd,rs⟩ := rates co reg still ty hy
  have ll : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mm := mass_mem h
  have mx := ll (first_coords h).2.2.2
  have ix : X h∈O := reg _ (ll (first_coords h).1)
  have get (z : K) (iz : z∈O) : ∃ a, Reduces O z a := ⟨_,Reduces.self (⟨_,iz⟩:O)⟩
  obtain ⟨x,hx⟩ := get _ ix
  obtain ⟨κ,hk⟩ := get _ ik
  have d := still _ mx ix
  have f := still _ (intrinsic_stable h _ mx) (as_member d)
  have D := still _ mm (as_member hy)
  have E := still _ (intrinsic_stable h _ mm) (as_member D)
  have F := still _ (intrinsic_stable h _ (intrinsic_stable h _ mm)) (as_member E)
  have a1 := readM1 co hy a l rd hx
  have a2 := readM2 co hy a c d l p7 rd rs hx
  have a3 := readM3 co D E F hy a c d f l p5 p6 p7 p8 (hk.pow 2) hx
  obtain ⟨R,hR,eq⟩ := monic a1 a2 a3 (actualNorm r rows e1 e2)
  have hr : Reduces O (Z₀ h) R := hR
  have top : K₀ h = Z₀ h*U₀ h := (div_mul_cancel₀ _ (pow_ne_zero 2 (inc_ne (curvature_nonzero h)))).symm
  have kt : Reduces O (K₀ h) _ := (hy.pow 2).add (a.pow 2)
  have lhs : Reduces O (K₀ h) (R*κ^2) := by rw [top];exact hr.mul (hk.pow 2)
  have cut := kt.unique lhs
  refine ⟨κ,R,hk,hr,cut,?_⟩
  have rate := rate_z co still e1 hy rd hx hr
  by_cases z : κ=0
  · rw [z,zero_pow (by decide : 2≠0)] at eq cut
    rw [mul_zero] at cut
    have na : putConstant co (m.a:ℂ) ≠ 0 :=
      (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
    have ny : Y≠0 := by
      intro hz
      rw [hz,zero_pow (by decide : 2≠0),zero_add] at cut
      exact pow_ne_zero 2 na cut
    refine .inl ⟨z,ny,?_,eq_neg_of_add_eq_zero_left cut,low _ _ _ _ _ _ _ _ _ _ _ _ cut rate rfl eq⟩
    intro mw
    rw [z] at hk
    have small := hk.pow 2
    rw [zero_pow (by decide : 2≠0)] at small
    have prod := smulW1f small mw
    exact ny (hy.unique prod)
  right
  have nz := pow_ne_zero 2 z
  have dx := (still _ (ll (first_coords h).1) ik).div hk z
  rw [zero_div] at dx
  have ew : W h = mass h / k h^2 := (mul_div_cancel_left₀ _ (pow_ne_zero _ (hk.nonzero z))).symm
  have x0 := hx.unique dx
  rw [x0] at eq
  have rel : R*ρ=0 := by
    have ee := lhs.mul rd
    rw [←e1] at ee
    have e := ee.unique D
    apply mul_right_cancel₀ nz
    rw [zero_mul,mul_right_comm,e]
  refine ⟨z,dx,by rw [ew];exact hy.div (hk.pow 2) nz,high _ _ _ _ _ _ _ _ _ _ _ _ rel ?_ eq⟩
  linear_combination (2*Y*ρ)*rel


end QSR.Integration.Ord.AxisField.Lower.Time0t

