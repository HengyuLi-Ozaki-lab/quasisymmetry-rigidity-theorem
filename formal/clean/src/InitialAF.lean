import RawAF
import TopAF
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace LastAF
open FaceZ





open SmallAB Equal0v EqualAD ConstAE

theorem initial (r : Remaining) (rows : FieldRows h r) (g : TangentT1 h O)
    (co : ConstantsIn O) (mw : W h∈O) (sk : Reduces O (k h)⁻¹ 0)
    (mt : torque h / k h∈O) :
    Reduces O (k h*(label h r + readW0q h r codeR) + readW0q h r tailR) 0 ∧
    Reduces O (k h*readW0q h r codeH + readW0q h r tailH) 0 ∧
    Reduces O (k h*(expr h r + readW0q h r codeJ) + readW0q h r tailJ) 0 := by
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have z : (k h)⁻¹*1*k h=1 := by rw [mul_one,inv_mul_cancel₀ nk]
  have b := SmallAB.physical r g co mw sk O.one_mem z (q:=1)
    (by rw [pow_one,mul_one,←div_eq_inv_mul];exact mt)
  have pr := (runCode_spec h r bothR).plus (correctLower r rows).neg
  have ph := (runCode_spec h r bothH).plus (correctShift r rows 3).neg
  have pj := (runCode_spec h r bothJ).plus (sweep_correct r rows).neg
  rw [neg_zero,add_zero] at pr ph pj
  have rr := b.transfer pr certR
  have rh := b.transfer ph certH
  have rj := b.transfer pj certJ
  rw [one_pow,mul_one] at rr rh rj

  change Reduces O ((k h)⁻¹^1*((readW0q h r downR + k h^2 * readW0q h r codeR) +
    k h^1 * readW0q h r tailR)) 0 at rr
  change Reduces O ((k h)⁻¹^2*(k h^3 * readW0q h r codeH + k h^2 * readW0q h r tailH)) 0 at rh
  change Reduces O ((k h)⁻¹^1*((readW0q h r topAB + k h^2 * readW0q h r codeJ) +
    k h^1 * readW0q h r tailJ)) 0 at rj
  have f (x y z:K) : (k h)⁻¹^1*((k h^2*x + k h^2*y)+k h^1*z)=k h*(x+y)+z := by
    field_simp <;> ring
  have e (x y:K) : (k h)⁻¹^2*(k h^3*x+k h^2*y)=k h*x+y := by field_simp <;> ring
  rw [downRRead,f] at rr
  rw [e] at rh
  rw [topRead,f] at rj
  exact ⟨rr,rh,rj⟩

theorem exact0 (h : Ready u m) (r : Remaining) :
    readW0q h r c0 = algebraMap ℂ K (co0 m r) := by
  have val : readW0q h r c0 = (((144:ℕ):K)*((realInclusion m.a)^2)) := rfl
  rw [val]
  simp only [co0,pol0,map_mul,map_sub,map_add,map_neg,map_ofNat,map_pow,Nat.cast_ofNat,realInclusion] <;> rfl

theorem exact1 (h : Ready u m) (r : Remaining) :
    readW0q h r c1 = algebraMap ℂ K (co1 m r) := by
  have val : readW0q h r c1 = ((((-((108:ℕ):K))*((realInclusion m.a)^2))*(realInclusion m.b))*(realInclusion (r.p₂ 1))) := rfl
  rw [val]
  simp only [co1,pol1,map_mul,map_sub,map_add,map_neg,map_ofNat,map_pow,Nat.cast_ofNat,realInclusion] <;> rfl

theorem exact2 (h : Ready u m) (r : Remaining) :
    readW0q h r c2 = algebraMap ℂ K (co2 m r) := by
  have val : readW0q h r c2 = ((((((((36:ℕ):K)*((realInclusion m.a)^2))*(realInclusion m.b))*(realInclusion m.lam))-((((144:ℕ):K)*((realInclusion m.a)^2))*(realInclusion (r.p₂ 0))))-(((192:ℕ):K)*((realInclusion m.a)^2)))+(((((72:ℕ):K)*(realInclusion m.a))*(realInclusion m.b))*(realInclusion (r.p₂ 2)))) := rfl
  rw [val]
  simp only [co2,pol2,map_mul,map_sub,map_add,map_neg,map_ofNat,map_pow,Nat.cast_ofNat,realInclusion] <;> rfl

theorem exact3 (h : Ready u m) (r : Remaining) :
    readW0q h r c3 = algebraMap ℂ K (co3 m r) := by
  have val : readW0q h r c3 = ((((((((((((((((((72:ℕ):K)*(realInclusion r.K₀))*((realInclusion m.a)^3))*((realInclusion m.b)^2))+(((((9:ℕ):K)*((realInclusion m.a)^3))*((realInclusion m.b)^3))*((realInclusion m.lam)^2)))-(((((24:ℕ):K)*((realInclusion m.a)^3))*((realInclusion m.b)^2))*(realInclusion m.lam)))+(((((72:ℕ):K)*((realInclusion m.a)^3))*(realInclusion m.b))*(realInclusion (r.f₃ 0))))-(((((288:ℕ):K)*((realInclusion m.a)^3))*(realInclusion m.b))*(realInclusion (r.m₂ 0))))-(((((36:ℕ):K)*((realInclusion m.a)^3))*(realInclusion m.b))*((realInclusion (r.p₂ 0))^2)))-(((((192:ℕ):K)*((realInclusion m.a)^3))*(realInclusion m.b))*(realInclusion (r.p₂ 0))))+((((168:ℕ):K)*((realInclusion m.a)^3))*(realInclusion m.b)))-((((((36:ℕ):K)*((realInclusion m.a)^2))*((realInclusion m.b)^3))*(realInclusion m.lam))*(realInclusion (r.p₂ 2))))-(((((72:ℕ):K)*((realInclusion m.a)^2))*((realInclusion m.b)^2))*(realInclusion (r.f₃ 2))))+(((((144:ℕ):K)*((realInclusion m.a)^2))*((realInclusion m.b)^2))*(realInclusion (r.m₂ 2))))+((((((72:ℕ):K)*((realInclusion m.a)^2))*((realInclusion m.b)^2))*(realInclusion (r.p₂ 0)))*(realInclusion (r.p₂ 2))))+(((((54:ℕ):K)*((realInclusion m.a)^2))*((realInclusion m.b)^2))*((realInclusion (r.p₂ 1))^2)))+(((((168:ℕ):K)*((realInclusion m.a)^2))*((realInclusion m.b)^2))*(realInclusion (r.p₂ 2)))) := rfl
  rw [val]
  simp only [co3,pol3,map_mul,map_sub,map_add,map_neg,map_ofNat,map_pow,Nat.cast_ofNat,realInclusion] <;> rfl

theorem exact4 (h : Ready u m) (r : Remaining) :
    readW0q h r c4 = algebraMap ℂ K (co4 m r) := by
  have val : readW0q h r c4 = (((((((((((-((27:ℕ):K))*((realInclusion m.a)^2))*((realInclusion m.b)^2))*(realInclusion m.lam))*(realInclusion (r.p₂ 1)))-(((((216:ℕ):K)*((realInclusion m.a)^2))*(realInclusion m.b))*(realInclusion (r.f₃ 1))))+(((((648:ℕ):K)*((realInclusion m.a)^2))*(realInclusion m.b))*(realInclusion (r.m₂ 1))))+((((((270:ℕ):K)*((realInclusion m.a)^2))*(realInclusion m.b))*(realInclusion (r.p₂ 0)))*(realInclusion (r.p₂ 1))))+(((((468:ℕ):K)*((realInclusion m.a)^2))*(realInclusion m.b))*(realInclusion (r.p₂ 1))))+(((((216:ℕ):K)*(realInclusion m.a))*((realInclusion m.b)^2))*(realInclusion (r.f₃ 3))))-((((((216:ℕ):K)*(realInclusion m.a))*((realInclusion m.b)^2))*(realInclusion (r.p₂ 1)))*(realInclusion (r.p₂ 2)))) := rfl
  rw [val]
  simp only [co4,pol4,map_mul,map_sub,map_add,map_neg,map_ofNat,map_pow,Nat.cast_ofNat,realInclusion] <;> rfl

theorem exact5 (h : Ready u m) (r : Remaining) :
    readW0q h r c5 = algebraMap ℂ K (co5 m r) := by
  have val : readW0q h r c5 = (((((((((((((((((((-((72:ℕ):K))*(realInclusion r.K₀))*((realInclusion m.a)^2))*(realInclusion m.b))+(((((9:ℕ):K)*((realInclusion m.a)^2))*((realInclusion m.b)^2))*((realInclusion m.lam)^2)))-((((((18:ℕ):K)*((realInclusion m.a)^2))*(realInclusion m.b))*(realInclusion m.lam))*(realInclusion (r.p₂ 0))))-(((((24:ℕ):K)*((realInclusion m.a)^2))*(realInclusion m.b))*(realInclusion m.lam)))-((((216:ℕ):K)*((realInclusion m.a)^2))*(realInclusion (r.f₃ 0))))+((((576:ℕ):K)*((realInclusion m.a)^2))*(realInclusion (r.m₂ 0))))+((((144:ℕ):K)*((realInclusion m.a)^2))*((realInclusion (r.p₂ 0))^2)))+((((384:ℕ):K)*((realInclusion m.a)^2))*(realInclusion (r.p₂ 0))))-(((120:ℕ):K)*((realInclusion m.a)^2)))-((((((18:ℕ):K)*(realInclusion m.a))*((realInclusion m.b)^2))*(realInclusion m.lam))*(realInclusion (r.p₂ 2))))+(((((216:ℕ):K)*(realInclusion m.a))*(realInclusion m.b))*(realInclusion (r.f₃ 2))))-(((((720:ℕ):K)*(realInclusion m.a))*(realInclusion m.b))*(realInclusion (r.m₂ 2))))-((((((252:ℕ):K)*(realInclusion m.a))*(realInclusion m.b))*(realInclusion (r.p₂ 0)))*(realInclusion (r.p₂ 2))))-(((((108:ℕ):K)*(realInclusion m.a))*(realInclusion m.b))*((realInclusion (r.p₂ 1))^2)))-(((((408:ℕ):K)*(realInclusion m.a))*(realInclusion m.b))*(realInclusion (r.p₂ 2))))+((((144:ℕ):K)*((realInclusion m.b)^2))*((realInclusion (r.p₂ 2))^2))) := rfl
  rw [val]
  simp only [co5,pol5,map_mul,map_sub,map_add,map_neg,map_ofNat,map_pow,Nat.cast_ofNat,realInclusion] <;> rfl

theorem exact6 (h : Ready u m) (r : Remaining) :
    readW0q h r c6 = algebraMap ℂ K (co6 m r) := by
  have val : readW0q h r c6 = (((((((((((-((9:ℕ):K))*(realInclusion m.a))*(realInclusion m.b))*(realInclusion m.lam))*(realInclusion (r.p₂ 1)))+((((72:ℕ):K)*(realInclusion m.a))*(realInclusion (r.f₃ 1))))-((((216:ℕ):K)*(realInclusion m.a))*(realInclusion (r.m₂ 1))))-(((((72:ℕ):K)*(realInclusion m.a))*(realInclusion (r.p₂ 0)))*(realInclusion (r.p₂ 1))))-((((108:ℕ):K)*(realInclusion m.a))*(realInclusion (r.p₂ 1))))-((((72:ℕ):K)*(realInclusion m.b))*(realInclusion (r.f₃ 3))))+(((((90:ℕ):K)*(realInclusion m.b))*(realInclusion (r.p₂ 1)))*(realInclusion (r.p₂ 2)))) := rfl
  rw [val]
  simp only [co6,pol6,map_mul,map_sub,map_add,map_neg,map_ofNat,map_pow,Nat.cast_ofNat,realInclusion] <;> rfl

variable {co : ConstantsIn O} {r : Remaining} {w x d t : ResidueField O}

structure Labels (m : Mark Ω B Ψ) (r : Remaining) : Prop where
  hp : 2*(r.p₂ 0:ℂ)=(m.b:ℂ)*(m.lam:ℂ)-8
  hq : (r.p₂ 1:ℂ)=0
  hr : 2*(m.b:ℂ)*(r.p₂ 2:ℂ)=(m.a:ℂ)*((m.b:ℂ)*(m.lam:ℂ)-4)

theorem labels (p : Outcome m r co w x d (-1) (2/3)) : Labels m r := by
  refine ⟨?_,p.hq,p.hr⟩
  linear_combination p.hp/2

theorem vanish (h0 : ConstantEnd h r co w x d t (-1)) (p : Outcome m r co w x d (-1) (2/3)) :
    stillJ (realInclusion m.a) (realInclusion m.b) (algebraMap ℂ K (co3 m r))
    (algebraMap ℂ K (co4 m r)) (algebraMap ℂ K (co5 m r)) (algebraMap ℂ K (co6 m r)) (W h) = 0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  letI : Algebra ℂ (ResidueField O) := (putConstant co).toAlgebra
  apply transferStill h0.tr (m.a:ℂ) (m.b:ℂ) (co3 m r) (co4 m r) (co5 m r) (co6 m r)
  have l := labels p
  have hp := congrArg (putConstant co) l.hp
  have hq := congrArg (putConstant co) l.hq
  have hr := congrArg (putConstant co) l.hr
  have j := h0.eq.2.2
  have hx := p.hx
  have hd := p.hd
  have hz := h0.rel
  simp only [co0,co1,co2,pol0,pol1,pol2,show cst m=(m.a:ℂ)*(m.b:ℂ) from rfl,map_mul,map_add,map_sub,map_pow,map_ofNat,
    map_zero,map_neg,map_one,map_div₀] at hp hq hr j hx hd hz
  have h2 : t^2 = -1 := by linear_combination -hz
  have b := higherHead hp hq hr (putConstant co (co3 m r)) (putConstant co (co4 m r))
    (putConstant co (co5 m r)) (putConstant co (co6 m r)) w x x t d d
  unfold pol0 pol1 pol2 at b
  rw [j,hx,hd,h2,centerJ0,mul_zero,zero_add] at b
  exact b.symm

end LastAF
end QSR.Integration.Ord.AxisField.Lower
