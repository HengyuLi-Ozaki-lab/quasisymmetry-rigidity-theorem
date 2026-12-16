import ClockTF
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
namespace CommonTF
open FaceZ





open Time0s Time0t EndW0r CommonTB

variable {E s ρ x y z v : K} {d : ResidueField O}


variable {i χ : ℂ} {r : Remaining}


theorem local_at (r : Remaining) (co : ConstantsIn O) (nf : forceW0m m r≠0)
    (g : CommonTC.Weak h r O co) :
    ∃ i, Local h O i (chi m r) := by
  obtain ⟨_,c,xw,xu,i,hi,_,t⟩ := g
  letI : CharZero (ResidueField O) := co.characteristic
  have nc : chi m r≠0 := div_ne_zero (mul_ne_zero (by norm_num)
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr m.a_ne))) (Complex.ofReal_ne_zero.mpr nf)
  have ru : Reduces O ((X h)⁻¹*k h^2) (putConstant co (-2*chi m r)) := by
    unfold chi
    simp only [map_mul,map_div₀,map_neg,map_ofNat,map_pow]
    convert xu using 1
    ring
  have vs := t.mul ru
  have n : (X h)⁻¹*k h^2≠0 := mul_ne_zero c.ne (pow_ne_zero 2 (inc_ne (curvature_nonzero h)))
  rw [div_mul_cancel₀ _ n] at vs
  have rv : Reduces O (shift h i) (putConstant co (v0 i (chi m r))) := by
    unfold v0
    simp only [map_mul,map_div₀,map_neg,map_ofNat]
    convert vs using 1
    simp only [map_mul,map_neg,map_ofNat]
    ring
  have iz := O.toSubring.mul_mem
    (O.toSubring.mul_mem (co i) (co (m.a:ℂ))) (O.toSubring.pow_mem (as_member c.st) 2)
  have rwz : Reduces O ((X h)⁻¹*tilt h i) (-2) := by
    have p := xw.add (smulW1f c.te iz)
    rw [add_zero] at p
    unfold CommonTB.tilt
    rw [mul_add]
    exact p
  have nz := right_ne_zero_of_mul (rwz.nonzero (neg_ne_zero.mpr two_ne_zero))
  have ne : eps h i ≠ 0 := inv_ne_zero nz
  have ir : Reduces O ((X h)⁻¹/eps h i) (-2) := by rw [eps,div_inv_eq_mul];exact rwz
  have sc := (Reduces.one O).div ir (neg_ne_zero.mpr two_ne_zero)
  rw [one_div,inv_div] at sc
  have es := smulW1f c.te (as_member sc)
  rw [mul_div_cancel₀ _ c.ne] at es
  have layer : q68 h+2*realInclusion m.a*shift h i*(k h)⁻¹^2∈O :=
    O.toSubring.add_mem (Spectrum0x.c_mem h co) (O.toSubring.mul_mem
      (O.toSubring.mul_mem (O.toSubring.mul_mem (show (2:K)∈O by simpa only [Nat.cast_ofNat] using natCast_mem O.toSubring 2) (co (m.a:ℂ)))
        (as_member rv)) (O.toSubring.pow_mem (as_member c.st) 2))
  have e : Reduces O (δ (eps h i)) 1 := by
    have e0 := es.pow 2
    rw [zero_pow (by decide : 2≠0)] at e0
    have p := (smulW1f e0 layer).add (Reduces.one O)
    rw [←remainder h hi nz,sub_add_cancel,zero_add] at p
    exact p
  have ck := adapt c (inv_mem (shiftMem h i).1) ne ir e
  refine ⟨i,co,hi,nc,nz,ck,?_,?_,?_,rv⟩
  · rw [remainder h hi nz,mul_div_cancel_left₀ _ (pow_ne_zero _ ne)]
    exact layer
  · rw [map_div₀,map_neg,map_one,map_ofNat]
    rw [div_inv_eq_mul,div_neg] at sc
    rw [neg_div]
    exact sc
  have h0 := sc.mul ru
  rw [map_mul,map_neg,map_ofNat] at h0
  convert h0 using 1
  · rw [←mul_assoc,div_mul_cancel₀ _ c.ne]
  ring

end CommonTF
end QSR.Integration.Ord.AxisField.Lower
