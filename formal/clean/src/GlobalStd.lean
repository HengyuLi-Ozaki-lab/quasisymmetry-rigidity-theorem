import LocalStd
import RealStd
import BoundStd
import RootStd
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.StationaryStrong
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1100000000
set_option maxRecDepth 148000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

open Time0s Time0t EndW0r FaceZ Spectrum0x TraceGa
namespace Flat

variable {r : Remaining} {b t : ℝ}

theorem zeroShift (rows : FieldRows h r) (ends : EndsW0j h) (pole : AllStrong h)
    (f : MildAt h) (tk : Transcendental ℂ (k h)) : sqU h=point h^2+realInclusion 0 := by
  obtain ⟨d,eq⟩ := first rows ends pole f
  by_cases nd : d=0
  · rwa [←nd]
  exact (exclusion rows ends tk pole (fun _ co ik=>⟨(f _ co ik).1,finite co eq nd f ik⟩)).elim

theorem atFinite (co : ConstantsIn O) (f : MildAt h) (ik : k h∈O) : rate h∈O := by
  obtain ⟨iz,i,_⟩ := f O co ik
  exact dif i (prod (sum (in_x co ik iz) (numeral co 2)) (val_mem co ik iz))

theorem beta (rows : FieldRows h r) (ends : EndsW0j h) (pole : AllStrong h)
    (f : MildAt h) (tk : Transcendental ℂ (k h)) (eq : sqU h=point h^2+realInclusion 0)
    (e : b= -theta m r) : b≠0 := by
  intro nb
  have eb : b=0-theta m r := by rwa [zero_sub]
  have reg (O : ValuationSubring K) (co : ConstantsIn O) : solve h b∈O := by
    by_cases ik : k h∈O
    · convert atFinite co f ik using 1
      unfold solve corrected rate
      rw [nb,map_zero,eq,map_zero,add_zero,dsq]
      ring
    obtain ⟨w,_,v⟩ := receive rows ends co (pole O co ik) eq b eb
    exact as_member v
  obtain ⟨c,cc⟩ := real_of_regular (realSolve h b) reg
  obtain ⟨O,co,bad⟩ := place_over_field ℂ tk
  change ConstantsIn O at co
  obtain ⟨w,hw,z⟩ := receive rows ends co (pole O co bad) eq b eb
  letI : CharZero (ResidueField O) := co.characteristic
  let φ := (putConstant co).comp Complex.ofRealHom
  let s := 2*(scaleA m+0-b^2-2*b)
  have qu : w^2= -φ (m.a*m.b/2) := by
    change w^2= -putConstant co ((m.a*m.b/2:ℝ):ℂ)
    rw [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat,map_div₀,map_ofNat]
    linear_combination hw/2
  rw [cc] at z
  have vc : φ c=w*φ s := (co.specialize (c:ℂ)).unique z
  have q := Static0z.separate φ (A:= -c) (B:=s) (half_pos m.laws.elliptic)
    qu (by rw [map_neg,vc,neg_add_cancel])
  have n := q.2
  unfold s at n
  rw [nb] at n
  linarith only [n,pos m]

theorem identity (rows : FieldRows h r) (ends : EndsW0j h) (pole : AllStrong h)
    (f : MildAt h) (tk : Transcendental ℂ (k h)) (eq : sqU h=point h^2+realInclusion 0)
    (e : b= -theta m r) (sc : scaleA m=b*(t+2)) :
    (point h-realInclusion t)*rate h=2*realInclusion b*valY h := by
  have real : conjugateK (combo h b t)=combo h b t := by
    simp only [combo,rate,map_mul,map_sub,map_add,map_ofNat,realY,conjugateK_delta,realU,point_real,conjR0h]
  have reg (O : ValuationSubring K) (co : ConstantsIn O) : combo h b t∈O := by
    by_cases ik : k h∈O
    · have iz := (f O co ik).1
      exact dif (prod (dif (in_x co ik iz) (regular co t)) (atFinite co f ik))
        (prod (prod (numeral co 2) (regular co b)) (val_mem co ik iz))
    exact comboAt rows ends co (pole O co ik) eq b t e sc
  obtain ⟨c,cc⟩ := real_of_regular real reg
  have n : c=0 := by
    apply secondSheet eq tk (fun _ co ik=>(f _ co ik).1) t (2*b)
    intro O co sm
    have i := sum (as_member sm) (regular co t)
    rw [sub_add_cancel] at i
    rw [←cc,combo,map_mul,map_ofNat,add_sub_cancel]
    exact smulW1f sm (atFinite co f (at_finite eq co i))
  rw [n,map_zero] at cc
  exact sub_eq_zero.mp cc

theorem params (rows : FieldRows h r) (ends : EndsW0j h) (pole : AllStrong h)
    (f : MildAt h) (tk : Transcendental ℂ (k h)) :
    ∃ b t : ℝ, sqU h=point h^2+realInclusion 0 ∧ scaleA m=b*(t+2) ∧
      (point h-realInclusion t)*rate h=2*realInclusion b*valY h ∧
      pol 0 (scaleA m) t=0 ∧ slope 0 t=0 := by
  have eq := zeroShift rows ends pole f tk
  let b := -theta m r
  have n := beta rows ends pole f tk eq (b:=b) rfl
  let t := scaleA m/b-2
  have sc : scaleA m=b*(t+2) := by unfold t;rw [sub_add_cancel,mul_div_cancel₀ _ n]
  have idn := identity rows ends pole f tk eq rfl sc
  refine ⟨b,t,eq,sc,idn,?_⟩
  have nb := (map_ne_zero realInclusion).mpr n
  apply double (J:=rate h) (2*q68 h*realInclusion b^2)
    (mul_ne_zero (mul_ne_zero (by norm_num) (nz h)) (pow_ne_zero _ nb))
    0 (scaleA m) t (pointTrans eq tk)
  · exact fun _ co i=>atFinite co f (at_finite eq co i)
  · rw [←mul_pow,idn,mul_pow,curve eq]
    ring
  intro O co
  rw [mul_inv_rev,mul_inv_rev,←inv_pow,←map_inv₀]
  exact prod (pwr (regular co _)) (prod (ci h co) (reciprocal co 2))

end Flat
end QSR.Integration.Ord.AxisField.Lower.StationaryStrong
