import InitialGi
import LiftGi
import RealGi

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGi
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf FastGe FastGg.Taylor
open FastGg (seriesVec axisX axisZ gaugeB gaugeN)
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 150000000
set_option maxRecDepth 130000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}
variable {w x t : ℂ} {r : Remaining}
noncomputable def profile (m : Mark Ω B Ψ) (r : Remaining) (w t : ℂ) : Params :=
  ⟨gaugeB m w,labC m r,t⟩

theorem structure_of_tangent (nw : w≠0) (sq : w^2= -(m.a:ℂ)*m.b)
    (g : Time0u.Base h O co (putConstant co w))
    (rx : Reduces O (X h) (putConstant co (w/2))) (it : torque h∈O) (lab : Fixed m r) :
    ∃ t, Run h O (axisS h w) w (profile m r w t) (axisZ h w) (axisX h w) (axisV h w) := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have ns : c (scale m w)≠0 := (map_ne_zero _).mpr (div_ne_zero
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr m.a_ne)) (pow_ne_zero _ nw))
  have mk : k h∈intrinsic h := (intrinsic_jets h 0).1
  have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mx := l (first_coords h).2.2.2
  have mw := l (first_coords h).2.1
  have c0 (a : ℂ) : c a∈intrinsic h := (intrinsic h).algebraMap_mem _
  have ms : Reduces O (k h)⁻¹ 0 := (small_iff (inv_ne_zero nk)).mpr
    (by rw [inv_inv];exact g.out)
  have mi (a : K) (ma : a∈intrinsic h) (j : ℕ) : δ^[j] a∈intrinsic h := by
    induction j with
    | zero => exact ma
    | succ j b => rw [Function.iterate_succ_apply'];exact intrinsic_stable h _ b
  have mt (j : ℕ) : axisV h w j∈intrinsic h :=
    div_mem (mul_mem (pow_mem (c0 _) _) (mi _ (torsion_mem h) j))
      (mul_mem (c0 _) (pow_mem (c0 _) _))
  have b : axisV h w 0∈O := by
    unfold axisV
    rw [Function.iterate_zero_apply,pow_zero,mul_one,div_eq_mul_inv]
    exact O.toSubring.mul_mem (O.toSubring.mul_mem (O.pow_mem (co w) 2) it)
      (by simpa only [map_inv₀] using co (m.a:ℂ)⁻¹)
  obtain ⟨t,y⟩ := residue_lift g (mt 0) (inv_mem mk) (inv_ne_zero nk) ms b
  refine ⟨t,co,g,rx,div_ne_zero ns (pow_ne_zero 2 nk),?_,div_mem (c0 _) (pow_mem mk 2),nw,
    div_mem mw (c0 _),fun j=>div_mem (mi _ mx j) (pow_mem (c0 _) _),mt,
    ?_,?_,y,diffS h w nw,diffZ h nw sq lab,fun j=>FastGh.diffX h w j nw,fun j=>diffT h w j nw⟩
  · unfold axisS
    rw [div_eq_mul_inv,←inv_pow,mul_comm,pow_two]
    exact smulW1f (smulW1f ms (as_member ms)) (co _)
  · have z := g.shear.div (co.specialize w) g.nw
    rw [div_self g.nw,←map_one (putConstant co)] at z
    exact z
  · have z := rx.div (co.specialize w) g.nw
    rw [←map_div₀,show w/2/w=1/2 by field_simp;ring] at z
    unfold axisX
    rw [Function.iterate_zero_apply,pow_one]
    exact z

def Observed (O : ValuationSubring K) (s : K) (q : Params) (N : ℂ) (Z : K) (Xv Tv : ℕ → K) :=
  let τ := seriesVec s (c q.B) (c q.D) (c N) Z Xv Tv
  tiny O s (unitR.read τ) ∧ tiny O s (unitH.read τ) ∧ tiny O s (unitJ.read τ)

theorem realized (rows : FieldRows h r) (ends : EndsW0j h) (td : Spectrum0x.Tangent h r)
    (co : ConstantsIn O) (out : k h∉O) (ix : X h∈O) (it : torque h∈O)
    {S : ValuationSubring K} (cs : ConstantsIn S) (s : StrongEnd h S) :
    ∃ s w q N Z Xv Tv, Run h O s w q Z Xv Tv ∧ Observed O s q N Z Xv Tv := by
  letI : CharZero (ResidueField O) := co.characteristic
  have res := Bound0y.result rows td co out ix it
  have lab := chosen rows ends cs s (Static0z.static rows res)
  obtain ⟨_,w0,x,_,_,_,_,g,_,_,_,_,_,_,_,mode⟩ := res
  have d : 2*x=w0 := by
    rcases mode with v|v
    · exfalso;linarith [lab.diff,v.2.1]
    exact v.1
  have sq : w0^2=putConstant co (-(m.a:ℂ)*m.b) := by
    rw [g.base.sq,FaceZ.constant];simp only [map_mul,map_neg,neg_mul]
  obtain ⟨w,eq⟩ := pick co _ _ sq
  rw [eq] at g sq d
  rw [←map_pow] at sq
  have sw := (putConstant co).injective sq
  have nw := (map_ne_zero _).mp g.base.nw
  have rx : Reduces O (X h) (putConstant co (w/2)) := by
    rw [map_div₀,map_ofNat,←d,mul_div_cancel_left₀ _ (by norm_num : (2:ResidueField O)≠0)]
    exact g.rx
  obtain ⟨t,R⟩ := structure_of_tangent nw sw g.base rx it lab
  exact ⟨_,_,_,gaugeN m r w,_,_,_,R,physical co nw sw lab g.base it rows⟩

end QSR.Integration.Ord.AxisField.Lower.FastGi
