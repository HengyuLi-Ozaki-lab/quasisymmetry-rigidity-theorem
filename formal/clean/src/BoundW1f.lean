import ResponseW1f
import NearW1f
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 440000000
set_option maxRecDepth 180000
attribute [local instance] czW1f
variable {O : ValuationSubring K} {E : IntermediateField ℂ K}
variable {a b k j u C s x y z t : K}

theorem boundW1f (inc : ∀ v∈E, v∈O) (eq : u^2*(C^2+4*C+2)=8)
    (dy : Df s y=y+z-2*y^2)
    (dY : Df s (yf1 u C)=yf1 u C+zf1 u C-2*(yf1 u C)^2)
    (mA : Af1 a k u C∈E) (nA : Af1 a k u C≠0)
    (mq : 4*k*(4+u^2)∈E) (nq : 4*k*(4+u^2)≠0) (mg : 9/2*a*u*C∈O)
    (my : y∈O) (mY : yf1 u C∈O) (se : Reduces O x⁻¹ 0) (nx : x≠0)
    (ml : lf1 a b k j u C y z∈O) (ms : Sf1 a b k j u C y z t∈O)
    (p : Reduces O (2*k*x*Pf1 u (vf1 u C y) (wf1 u C y z) y z+lf1 a b k j u C y z) 0)
    (g : Reduces O (12*a*k*x*Hf1 u (vf1 u C y) (wf1 u C y z) (rf1 u C y z t) y z t+
        Gf1 a b k j u (vf1 u C y) (wf1 u C y z) (rf1 u C y z t) y z t) 0) :
    let B := y-yf1 u C
    Reduces O B 0 ∧ x*B^2∈O ∧ x*(Df s B-(2+u^2/4*C)*B)∈O ∧
    Reduces O (Af1 a k u C*(x*B^2)+Sf1 a b k j u C y z t) 0 := by
  intro B
  obtain ⟨e,f⟩ := facesW1f u C y z t eq
  have law : Reduces O (Af1 a k u C*(x*B^2)+Sf1 a b k j u C y z t) 0 := by
    convert ssubW1f g (smulW1f p mg) using 1
    unfold Af1 Sf1 B
    linear_combination -12*a*k*x*f
  have mm : x*B^2∈O := by
    apply divideW1f inc mA nA
    have v := O.toSubring.sub_mem (as_member law) ms
    rwa [add_sub_cancel_right] at v
  have sm := smulW1f se mm
  rw [←mul_assoc,inv_mul_cancel₀ nx,one_mul] at sm
  refine ⟨sqsmallW1f (O.toSubring.sub_mem my mY) sm,mm,?_,law⟩
  have op := O.toSubring.sub_mem (as_member p) ml
  rw [add_sub_cancel_right] at op
  have mid : x*(Df s B-(2+u^2/4*C)*B+3*B^2) ∈ O := by
    apply divideW1f inc mq nq
    convert op using 1
    unfold B
    rw [dsub1f,dy,dY]
    linear_combination -(2*k*x)*e
  have h := O.toSubring.sub_mem mid (O.toSubring.mul_mem
    (show (3:K)∈O from natCast_mem O.toSubring 3) mm)
  convert h using 1
  ring

end QSR.Integration.Ord.AxisField.Lower
