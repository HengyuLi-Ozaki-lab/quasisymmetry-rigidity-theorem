import NearW1f
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 440000000
set_option maxRecDepth 180000
attribute [local instance] czW1f
variable {O : ValuationSubring K} {E I : IntermediateField ℂ K}
variable {A F a s x y Y w : K}

theorem penaltyW1f
    (inc : ∀ v∈E, v∈O) (lo : E ≤ I) (lg : ∀ z ∈ I, s * δ z / z ∈ O)
    (mA : A∈E) (ma : a∈E) (mF : F∈E) (mdF : Df s F∈E) (mw : w∈E) (na : a≠0)
    (mx : x∈I) (my : y∈I) (mY : Y∈E) (da : Df s a=0)
    (dx : Df s x=x*y) (dA : Df s A=(3*w-1)*A) (ey : Y=1-w)
    (nb : Reduces O (y-Y) 0) (mm : x*(y-Y)^2 ∈ O)
    (e : x*(Df s (y-Y)-(2+w)*(y-Y)) ∈ O)
    (law : Reduces O (A*(x*(y-Y)^2)+12*a*F) 0) :
    Df s F=(4+4*w)*F := by
  let b := y-Y
  let M := x*b^2
  have mi : M∈I := mul_mem mx (pow_mem (sub_mem my (lo mY)) 2)
  have h : Reduces O (Df s M-(5+w)*M) 0 := by
    have v := smulW1f nb (O.toSubring.add_mem mm
      (O.toSubring.mul_mem (show (2:K)∈O from natCast_mem O.toSubring 2) e))
    change Reduces O (b*(M+2*(x*(Df s b-(2+w)*b)))) 0 at v
    convert v using 1
    unfold M
    rw [dmul1f,dpow1f,dx,Nat.cast_ofNat,show 2-1=1 by decide,pow_one]
    have idb : y=b+(1-w) := by unfold b; rw [ey]; ring
    linear_combination x*b^2*idb
  have ml : A*M+12*a*F∈I :=
    add_mem (mul_mem (lo mA) mi) (mul_mem (mul_mem (natCast_mem _ 12) (lo ma)) (lo mF))
  have dl : Reduces O (Df s (A*M+12*a*F)) 0 := small_der67 (D:=δ) lg ml law
  have f : (4:K)+4*w ∈ E := add_mem (natCast_mem _ 4) (mul_mem (natCast_mem _ 4) mw)
  have d := ssubW1f (ssubW1f dl (smulW1f law (inc _ f))) (smulW1f h (inc _ mA))
  change Reduces O (Df s (A*M+12*a*F)-(A*M+12*a*F)*(4+4*w)-(Df s M-(5+w)*M)*A) 0 at d
  simp only [dadd1f,dmul1f,dnum12f,da,dA] at d
  have g : Reduces O (12*a*(Df s F-(4+4*w)*F)) 0 := by
    convert d using 1
    ring
  have z := injectW1f inc (mul_mem (mul_mem (natCast_mem _ 12) ma)
    (sub_mem mdF (mul_mem f mF))) g
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (mul_ne_zero (by norm_num) na))

end QSR.Integration.Ord.AxisField.Lower
