import Jets0ak
import Terms0ak

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Four0ak
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Triple0ac ShearGd Cone0ag Fiber0ah Double0aj
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1800000000
set_option maxRecDepth 230000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {s t z e i : K} {ν : ℚ} {ι : ResidueField O}


theorem evalz0 (rot : Rotation h i) (r : Remaining) :
    pval (tag h r i) z0=(ShearGd.Z h i) := by
  rfl

theorem evalw0 (rot : Rotation h i) (r : Remaining) :
    pval (tag h r i) w0=(Z₂ h i) := by
  rfl

theorem evalx0 (rot : Rotation h i) (r : Remaining) :
    pval (tag h r i) x0=δ^[0] (X h) := by
  change ((P h i)+(N h i)+pval (tag h r i) z0+pval (tag h r i) w0)/((2:ℕ):K)=_
  rw [evalz0 rot r,evalw0 rot r,Nat.cast_ofNat]
  exact (dmean h i 0).symm

theorem evalt0 (rot : Rotation h i) (r : Remaining) (van : m.lam=0) :
    i*pval (tag h r i) t0=δ^[0] (torque h) := by
  change i*(((N h i)-(P h i)+pval (tag h r i) z0-pval (tag h r i) w0)/((2:ℕ):K))=_
  rw [evalz0 rot r,evalw0 rot r,Nat.cast_ofNat]
  exact (dspin rot van 0).symm


theorem evalz1 (rot : Rotation h i) (r : Remaining) :
    pval (tag h r i) z1=(δ (ShearGd.Z h i)) := by
  change (((((pval (tag h r i) w0)-(pval (tag h r i) z0))*(N h i)-(pval (tag h r i) z0)*(pval (tag h r i) z0))*((1:ℕ):K))+(-q68 h))=_
  rw [evalz0 rot r,evalw0 rot r]
  exact (climb1 (gap0 rot) (dq0 h)).symm

theorem evalw1 (rot : Rotation h i) (r : Remaining) :
    pval (tag h r i) w1=(δ (Z₂ h i)) := by
  change (((((pval (tag h r i) z0)-(pval (tag h r i) w0))*(P h i)-(pval (tag h r i) w0)*(pval (tag h r i) w0))*((1:ℕ):K))+(-q68 h))=_
  rw [evalw0 rot r,evalz0 rot r]
  exact (climb1 (lawW rot) (dq0 h)).symm

theorem evalx1 (rot : Rotation h i) (r : Remaining) :
    pval (tag h r i) x1=δ^[1] (X h) := by
  change ((δ (P h i))+(δ (N h i))+pval (tag h r i) z1+pval (tag h r i) w1)/((2:ℕ):K)=_
  rw [evalz1 rot r,evalw1 rot r,Nat.cast_ofNat]
  exact (dmean h i 1).symm

theorem evalt1 (rot : Rotation h i) (r : Remaining) (van : m.lam=0) :
    i*pval (tag h r i) t1=δ^[1] (torque h) := by
  change i*(((δ (N h i))-(δ (P h i))+pval (tag h r i) z1-pval (tag h r i) w1)/((2:ℕ):K))=_
  rw [evalz1 rot r,evalw1 rot r,Nat.cast_ofNat]
  exact (dspin rot van 1).symm


theorem evalz2 (rot : Rotation h i) (r : Remaining) :
    pval (tag h r i) z2=(δ (δ (ShearGd.Z h i))) := by
  change (((((pval (tag h r i) w0)-(pval (tag h r i) z0))*(δ (N h i))-(pval (tag h r i) z0)*(pval (tag h r i) z1))*((1:ℕ):K))+((((pval (tag h r i) w1)-(pval (tag h r i) z1))*(N h i)-(pval (tag h r i) z1)*(pval (tag h r i) z0))*((1:ℕ):K)))=_
  rw [evalz0 rot r,evalz1 rot r,evalw0 rot r,evalw1 rot r]
  exact (climb2 (gap0 rot) (dq0 h)).symm

theorem evalw2 (rot : Rotation h i) (r : Remaining) :
    pval (tag h r i) w2=(δ (δ (Z₂ h i))) := by
  change (((((pval (tag h r i) z0)-(pval (tag h r i) w0))*(δ (P h i))-(pval (tag h r i) w0)*(pval (tag h r i) w1))*((1:ℕ):K))+((((pval (tag h r i) z1)-(pval (tag h r i) w1))*(P h i)-(pval (tag h r i) w1)*(pval (tag h r i) w0))*((1:ℕ):K)))=_
  rw [evalw0 rot r,evalw1 rot r,evalz0 rot r,evalz1 rot r]
  exact (climb2 (lawW rot) (dq0 h)).symm

theorem evalx2 (rot : Rotation h i) (r : Remaining) :
    pval (tag h r i) x2=δ^[2] (X h) := by
  change ((δ (δ (P h i)))+(δ (δ (N h i)))+pval (tag h r i) z2+pval (tag h r i) w2)/((2:ℕ):K)=_
  rw [evalz2 rot r,evalw2 rot r,Nat.cast_ofNat]
  exact (dmean h i 2).symm

theorem evalt2 (rot : Rotation h i) (r : Remaining) (van : m.lam=0) :
    i*pval (tag h r i) t2=δ^[2] (torque h) := by
  change i*(((δ (δ (N h i)))-(δ (δ (P h i)))+pval (tag h r i) z2-pval (tag h r i) w2)/((2:ℕ):K))=_
  rw [evalz2 rot r,evalw2 rot r,Nat.cast_ofNat]
  exact (dspin rot van 2).symm


theorem evalz3 (rot : Rotation h i) (r : Remaining) :
    pval (tag h r i) z3=(δ (δ (δ (ShearGd.Z h i)))) := by
  change (((((pval (tag h r i) w0)-(pval (tag h r i) z0))*(δ (δ (N h i)))-(pval (tag h r i) z0)*(pval (tag h r i) z2))*((1:ℕ):K))+((((pval (tag h r i) w1)-(pval (tag h r i) z1))*(δ (N h i))-(pval (tag h r i) z1)*(pval (tag h r i) z1))*((2:ℕ):K))+((((pval (tag h r i) w2)-(pval (tag h r i) z2))*(N h i)-(pval (tag h r i) z2)*(pval (tag h r i) z0))*((1:ℕ):K)))=_
  rw [evalz0 rot r,evalz1 rot r,evalz2 rot r,evalw0 rot r,evalw1 rot r,evalw2 rot r]
  exact (climb3 (gap0 rot) (dq0 h)).symm

theorem evalw3 (rot : Rotation h i) (r : Remaining) :
    pval (tag h r i) w3=(δ (δ (δ (Z₂ h i)))) := by
  change (((((pval (tag h r i) z0)-(pval (tag h r i) w0))*(δ (δ (P h i)))-(pval (tag h r i) w0)*(pval (tag h r i) w2))*((1:ℕ):K))+((((pval (tag h r i) z1)-(pval (tag h r i) w1))*(δ (P h i))-(pval (tag h r i) w1)*(pval (tag h r i) w1))*((2:ℕ):K))+((((pval (tag h r i) z2)-(pval (tag h r i) w2))*(P h i)-(pval (tag h r i) w2)*(pval (tag h r i) w0))*((1:ℕ):K)))=_
  rw [evalw0 rot r,evalw1 rot r,evalw2 rot r,evalz0 rot r,evalz1 rot r,evalz2 rot r]
  exact (climb3 (lawW rot) (dq0 h)).symm

theorem evalx3 (rot : Rotation h i) (r : Remaining) :
    pval (tag h r i) x3=δ^[3] (X h) := by
  change ((δ (δ (δ (P h i))))+(δ (δ (δ (N h i))))+pval (tag h r i) z3+pval (tag h r i) w3)/((2:ℕ):K)=_
  rw [evalz3 rot r,evalw3 rot r,Nat.cast_ofNat]
  exact (dmean h i 3).symm

theorem evalt3 (rot : Rotation h i) (r : Remaining) (van : m.lam=0) :
    i*pval (tag h r i) t3=δ^[3] (torque h) := by
  change i*(((δ (δ (δ (N h i))))-(δ (δ (δ (P h i))))+pval (tag h r i) z3-pval (tag h r i) w3)/((2:ℕ):K))=_
  rw [evalz3 rot r,evalw3 rot r,Nat.cast_ofNat]
  exact (dspin rot van 3).symm


theorem evalz4 (rot : Rotation h i) (r : Remaining) :
    pval (tag h r i) z4=(δ (δ (δ (δ (ShearGd.Z h i))))) := by
  change (((((pval (tag h r i) w0)-(pval (tag h r i) z0))*(δ (δ (δ (N h i))))-(pval (tag h r i) z0)*(pval (tag h r i) z3))*((1:ℕ):K))+((((pval (tag h r i) w1)-(pval (tag h r i) z1))*(δ (δ (N h i)))-(pval (tag h r i) z1)*(pval (tag h r i) z2))*((3:ℕ):K))+((((pval (tag h r i) w2)-(pval (tag h r i) z2))*(δ (N h i))-(pval (tag h r i) z2)*(pval (tag h r i) z1))*((3:ℕ):K))+((((pval (tag h r i) w3)-(pval (tag h r i) z3))*(N h i)-(pval (tag h r i) z3)*(pval (tag h r i) z0))*((1:ℕ):K)))=_
  rw [evalz0 rot r,evalz1 rot r,evalz2 rot r,evalz3 rot r,evalw0 rot r,evalw1 rot r,evalw2 rot r,evalw3 rot r]
  exact (climb4 (gap0 rot) (dq0 h)).symm

theorem evalw4 (rot : Rotation h i) (r : Remaining) :
    pval (tag h r i) w4=(δ (δ (δ (δ (Z₂ h i))))) := by
  change (((((pval (tag h r i) z0)-(pval (tag h r i) w0))*(δ (δ (δ (P h i))))-(pval (tag h r i) w0)*(pval (tag h r i) w3))*((1:ℕ):K))+((((pval (tag h r i) z1)-(pval (tag h r i) w1))*(δ (δ (P h i)))-(pval (tag h r i) w1)*(pval (tag h r i) w2))*((3:ℕ):K))+((((pval (tag h r i) z2)-(pval (tag h r i) w2))*(δ (P h i))-(pval (tag h r i) w2)*(pval (tag h r i) w1))*((3:ℕ):K))+((((pval (tag h r i) z3)-(pval (tag h r i) w3))*(P h i)-(pval (tag h r i) w3)*(pval (tag h r i) w0))*((1:ℕ):K)))=_
  rw [evalw0 rot r,evalw1 rot r,evalw2 rot r,evalw3 rot r,evalz0 rot r,evalz1 rot r,evalz2 rot r,evalz3 rot r]
  exact (climb4 (lawW rot) (dq0 h)).symm

theorem evalx4 (rot : Rotation h i) (r : Remaining) :
    pval (tag h r i) x4=δ^[4] (X h) := by
  change ((δ (δ (δ (δ (P h i)))))+(δ (δ (δ (δ (N h i)))))+pval (tag h r i) z4+pval (tag h r i) w4)/((2:ℕ):K)=_
  rw [evalz4 rot r,evalw4 rot r,Nat.cast_ofNat]
  exact (dmean h i 4).symm

theorem evalt4 (rot : Rotation h i) (r : Remaining) (van : m.lam=0) :
    i*pval (tag h r i) t4=δ^[4] (torque h) := by
  change i*(((δ (δ (δ (δ (N h i)))))-(δ (δ (δ (δ (P h i)))))+pval (tag h r i) z4-pval (tag h r i) w4)/((2:ℕ):K))=_
  rw [evalz4 rot r,evalw4 rot r,Nat.cast_ofNat]
  exact (dspin rot van 4).symm


theorem evalz5 (rot : Rotation h i) (r : Remaining) :
    pval (tag h r i) z5=(δ (δ (δ (δ (δ (ShearGd.Z h i)))))) := by
  change (((((pval (tag h r i) w0)-(pval (tag h r i) z0))*(δ (δ (δ (δ (N h i)))))-(pval (tag h r i) z0)*(pval (tag h r i) z4))*((1:ℕ):K))+((((pval (tag h r i) w1)-(pval (tag h r i) z1))*(δ (δ (δ (N h i))))-(pval (tag h r i) z1)*(pval (tag h r i) z3))*((4:ℕ):K))+((((pval (tag h r i) w2)-(pval (tag h r i) z2))*(δ (δ (N h i)))-(pval (tag h r i) z2)*(pval (tag h r i) z2))*((6:ℕ):K))+((((pval (tag h r i) w3)-(pval (tag h r i) z3))*(δ (N h i))-(pval (tag h r i) z3)*(pval (tag h r i) z1))*((4:ℕ):K))+((((pval (tag h r i) w4)-(pval (tag h r i) z4))*(N h i)-(pval (tag h r i) z4)*(pval (tag h r i) z0))*((1:ℕ):K)))=_
  rw [evalz0 rot r,evalz1 rot r,evalz2 rot r,evalz3 rot r,evalz4 rot r,evalw0 rot r,evalw1 rot r,evalw2 rot r,evalw3 rot r,evalw4 rot r]
  exact (climb5 (gap0 rot) (dq0 h)).symm

theorem evalw5 (rot : Rotation h i) (r : Remaining) :
    pval (tag h r i) w5=(δ (δ (δ (δ (δ (Z₂ h i)))))) := by
  change (((((pval (tag h r i) z0)-(pval (tag h r i) w0))*(δ (δ (δ (δ (P h i)))))-(pval (tag h r i) w0)*(pval (tag h r i) w4))*((1:ℕ):K))+((((pval (tag h r i) z1)-(pval (tag h r i) w1))*(δ (δ (δ (P h i))))-(pval (tag h r i) w1)*(pval (tag h r i) w3))*((4:ℕ):K))+((((pval (tag h r i) z2)-(pval (tag h r i) w2))*(δ (δ (P h i)))-(pval (tag h r i) w2)*(pval (tag h r i) w2))*((6:ℕ):K))+((((pval (tag h r i) z3)-(pval (tag h r i) w3))*(δ (P h i))-(pval (tag h r i) w3)*(pval (tag h r i) w1))*((4:ℕ):K))+((((pval (tag h r i) z4)-(pval (tag h r i) w4))*(P h i)-(pval (tag h r i) w4)*(pval (tag h r i) w0))*((1:ℕ):K)))=_
  rw [evalw0 rot r,evalw1 rot r,evalw2 rot r,evalw3 rot r,evalw4 rot r,evalz0 rot r,evalz1 rot r,evalz2 rot r,evalz3 rot r,evalz4 rot r]
  exact (climb5 (lawW rot) (dq0 h)).symm

theorem evalx5 (rot : Rotation h i) (r : Remaining) :
    pval (tag h r i) x5=δ^[5] (X h) := by
  change ((δ (δ (δ (δ (δ (P h i))))))+(δ (δ (δ (δ (δ (N h i))))))+pval (tag h r i) z5+pval (tag h r i) w5)/((2:ℕ):K)=_
  rw [evalz5 rot r,evalw5 rot r,Nat.cast_ofNat]
  exact (dmean h i 5).symm

theorem evalt5 (rot : Rotation h i) (r : Remaining) (van : m.lam=0) :
    i*pval (tag h r i) t5=δ^[5] (torque h) := by
  change i*(((δ (δ (δ (δ (δ (N h i))))))-(δ (δ (δ (δ (δ (P h i))))))+pval (tag h r i) z5-pval (tag h r i) w5)/((2:ℕ):K))=_
  rw [evalz5 rot r,evalw5 rot r,Nat.cast_ofNat]
  exact (dspin rot van 5).symm


theorem evalz6 (rot : Rotation h i) (r : Remaining) :
    pval (tag h r i) z6=(δ (δ (δ (δ (δ (δ (ShearGd.Z h i))))))) := by
  change (((((pval (tag h r i) w0)-(pval (tag h r i) z0))*(δ (δ (δ (δ (δ (N h i))))))-(pval (tag h r i) z0)*(pval (tag h r i) z5))*((1:ℕ):K))+((((pval (tag h r i) w1)-(pval (tag h r i) z1))*(δ (δ (δ (δ (N h i)))))-(pval (tag h r i) z1)*(pval (tag h r i) z4))*((5:ℕ):K))+((((pval (tag h r i) w2)-(pval (tag h r i) z2))*(δ (δ (δ (N h i))))-(pval (tag h r i) z2)*(pval (tag h r i) z3))*((10:ℕ):K))+((((pval (tag h r i) w3)-(pval (tag h r i) z3))*(δ (δ (N h i)))-(pval (tag h r i) z3)*(pval (tag h r i) z2))*((10:ℕ):K))+((((pval (tag h r i) w4)-(pval (tag h r i) z4))*(δ (N h i))-(pval (tag h r i) z4)*(pval (tag h r i) z1))*((5:ℕ):K))+((((pval (tag h r i) w5)-(pval (tag h r i) z5))*(N h i)-(pval (tag h r i) z5)*(pval (tag h r i) z0))*((1:ℕ):K)))=_
  rw [evalz0 rot r,evalz1 rot r,evalz2 rot r,evalz3 rot r,evalz4 rot r,evalz5 rot r,evalw0 rot r,evalw1 rot r,evalw2 rot r,evalw3 rot r,evalw4 rot r,evalw5 rot r]
  exact (climb6 (gap0 rot) (dq0 h)).symm

theorem evalw6 (rot : Rotation h i) (r : Remaining) :
    pval (tag h r i) w6=(δ (δ (δ (δ (δ (δ (Z₂ h i))))))) := by
  change (((((pval (tag h r i) z0)-(pval (tag h r i) w0))*(δ (δ (δ (δ (δ (P h i))))))-(pval (tag h r i) w0)*(pval (tag h r i) w5))*((1:ℕ):K))+((((pval (tag h r i) z1)-(pval (tag h r i) w1))*(δ (δ (δ (δ (P h i)))))-(pval (tag h r i) w1)*(pval (tag h r i) w4))*((5:ℕ):K))+((((pval (tag h r i) z2)-(pval (tag h r i) w2))*(δ (δ (δ (P h i))))-(pval (tag h r i) w2)*(pval (tag h r i) w3))*((10:ℕ):K))+((((pval (tag h r i) z3)-(pval (tag h r i) w3))*(δ (δ (P h i)))-(pval (tag h r i) w3)*(pval (tag h r i) w2))*((10:ℕ):K))+((((pval (tag h r i) z4)-(pval (tag h r i) w4))*(δ (P h i))-(pval (tag h r i) w4)*(pval (tag h r i) w1))*((5:ℕ):K))+((((pval (tag h r i) z5)-(pval (tag h r i) w5))*(P h i)-(pval (tag h r i) w5)*(pval (tag h r i) w0))*((1:ℕ):K)))=_
  rw [evalw0 rot r,evalw1 rot r,evalw2 rot r,evalw3 rot r,evalw4 rot r,evalw5 rot r,evalz0 rot r,evalz1 rot r,evalz2 rot r,evalz3 rot r,evalz4 rot r,evalz5 rot r]
  exact (climb6 (lawW rot) (dq0 h)).symm

theorem evalx6 (rot : Rotation h i) (r : Remaining) :
    pval (tag h r i) x6=δ^[6] (X h) := by
  change ((δ (δ (δ (δ (δ (δ (P h i)))))))+(δ (δ (δ (δ (δ (δ (N h i)))))))+pval (tag h r i) z6+pval (tag h r i) w6)/((2:ℕ):K)=_
  rw [evalz6 rot r,evalw6 rot r,Nat.cast_ofNat]
  exact (dmean h i 6).symm

theorem evalt6 (rot : Rotation h i) (r : Remaining) (van : m.lam=0) :
    i*pval (tag h r i) t6=δ^[6] (torque h) := by
  change i*(((δ (δ (δ (δ (δ (δ (N h i)))))))-(δ (δ (δ (δ (δ (δ (P h i)))))))+pval (tag h r i) z6-pval (tag h r i) w6)/((2:ℕ):K))=_
  rw [evalz6 rot r,evalw6 rot r,Nat.cast_ofNat]
  exact (dspin rot van 6).symm

theorem evalu0 (rot : Rotation h i) (r : Remaining) : i*pval (tag h r i) u0=A h := by
  change i*((Z₂ h i-ShearGd.Z h i)/((2:ℕ):K))=_
  rw [Nat.cast_ofNat]
  exact (split0 rot).symm

theorem evalv0 (h : Ready u m) (i : K) (r : Remaining) : pval (tag h r i) v0=W h := by
  change (ShearGd.Z h i+Z₂ h i)/((2:ℕ):K)=_
  rw [Nat.cast_ofNat]
  exact (mean0 h i).symm

end QSR.Integration.Ord.AxisField.Lower.Four0ak
