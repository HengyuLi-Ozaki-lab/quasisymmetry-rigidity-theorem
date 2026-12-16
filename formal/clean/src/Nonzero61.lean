import End61
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 11000000
set_option maxRecDepth 9000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)
variable {O : ValuationSubring K} (p : FirstCenter h O)
    (c : FastChart O (fastU h) (fastV h))
    (d : JerkChart O ((c.e:K)^2*fastT h))

include p in
theorem nonzero_general (rows : FieldRows h r) : residue O c.U ≠ 0 := by
  intro cu
  letI : CharZero (ResidueField O) := p.base.characteristic
  obtain ⟨d⟩ := jerk_chart O ((c.e:K)^2*fastT h)
  obtain ⟨ew,_,i,a,b,hi,ha,hb,fi,se,ang⟩ := field_general h r p c d rows
  rw [cu] at fi se ang
  have k3 : Reduces O (scaledJet h c.e d.w 3 (k h)) i := by
    rw [ew,show ((1:O):K) = (1:K) from rfl,jet_one]; exact hi
  have k4 : Reduces O (scaledJet h c.e d.w 4 (k h)) a := by
    rw [ew,show ((1:O):K) = (1:K) from rfl,jet_one]; exact ha
  have j4 : Reduces O (scaledJet h c.e d.w 4 (j h)) b := by
    rw [ew,show ((1:O):K) = (1:K) from rfl,jet_one]; exact hb
  have eq := norm_general h r p c d rows k3 k4 j4
  have nz : putConstant p.base (m.a:ℂ) ≠ 0 :=
    (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  rw [ew,map_one,cu,norm_center _ _ _ _ _ _ _ _ _ _ nz] at eq
  have size := fourth_sized h r p c d k3 k4 j4
  rw [ew] at size
  obtain ⟨dk,rk,sj,t⟩ := first_rates h p c d
  rw [cu] at rk
  rw [ew] at rk sj t
  simp only [show ((1:O):K) = (1:K) from rfl,jet_one] at rk sj t
  have g : FourData h r c (residue O c.V) (residue O d.T) i a b :=
    ⟨size,dk,rk,hi,ha,sj,t,hb⟩
  obtain ⟨X,Y,Z,rr,el⟩ := general_ends h r p c rows cu g
  exact zero_forbidden (c.alternatives cu) fi se ang ((mul_eq_zero.mp eq).resolve_left nz) rr el


end QSR.Integration.Ord.AxisField.Fast
