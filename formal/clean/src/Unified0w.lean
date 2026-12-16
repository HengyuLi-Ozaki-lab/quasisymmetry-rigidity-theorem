import Project0w
import Results0w
import Final0v
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Fast0w
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 24000000
set_option maxRecDepth 90000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {w x : ResidueField O}

theorem derivativeSmall (g : TangentT1 h O) {z : K} (mz : z∈intrinsic h)
    (sm : Reduces O (z/k h) 0) : Reduces O (δ z/k h) 0 := by
  have eq : z/k h*(δ z/z)=δ z/k h := by
    by_cases nz : z=0
    · simp [nz]
    have nk : k h≠0 := inc_ne (curvature_nonzero h)
    field_simp
    ring
  have t := g.2.2.1 _ mz
  rw [one_mul] at t
  rw [←eq]
  exact smulW1f sm t

theorem compactSmallDirect (r : Remaining) (rows : FieldRows h r) (g : TangentT1 h O)
    (co : ConstantsIn O) (sk : Reduces O (k h)⁻¹ 0) (sm : Reduces O (FaceZ.torque h/k h) 0)
    (rw : Reduces O (W h) w) (rx : Reduces O (X h) x) :
    compact (putConstant co (m.a:ℂ)) (putConstant co (m.b:ℂ)) (putConstant co (m.lam:ℂ))
      (putConstant co (r.p₂ 0:ℂ)) (putConstant co (r.p₂ 1:ℂ)) (putConstant co (r.p₂ 2:ℂ)) w x = 0 := by
  letI : CharZero (ResidueField O) := co.characteristic

  have rf := derivativeSmall g (torsion_mem h) sm
  have rj := derivativeSmall g (intrinsic_stable h _ (torsion_mem h)) rf
  have ro := derivativeSmall g (intrinsic_stable h _ (intrinsic_stable h _ (torsion_mem h))) rj
  have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have xg (n : ℕ) := (g.2.2.2 _ (l (first_coords h).2.2.2) n).1 g.1
  have rd := Reduces.self (⟨_,xg 1⟩:O)
  have re := Reduces.self (⟨_,xg 2⟩:O)
  have v := fullRed r rows g co sk rw rx rd re sm rf rj ro
  rw [zeroMode] at v
  have a := (map_ne_zero (putConstant co)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  exact (mul_eq_zero.mp v).resolve_left
    (mul_ne_zero (show (12:ResidueField O)≠0 by norm_num) (pow_ne_zero _ a))

end QSR.Integration.Ord.AxisField.Lower.Fast0w
