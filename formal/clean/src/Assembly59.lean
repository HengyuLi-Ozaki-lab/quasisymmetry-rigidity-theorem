import Low59
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

variable (f : Fiber δ (k h) (j h))

def TrimFailure : Prop :=
  ∃ (O : ValuationSubring K) (p : FastCenter h f O)
    (c : FastChart O (fastU h) (fastV h))
    (i t a b X Y Z W : ResidueField O),
    let J := seed58 h c
    let μ := putConstant p.base
    let z := residue O c.e
    let v := residue O c.V
    let x := μ ((m.b:ℂ)/m.a)
    let y := μ ((m.lam:ℂ)/m.a)
    residue O c.U = 0 ∧ (z=1 ∨ z=0 ∧ v=1) ∧
    Reduces O (J 3 (k h)) i ∧ Reduces O (J 3 (j h)) t ∧
    Reduces O (J 4 (k h)) a ∧ Reduces O (J 4 (j h)) b ∧
    Reduces O (J 5 (k h)) X ∧ Reduces O (J 5 (j h)) Y ∧
    Reduces O (J 6 (k h)) Z ∧ Reduces O (J 6 (j h)) W ∧
    8*i+2*1*v^2+40*1*z^2=0 ∧
    -72*i*z+8*a+6*t*v+20*1*v^2*z-160*1*z^3=0 ∧
    -2*i*v+2*b+14*t*z+12*1*v*z^2=0 ∧
    rowG57 z 1 v t x y i a b = 0 ∧
    ThreeRates z 1 v t i a b X Y Z ∧
    2*W+normH6 1 1 0 i a X v t b Y z=0 ∧
    KnownSix h c ∧
    Reduces O (((δ (k h))⁻¹)^9*(c.e:K)^4*read55 h r Block59.Bpart) 0 ∧
    Reduces O (((δ (k h))⁻¹)^10*(c.e:K)^5*δ (read55 h r Block59.Bpart)) 0 ∧
    ¬ EndRows z 1 v t x y i a b X Y Z


theorem trim_failure (rows : FieldRows h r) (mf : MeasuredFiber h f)
    (high : 5 ≤ Algebra.trdeg ℂ (intrinsic h)) : TrimFailure h r f := by
  obtain ⟨O,p,c,i,t,a,b,X,Y,Z,W,cu,alt,h3,j3,h4,j4,h5,j5,h6,j6,
    eq,e1,e2,eg,rates,last,bad⟩ := last_failure h r f rows mf high
  let pc : FirstCenter h O := ⟨p.base,p.nonzero,p.curv,p.shear,p.small,p.rate⟩
  obtain ⟨d⟩ := jerk_chart O ((c.e:K)^2*fastT h)
  obtain ⟨dk,rk,sj,_⟩ := first_rates h pc c d
  have dw := (finite_center_data h r f c d rows mf p).1
  rw [dw] at rk sj
  simp only [show ((1:O):K) = (1:K) from rfl,jet_one] at rk sj
  have known : KnownSix h c := by
    intro l lo le
    interval_cases l
    · change ((δ (k h))⁻¹)^1*(c.e:K)^0*δ (k h) ∈ O ∧
        ((δ (k h))⁻¹)^1*(c.e:K)^0*δ (j h) ∈ O
      rw [pow_one,pow_zero,mul_one]
      exact ⟨as_member dk,as_member (pc.small.mul pc.rate)⟩
    · exact ⟨as_member rk,as_member sj⟩
    · exact ⟨as_member h3,as_member j3⟩
    · exact ⟨as_member h4,as_member j4⟩
    · exact ⟨as_member h5,as_member j5⟩
    · exact ⟨as_member h6,as_member j6⟩
  have hidden := hidden_band h r pc c rows known
  exact ⟨O,p,c,i,t,a,b,X,Y,Z,W,cu,alt,h3,j3,h4,j4,h5,j5,h6,j6,eq,e1,e2,eg,rates,last,
    known,hidden.residue_zero pc.small,hidden.diff.residue_zero pc.small,bad⟩

end QSR.Integration.Ord.AxisField.Fast
