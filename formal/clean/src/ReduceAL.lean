import PhysicalAL
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.TestAL
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
open PackT PackT.U2 PackT.U2.GenI
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}
variable {F : Type} [_root_.Field F]

def NumericAL (h : Ready u m) (r : Remaining) (O : ValuationSubring K) (s : ℂ) : Prop :=
  let η := (X h)⁻¹
  let T := η*k h^2
  let S := algebraMap ℂ K s
  let a := realInclusion m.a
  let lam := realInclusion m.lam
  let K₀ := realInclusion r.K₀
  let z := centre h s
  let R := Ratio h s
  let x := P h+2
  let y := η*δ (P h)
  let E := 4*z+4*z^2*R
  (8*E*pC x y z E+η*qC x y z E T (W h) (S/T^2) (a*(K₀-4*lam)/S) (a*lam/S))/η^2 ∈ O

theorem assemble (r : Remaining) (g : Tangent69 h O (X h)⁻¹)
    (v : Env2v O (nuAI h r s)) (nz : centre h s ≠ 0)
    (four : FourthAI h r O s) : NumericAL h r O s := by
  let η := (X h)⁻¹
  let T := η*k h^2
  let S := algebraMap ℂ K s
  let z := centre h s
  let Z := z2g h s
  let a := realInclusion m.a
  let lam := realInclusion m.lam
  let K₀ := realInclusion r.K₀
  let V := 4*z+4*z^2*Ratio h s
  let σ := table (nuAI h r s)
  have eq : 2*σ 2*σ 0 = V*σ 4 := by
    change 2*(S/2)*T = (4*z+4*z^2*((S*T*Z⁻¹-4*z)/(4*z^2)))*Z
    rw [mul_div_cancel₀ _ (mul_ne_zero (by norm_num) (pow_ne_zero _ nz)),add_sub_cancel,
        mul_assoc _ Z⁻¹ Z,inv_mul_cancel₀ (show Z ≠ 0 from v.nz)]
    ring
  obtain ⟨a',b',c',_,_,ic,ca,cb,_,ip⟩ := four
  have mm := extract (env v) g.ne (as_member g.tiny) eq v.nz v.iz ca cb ic ip
  have yy : σ 5-(σ 11-2)*σ 11 = η*δ (P h) := by
    change η*δ (P h)-(-(P h)*(P h+2))-(P h+2-2)*(P h+2)=_
    ring
  have zz : σ 6 + σ 11 = z := by
    change z-(P h+2)+(P h+2)=z
    ring
  have ll : 2*σ 2= S := by change 2*(S/2)=S;ring
  have jj : σ 1*(σ 14-4*σ 13)/2=a*(K₀-4*lam)/S := by
    change a/(S/2)*(K₀-4*lam)/2=_
    ring
  have ii : σ 1*σ 13/2=a*lam/S := by
    change a/(S/2)*lam/2=_
    ring
  dsimp only at mm
  rw [yy,zz,ll,jj,ii] at mm
  exact mm

end QSR.Integration.Ord.AxisField.Lower.TestAL
