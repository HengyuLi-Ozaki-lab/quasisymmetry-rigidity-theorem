import DefsAV
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.DiffAX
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
open TestAL JointAR RawAP StationAV


theorem clock (s : ℂ) (r : Remaining) (g : Tangent69 h O (X h)⁻¹)
    (face : FaceW2 h O co v t p c q e) :
    let η := (X h)⁻¹
    let T := η*k h^2
    let S := algebraMap ℂ K s
    let a := realInclusion m.a
    let lam := realInclusion m.lam
    let K₀ := realInclusion r.K₀
    let E := S*T*(z2g h s)⁻¹
    let N := centre h s


    δ η= -P h ∧ η*δ E=(2-N)*E ∧ η*δ T=(2-P h)*T ∧
    η*δ (S/T^2)=2*(P h-2)*(S/T^2) ∧ δ (a*(K₀-4*lam)/S)=0 := by
  intro η T S a lam K₀ E N
  let z := z2g h s
  let J₀ := a*(K₀-4*lam)/S
  have hx : η*X h=1 := inv_mul_cancel₀ (fun h0 => g.ne (by rw [h0,inv_zero]))
  have de : δ η= -P h := by
    dsimp only [η,P]
    rw [Derivation.leibniz_inv,smul_eq_mul]
    ring
  have dE : η*δ E=(2-N)*E := Force2aa.dscale η z (P h) N s hx rfl de

  have dt' : η*δ T=(2-P h)*T := by
    have nk := inc_ne (curvature_nonzero h)
    have dk : η*δ (k h) = k h := by
      unfold X at hx
      rw [←mul_div_assoc] at hx
      exact (div_eq_one_iff_eq nk).mp hx
    unfold T
    simp only [sq,Derivation.leibniz,smul_eq_mul,de]
    linear_combination 2*η*k h*dk
  have nt := face.speed.nonzero face.nt
  have dl : η*δ (S/T^2)=2*(P h-2)*(S/T^2) := by
    have dS : δ S = 0 := Derivation.map_algebraMap δ _
    have dtt : η*δ (T^2)=2*(2-P h)*T^2 := by
      rw [sq,Derivation.leibniz,smul_eq_mul]
      linear_combination 2*T*dt'
    rw [deriv_div δ _ _ (pow_ne_zero _ nt),dS,zero_mul,zero_sub,←mul_div_assoc]
    rw [show η* -(S*δ (T^2))= -S*(η*δ (T^2)) by ring,dtt]
    have ne2 : T^2≠0 := pow_ne_zero 2 nt
    rw [div_eq_iff (pow_ne_zero _ ne2),sq (T^2)]
    rw [mul_assoc (2*(P h-2)),←mul_assoc (S/T^2),div_mul_cancel₀ _ ne2]
    ring
  have dj : δ J₀=0 := by
    have q := Derivation.map_algebraMap δ ((m.a:ℂ)*((r.K₀:ℂ)-4*(m.lam:ℂ))/s)
    simp only [map_div₀,map_mul,map_sub,map_ofNat] at q
    exact q
  exact ⟨de,dE,dt',dl,dj⟩

end QSR.Integration.Ord.AxisField.Lower.DiffAX
