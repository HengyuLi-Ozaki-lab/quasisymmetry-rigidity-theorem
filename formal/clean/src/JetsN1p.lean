import JointCases152
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}
variable {e : K} {R Y z d : ResidueField O}

theorem yjetsN1p (g : MovingW0j h O e R) {v : K}
    (mv : v∈intrinsic h) (nv : v≠0) (dv : Reduces O (e*δ v/v) Y) :
    let t := (k h)⁻¹
    Reduces O (t*e*δ v/(t*v)) Y ∧
    Reduces O (t*e^2*δ (δ v)/(t*v)) ((Y+R)*Y) ∧
    Reduces O (t*e^3*δ (δ (δ v))/(t*v)) ((Y+2*R)*(Y+R)*Y) := by
  intro t
  have nt : t≠0 := inv_ne_zero (inc_ne (curvature_nonzero h))
  have unit : Reduces O (v⁻¹*v) 1 := by rw [inv_mul_cancel₀ nv];exact Reduces.one O
  obtain ⟨p,q,r⟩ := jetThirdW0j g (inv_mem mv) (inv_ne_zero nv) mv (logInvW1jS nv dv) unit
  have id (a b : K) : t*a*b/(t*v)=v⁻¹*a*b := by
    rw [mul_assoc,mul_div_mul_left _ _ nt,div_eq_inv_mul,←mul_assoc]
  rw [mul_one] at p q r
  rw [id,id,id]
  exact ⟨p,q,r⟩

theorem regularN1p (g : MovingW0j h O e R) {v : K}
    (mv : v∈intrinsic h) (nv : v≠0) (dv : Reduces O (e*δ v/v) Y)
    (md : Reduces O ((k h)⁻¹*v) d) (nd : d≠0) : Y=1 := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have inv : Reduces O (e*δ (k h)⁻¹/(k h)⁻¹) (-1) := by
    apply logInvW1jS nk
    rw [mul_div_assoc]
    change Reduces O (e*X h) 1
    rw [g.one]
    exact Reduces.one O
  have t := jetW1i h g.still (inv_mem (intrinsic_jets h 0).1) (inv_ne_zero nk) mv inv md
  have a := md.mul dv
  rw [show (k h)⁻¹*v*(e*δ v/v)=(k h)⁻¹*e*δ v by field_simp;ring] at a
  apply mul_left_cancel₀ nd
  rw [mul_one]
  simpa only [one_mul] using a.unique t

theorem dropN1p (g : MovingW0j h O e R) {v : K}
    (nv : v≠0) (small : Reduces O v⁻¹ 0)
    (md : Reduces O ((k h)⁻¹*X h) d) (mz : Reduces O ((k h)⁻¹*v) z)
    (eq : z=0 ↔ d^2= -(1/4)) : Reduces O (e/((k h)⁻¹*v)) 0 := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  by_cases nz : z=0
  · have nd : d≠0 := by intro l; have p := eq.mp nz; rw [l] at p; norm_num at p
    have t := small.div md nd
    rw [zero_div] at t
    convert t using 1
    rw [eq_inv_of_mul_eq_one_left g.one]
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring
  simpa only [zero_div] using g.te.div mz nz

end QSR.Integration.Ord.AxisField.Lower
