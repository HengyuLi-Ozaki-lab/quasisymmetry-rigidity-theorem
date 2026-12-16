import ForceW1f
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 440000000
set_option maxRecDepth 180000
attribute [local instance] czW1f
variable {Ω : Set V} {B u₀ : Target.Field} {Ψ : Scalar} {mark : Mark Ω B Ψ}
variable (h : Ready u₀ mark) {O : ValuationSubring K}

theorem endW1f {C : K} (dk : δ (k h)≠0) (nc : C≠0) (np : C+2≠0) (rc : conjugateK C=C)
   
    (law : C^2*realInclusion mark.b*k h^4+realInclusion mark.a*(C+2)^2=0) : False := by
  let P := k h^2*C
  let H := (C+2)/P
  let s := k h*(δ (k h))⁻¹
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have nt : s ≠ 0 := mul_ne_zero nk (inv_ne_zero dk)
  have nP : P ≠ 0 := mul_ne_zero (pow_ne_zero 2 nk) nc
  have kreal : conjugateK (k h) = k h := conjugateK_real (g:=Pivot.k mark) (fun _ => rfl)
  have preal : conjugateK P = P := by dsimp only [P];rw [map_mul,map_pow,kreal,rc]
  have e : realInclusion mark.b+realInclusion mark.a*H^2=0 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 nP)
    rw [add_mul,mul_assoc _ (H^2),←mul_pow,show H*P=C+2 from div_mul_cancel₀ _ nP,zero_mul]
    unfold P
    linear_combination law
  have d := congrArg (Df s) e
  have da (z : ℝ) : Df s (realInclusion z)=0 := by
    unfold Df
    rw [show δ (realInclusion z)=0 from Derivation.map_algebraMap _ (z:ℂ),mul_zero]
  have dh : δ H=0 := by
    rw [dadd1f,da,dmul1f,da,dpow1f,Nat.cast_ofNat,show 2-1=1 by decide,pow_one,
      Df,Df,map_zero,mul_zero] at d
    have nh := div_ne_zero np nP
    have na := (map_ne_zero realInclusion).mpr mark.a_ne
    exact (mul_eq_zero.mp (show (realInclusion mark.a*2*H*s)*δ H=0 by
      linear_combination d)).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero na two_ne_zero) nh) nt)
  obtain ⟨α,ha⟩ := realConstantW1e dh (by dsimp only [H];rw [map_div₀,preal,map_add,rc,map_ofNat])
  rw [ha,←map_pow,←map_mul,←map_add] at e
  have nz : 0 < mark.a*(mark.b+mark.a*α^2) := by
    rw [mul_add,←mul_assoc,←sq]
    exact add_pos_of_pos_of_nonneg mark.laws.elliptic (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  exact (map_ne_zero realInclusion).mpr (right_ne_zero_of_mul nz.ne') e

theorem terminalW1f {a b k j u C s : K} (na : a≠0) (nu : u≠0) (np : C+2≠0)
    (eq : u^2*(C^2+4*C+2)=8)
    (du : Df s u=u*C*(1+u^2/4)) (dc : Df s C= -C*(C+2)) (dk : Df s k=k)
    (da : Df s a=0) (db : Df s b=0) (dj : k^2*Df s j=u) :
    let J := a*j*k^2
    let H := (a*j^2+b)*k^4
    let F := Ff1 a J H u C
    Df s F=(4+4*(u^2/4*C))*F → C^2*b*k^4+a*(C+2)^2=0 := by
  intro J H F dF
  have dJ : Df s J=2*J+a*u := by
    unfold J
    simp only [dmul1f,dpow1f,da,dk,Nat.cast_ofNat,show 2-1=1 by decide,pow_one]
    linear_combination a*dj
  have dH : Df s H=4*H+2*J*u := by
    unfold H J
    simp only [dadd1f,dmul1f,dpow1f,da,db,dk,Nat.cast_ofNat,show 2-1=1 by decide,show 4-1=3 by decide,pow_one]
    linear_combination 2*a*j*k^2*dj
  obtain ⟨_,f,g⟩ := forceW1f eq du dc dk da dJ dH
  have l : Xf1 a J H u C=0 := by
    unfold F at dF
    rw [dF,sub_self] at f
    exact (mul_eq_zero.mp f.symm).resolve_left (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (pow_ne_zero 3 np) (pow_ne_zero 4 nu)) (by norm_num)))
  have h1 : C*J*u+4*a=0 := by
    rw [l,mul_zero,sub_zero,show Df s 0=0 by rw [Df,map_zero,mul_zero]] at g
    exact (mul_eq_zero.mp g.symm).resolve_left (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero (pow_ne_zero 3 np) (pow_ne_zero 2 nu)) (by norm_num)))
  unfold Xf1 at l
  have h2 : C*H=(C+4)*a := by linear_combination l-(C+3)*h1
  have h3 : C^2*J^2=2*a^2*(C^2+4*C+2) := by
    apply mul_right_cancel₀ (pow_ne_zero 2 nu)
    linear_combination (C*J*u-4*a)*h1-2*a^2*eq
  have h4 : a*H=J^2+a*b*k^4 := by unfold H J; ring
  apply mul_left_cancel₀ na
  linear_combination a*C*h2-h3-C^2*h4

end QSR.Integration.Ord.AxisField.Lower
