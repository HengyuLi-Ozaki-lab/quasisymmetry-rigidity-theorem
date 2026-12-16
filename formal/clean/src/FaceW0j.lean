import ClockW0j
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
variable {R Y z B1 D : ResidueField O}
theorem positiveW0j (g : MovingW0j h O η R) {γ : K} (mg : γ∈intrinsic h)
    (ng : γ≠0) (dg : Reduces O (η*δ γ/γ) (-Y)) (sm : Reduces O (γ*k h) 0) :
    PosIW1i (Y-1) := by
  have mk : k h∈intrinsic h := (intrinsic_jets h 0).1
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have ok : η*δ (γ*k h)/(γ*k h)=η*δ γ/γ+η*X h := by
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,X]
    field_simp
    ring
  have q : Reduces O (η*δ (γ*k h)/(γ*k h)) (-Y+1) := by
    rw [ok,g.one];exact dg.add (Reduces.one O)
  have e := g.strict _ (mul_mem mg mk) (mul_ne_zero ng nk) sm _ q
  rwa [show -(-Y+1)=Y-1 by ring] at e

theorem faceW0j (r : Remaining) (rows : FieldRows h r) (g : MovingW0j h O η R)
    (co : ConstantsIn O)
    {γ : K} (mg : γ∈intrinsic h) (ng : γ≠0)
    (dg : Reduces O (η*δ γ/γ) (-Y))
    (mz : Reduces O (γ*V76 h) z) (mb : Reduces O (γ*k h) B1) (md : Reduces O (γ*X h) D) :
    let a := putConstant co (m.a:ℂ)
    (Y-R)*D=0 ∧ z^2*Y*(2*Y+R-2)+4*D^2*a^2*R*(3*R-2)+a^2*R*B1^2=0 := by
  intro a
  obtain ⟨t,q⟩ := jet2W1i h g.still g.me g.ne mg ng vmemW1i g.de dg mz
  obtain ⟨d,f⟩ := xjetsW1i h g.still g.me g.ne g.one g.de
  refine ⟨?_,valueW1i h r rows co g.st g.iw g.te g.one g.dw mz mb md d f t q⟩
  have low : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have since := jetW1i h g.still mg ng (low (first_coords h).2.2.2) dg md
  have w := md.mul d
  rw [show γ*X h*(η^2*δ (X h))=γ*η*δ (X h)*(η*X h) by ring,g.one,mul_one] at w
  linear_combination since.unique w

theorem boundW0j (r : Remaining) (rows : FieldRows h r) (g : MovingW0j h O η R)
    {γ : K} (ng : γ ≠ 0) (mk : γ*k h ∈ O) (mx : γ*X h ∈ O) :
    γ*V76 h∈O := by
  by_contra pole
  have co : ConstantsIn O := g.co
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨e,one,_,s⟩ := pole_inverse pole
  have sm : Reduces O (γ*V76 h)⁻¹ 0 := ⟨e,eq_inv_of_mul_eq_one_left one,s⟩
  have small (v : K) (mv : γ*v ∈ O) : Reduces O ((V76 h)⁻¹*v) 0 := by
    have b := smulW1f sm mv
    rwa [mul_inv,mul_mul_mul_comm,inv_mul_cancel₀ ng,one_mul] at b
  have nv : V76 h≠0 := by intro z;rw [z,mul_zero] at pole;exact pole O.zero_mem
  have mv : (V76 h)⁻¹∈intrinsic h := inv_mem (vmemW1i (h:=h))
  obtain ⟨y,dt⟩ : ∃ y, Reduces O (η*δ (V76 h)⁻¹/(V76 h)⁻¹) y :=
    ⟨_,Reduces.self (⟨_,g.log _ mv⟩:O)⟩
  have dv : Reduces O (η*δ (V76 h)⁻¹/(V76 h)⁻¹) (- -y) := by rwa [neg_neg]
  have unit : Reduces O ((V76 h)⁻¹*V76 h) 1 := by rw [inv_mul_cancel₀ nv];exact Reduces.one O
  have y1 := positiveW0j g mv (inv_ne_zero nv) dv (small _ mk)
  have a := (faceW0j r rows g co mv (inv_ne_zero nv) dv unit (small _ mk) (small _ mx)).2
  apply dominantW1i g.pos y1
  linear_combination a

theorem ratiosW0j (r : Remaining) (rows : FieldRows h r) (g : MovingW0j h O η R)
    (co : ConstantsIn O) : RatiosW1i h O co := by
  letI : CharZero (ResidueField O) := co.characteristic
  let a := putConstant co (m.a:ℂ)
  have na : a ≠ 0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have nr := nonzeroIW1i g.pos
  constructor
  · intro xk
    have mγ := inv_mem (show k h∈intrinsic h from (intrinsic_jets h 0).1)
    have hb : Reduces O ((k h)⁻¹*k h) 1 := by rw [inv_mul_cancel₀ nk];exact Reduces.one O
    have dg : Reduces O (η*δ ((k h)⁻¹)/(k h)⁻¹) (-1) := by
      have q : η*δ ((k h)⁻¹)/(k h)⁻¹ = -(η*X h) := by
        rw [Derivation.leibniz_inv,smul_eq_mul,X]
        field_simp
        ring
      rw [q,g.one]
      exact (Reduces.one O).neg
    rw [div_eq_inv_mul] at xk
    obtain ⟨d,md⟩ : ∃ d, Reduces O ((k h)⁻¹*X h) d := ⟨_, Reduces.self (⟨_,xk⟩:O)⟩
    have iz := boundW0j r rows g (inv_ne_zero nk) (as_member hb) xk
    obtain ⟨z,hz⟩ : ∃ z, Reduces O ((k h)⁻¹*V76 h) z := ⟨_,Reduces.self (⟨_,iz⟩:O)⟩
    obtain ⟨e,f⟩ := faceW0j r rows g co mγ (inv_ne_zero nk) dg hz hb md
    have eq : z^2+a^2+4*a^2*d^2=0 := by
      apply mul_left_cancel₀ nr
      rw [mul_zero]
      linear_combination f+12*a^2*d*R*e
    refine ⟨d,z,by rwa [div_eq_inv_mul],by rwa [div_eq_inv_mul],eq,?_⟩
    constructor
    · intro z0
      rw [z0] at eq
      apply mul_left_cancel₀ (pow_ne_zero 2 na)
      linear_combination eq/4
    · intro de
      apply sq_eq_zero_iff.mp
      linear_combination eq-4*a^2*de
  · intro bad
    obtain ⟨c,one,_,s⟩:=pole_inverse bad
    have qi := eq_inv_of_mul_eq_one_left g.one
    have sm : Reduces O (η*k h) 0 := by
      refine ⟨c,?_,s⟩
      rw [qi,←div_eq_inv_mul,←inv_div]
      exact eq_inv_of_mul_eq_one_left one
    have dg : Reduces O (η*δ η/η) (-R) := by rw [mul_div_cancel_left₀ _ g.ne];exact g.de
    have pr := positiveW0j g g.me g.ne dg sm
    have hn := mul_ne_zero nr (polarIW1i pr)
    have md : Reduces O (η*X h) 1 := by rw [g.one];exact Reduces.one O
    have iz := boundW0j r rows g g.ne (as_member sm) (as_member md)
    obtain ⟨z,hz⟩ : ∃ z, Reduces O (η*V76 h) z := ⟨_,Reduces.self (⟨_,iz⟩:O)⟩
    have f := (faceW0j r rows g co g.me g.ne dg hz sm md).2
    have eq : z^2+4*a^2=0 := by
      apply mul_left_cancel₀ hn
      rw [mul_zero]
      linear_combination f
    refine ⟨z,by rwa [div_eq_inv_mul,←qi],?_,eq⟩
    intro hz0
    rw [hz0,zero_pow (by decide : 2≠0),zero_add] at eq
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 na) eq

end QSR.Integration.Ord.AxisField.Lower
