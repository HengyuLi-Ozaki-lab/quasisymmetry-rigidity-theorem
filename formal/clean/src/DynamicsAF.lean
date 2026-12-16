import StepAF
import MotorAF
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.CrossAF
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 600000000
set_option maxRecDepth 160000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η ρ : K} {co : ConstantsIn O}


theorem contradiction {x y ss p : K} {s₀ : ℂ} {s w t A B C D H F G L : ResidueField O}
    (co : ConstantsIn O) (g : Tangent69 h O η)
    (mx : x∈intrinsic h) (my : y∈intrinsic h)
    (es : ss=algebraMap ℂ K s₀) (rs : putConstant co s₀=s) (ns : s≠0)
    (dt : Pair74 h O η 1 t (t*(2-2/3))) (nt : t≠0)
    (dw : Pair74 h O η 1 w 0)
    (de : δ η= -p) (lp : Lin O ρ p (2/3) (2/3) A)
    (lP : Lin O ρ (η^2*δ x) (2/3) (2/3) A)
    (lN : Lin O ρ (η^3*δ (δ x)) (8/9) (8/9) D)
    (lJ : Lin O ρ (η^4*δ (δ (δ x))) (16/9) (16/9) F)
    (ly : Lin O ρ (η*y) (ss) (s) (s*B))
    (lv : Lin O ρ (η^2*δ y) (2*ss/3) (2*s/3) (s*C))
    (lg : Lin O ρ (η^3*δ (δ y)) (8*ss/9) (8*s/9) (s*H))
    (li : Lin O ρ (η^4*δ (δ (δ y))) (16*ss/9) (16*s/9) (s*G))
    (le : Lin O ρ η (0) (0) L)
    (r0 : -1404*A + 1160*B + 1740*C + 2106*D - 2610*H + 351*(t*L) - 156*(w*L)=0)
    (r1 : 12*A + 120*B - 12*C + 72*D + 27*F - 27*G - 72*H + 75*(t*L) + 92*(w*L)=0)
    (r2 : -693252*A + 3089080*B + 207060*C - 2475954*D + 2535624*F - 2850120*G + 3019770*H + 1421433*(t*L) + 1315644*(w*L)=0)
    (nz : A=0 → B=0 → C=0 → D=0 → H=0 → F=0 → G=0 → L=0 → False) : False := by
  letI : CharZero (ResidueField O) := co.characteristic
  have m2 : (2:K)/3 ∈ intrinsic h := div_mem (ofNat_mem _ 2) (ofNat_mem _ 3)
  have m8 : (8:K)/9 ∈ intrinsic h := div_mem (ofNat_mem _ 8) (ofNat_mem _ 9)
  have ms : ss∈intrinsic h := by rw [es];exact (intrinsic h).algebraMap_mem _
  have ds : δ ss=0 := by rw [es,Derivation.map_algebraMap]
  have d2 : δ ((2:K)/3)=0 := by simpa using const_nat 2 3
  have d8 : δ ((8:K)/9)=0 := by simpa using const_nat 8 9
  have dA : Pair74 h O η ρ A (-8*A/3 + D) := by
    convert advance co 2 (mul_mem (pow_mem g.inside 2) (intrinsic_stable h _ mx))
      m2 d2 (jetstep 2 (δ x) de) (by norm_num) lp lP lN using 1 <;> push_cast <;> ring
  have dD : Pair74 h O η ρ D (-8*A/3 - 2*D + F) := by
    convert advance co 3 (mul_mem (pow_mem g.inside 3) (intrinsic_stable h _ (intrinsic_stable h _ mx)))
      m8 d8 (jetstep 3 (δ (δ x)) de) (by norm_num) lp lN lJ using 1 <;> push_cast <;> ring
  have dB : Pair74 h O η ρ B (-A - 2*B/3 + C) := by
    apply unscale co rs ns
    have j := jetstep 1 y de
    rw [pow_one] at j
    convert advance co 1 (mul_mem g.inside my) ms ds j (by push_cast;ring)
      lp ly lv using 1 <;> push_cast <;> ring
  have dC : Pair74 h O η ρ C (-4*A/3 - 4*C/3 + H) := by
    apply unscale co rs ns
    have d : δ (2*ss/3)=0 := by
      rw [show 2*ss/3=2/3*ss by ring, Derivation.leibniz,smul_eq_mul,smul_eq_mul,ds,d2]
      ring
    convert advance co 2 (mul_mem (pow_mem g.inside 2) (intrinsic_stable h _ my))
      (div_mem (mul_mem (ofNat_mem _ 2) ms) (ofNat_mem _ 3)) d (jetstep 2 (δ y) de)
      (by push_cast;ring) lp lv lg using 1 <;> push_cast <;> ring
  have dH : Pair74 h O η ρ H (-8*A/3 + G - 2*H) := by
    apply unscale co rs ns
    have d : δ (8*ss/9)=0 := by
      rw [show 8*ss/9=8/9*ss by ring, Derivation.leibniz,smul_eq_mul,smul_eq_mul,ds,d8]
      ring
    convert advance co 3 (mul_mem (pow_mem g.inside 3) (intrinsic_stable h _ (intrinsic_stable h _ my)))
      (div_mem (mul_mem (ofNat_mem _ 8) ms) (ofNat_mem _ 9)) d (jetstep 3 (δ (δ y)) de)
      (by push_cast;ring) lp lg li using 1 <;> push_cast <;> ring
  have dl := force co g de lp.actual (by simpa only [sub_zero] using le.step : Reduces O (ρ*η) L)
  have dU : Pair74 h O η ρ (t*L) (2*(t*L)/3) := by
    convert dt.times dl using 1 <;> ring
  have dV : Pair74 h O η ρ (w*L) (-2*(w*L)/3) := by
    convert dw.times dl using 1 <;> ring
  obtain ⟨a,b,c,d,h₀,f,g₀,j,_⟩ := linear co g dA dB dC dD dH dU dV r0 r1 r2
  exact nz a b c d h₀ f g₀ ((mul_eq_zero.mp j).resolve_left nt)

end QSR.Integration.Ord.AxisField.Lower.CrossAF
