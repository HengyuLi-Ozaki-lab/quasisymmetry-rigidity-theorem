import Assembly135
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 68000000
set_option maxRecDepth 64000


variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

variable {O : ValuationSubring K} {η : K}

theorem actual137 {co : ConstantsIn O} {v b d w u₁ z₂ u₂ γ z₃ u₃ : ResidueField O} {i : ℂ}
    (st : Reduces O (k h)⁻¹ 0) (hw : Reduces O (W h) w)
    (chart : Chart95 h r O co v η i b d)
    (pt : Points96 h O η i u₁ z₂ u₂ γ)
    (drive : Drive100 h r O η i b d u₁)
    (pZ : Reduces O (η^3*δ^[3] (big95 h i)/big95 h i) z₃)
    (pJ : Reduces O (η^3*δ^[3] (little95 h i)/little95 h i) u₃)
    (gt : putConstant co (m.a:ℂ)*γ/(2*d) = -2*(u₁/d)) (nt : u₁/d ≠ 0) :
    let a := realInclusion m.a
    let A := (k h)⁻¹^2
    let Z := big95 h i
    let J := little95 h i
    let ρ := Z/δ Z
    let E := ρ*Z/(2*a)
    let T := ρ*δ J/J
    let V := ρ^2*δ^[2] Z/Z
    let U := ρ^2*δ^[2] J/J
    let F := ρ^3*δ^[3] Z/Z
    let L := ρ^3*δ^[3] J/J
    let G := a*ρ/(2*A*J)
    let σ := slots131 (algebraMap ℂ K i) G a (realInclusion m.b) (realInclusion m.lam)
      (realInclusion r.K₀) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1))
      (realInclusion (r.p₂ 2)) A (1/(A*Z)) (W h) (T/G) (E/G^2) (V/G) (U/G) (F/G) (L/G)
    let t := u₁/d
    let q := putConstant co (m.a:ℂ)*γ/(2*d)
    Reduces O ((G+2*T)/E) (t-4+5/t) → Reduces O (V/E) (2-5/t) →
    (∀ j, σ j ∈ O) ∧ G ≠ 0 ∧ q ≠ 0 ∧ Reduces O G q ∧
    Reduces O (T/G) (-1/2) ∧ Reduces O (E/G^2) 0 ∧
    Reduces O ((1+2*(T/G))/(E/G^2)) (-(q^2+8*q+20)/2) ∧
    Reduces O ((V/G)/(E/G^2)) (2*q+10) ∧ Reduces O ((U/G)/(E/G^2)) (3*q) := by
  intro a A Z J ρ E T V U F L G σ t q rGT rV
  letI : CharZero (ResidueField O) := co.characteristic
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  obtain ⟨_,_,_,_,nd,_⟩ := id chart
  obtain ⟨_,_,_,re,p⟩ := drive
  obtain ⟨scale,rT,rv,ru,rg,_⟩ := lifts102 h r chart pt
  obtain ⟨_,_,_,_,_,praw⟩ := rates102 h r chart
  rw [praw] at p
  change Reduces O ((V+2*T+U+G)/E) (1+t) at p
  change Reduces O (η/ρ) d at scale
  change Reduces O G q at rg
  change Reduces O T t at rT
  change Reduces O E 0 at re
  change t ≠ 0 at nt
  change q = -2*t at gt
  have nq : q ≠ 0 := by rw [gt]; exact mul_ne_zero (neg_ne_zero.mpr two_ne_zero) nt
  have ng := rg.nonzero nq
  have rx : Reduces O (T/G) (-1/2) := by
    convert rT.div rg nq using 1
    rw [gt]
    field_simp [nt]
  have rz : Reduces O (E/G^2) 0 := by
    simpa only [zero_div] using re.div (rg.pow 2) (pow_ne_zero _ nq)
  have rU : Reduces O (U/E) 3 := by
    convert (p.sub rV).sub rGT using 1 <;> ring
  have lift3 (Y H : K) {z : ResidueField O} (red : Reduces O (η^3*Y/H) z) :
      Reduces O (ρ^3*Y/H) (z/d^3) := by
    have nh := (div_ne_zero_iff.mp (scale.nonzero nd)).1
    convert red.div (scale.pow 3) (pow_ne_zero _ nd) using 1
    rw [div_pow η ρ 3,div_div_eq_mul_div (η^3*Y/H)]
    apply (eq_div_iff (pow_ne_zero 3 nh)).mpr
    ring
  have rA : Reduces O A 0 := by simpa only [zero_pow (by decide : 2 ≠ 0)] using st.pow 2
  have rF : Reduces O F (z₃/d^3) := lift3 _ Z pZ
  have rL : Reduces O L (u₃/d^3) := lift3 _ J pJ
  have mem := (memory131 h r chart).2 (as_member rA) (as_member hw) (as_member rg)
    (as_member rx) (as_member rz) (as_member (rv.div rg nq)) (as_member (ru.div rg nq))
    (as_member (rF.div rg nq)) (as_member (rL.div rg nq))
  have collapse (B : K) : (B/G)/(E/G^2) = B/E*G := by
    rw [div_div_eq_mul_div, pow_two, ← mul_assoc, div_mul_cancel₀ _ ng]
    ring
  refine ⟨mem,ng,nq,rg,rx,rz,?_,?_,?_⟩
  · rw [show 1+2*(T/G)=(G+2*T)/G by rw [add_div,div_self ng,mul_div_assoc],collapse]
    convert rGT.mul rg using 1
    rw [gt]
    field_simp [nt]
    ring
  · rw [collapse]
    convert rV.mul rg using 1
    rw [gt]
    field_simp [nt]
    ring
  · rw [collapse]
    exact rU.mul rg

end QSR.Integration.Ord.AxisField.Lower
