import Clock128
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16600000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}


theorem realize128 {co : ConstantsIn O} {v b d t μ : ResidueField O} {i : ℂ}
    (st : Reduces O (k h)⁻¹ 0) (tan : Tangent69 h O η)
    (chart : Chart95 h r O co v η i b d) :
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
    Seed110 O ρ E T V U F L G G 0 t 1 → G ≠ 0 → Reduces O (G^2/E) μ →
    μ ≠ 0 →
    Expansion128 h O ρ G Z (test126 G (T/G) (G^2/E) (E/G^2)) t μ →
    Reduces O (ρ*δ (test126 G (T/G) (G^2/E) (E/G^2))/G^2) (expected126 t μ) := by
  intro a A Z J ρ E T V U F L G s ng tiny nu exp
  letI : CharZero (ResidueField O) := co.characteristic
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  obtain ⟨_,_,nb,nx₀,nd,hb,_,mz,_,_,nz,_,rz,_,_,rate,_⟩ := id chart
  change Z ∈ intrinsic h at mz
  change Z ≠ 0 at nz
  change Reduces O (A*Z) _ at rz
  have nA : A ≠ 0 := pow_ne_zero 2 (inv_ne_zero (inc_ne (curvature_nonzero h)))
  have nZ₁ : δ Z ≠ 0 := right_ne_zero_of_mul (div_ne_zero_iff.mp (rate.nonzero nd)).1
  have clock : ρ*δ Z=Z := div_mul_cancel₀ _ nZ₁
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have unit := mul_ne_zero two_ne_zero nx₀
  have rA : Reduces O A 0 := by simpa only [zero_pow (by decide : 2 ≠ 0)] using st.pow 2
  have iz : Reduces O (1/Z) 0 := by
    have q := (rA.mul (Reduces.one O)).div rz unit
    rwa [mul_div_mul_left _ _ nA,zero_mul,zero_div] at q
  have scale : Reduces O (η/ρ) d := by
    unfold ρ
    rw [div_div_eq_mul_div]
    exact rate
  obtain ⟨_,me,mt,_,_,mg⟩ := memory102 h r chart
  obtain ⟨dt,dg⟩ := small119 co ng tiny s.st s.sg s.rv s.rt s.rg s.sol
  have j := jets110 co s
  have vg := j.sv
  rw [zero_sub,← neg_mul] at vg
  obtain ⟨dx,dy⟩ := ratios124 co ng s.ne nu s.st tiny dt dg vg s.rate
  let x := T/G
  let y := G^2/E
  let z := E/G^2
  have yz : y*z=1 := by
    unfold y z
    rw [div_mul_div_cancel₀ s.ne,div_self (pow_ne_zero 2 ng)]
  have rz : Reduces O z (1/μ) := by
    unfold z
    rw [one_div,← inv_div]
    exact tiny.inv nu
  have dz : Reduces O (ρ*δ z/G) (-(1/μ)) := by
    have de := congrArg δ yz
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.map_one_eq_zero] at de
    have eq : ρ*δ z/G= -(ρ*δ y/G)*z*z := by
      linear_combination (ρ*z/G)*de - (ρ*δ z/G)*yz
    rw [eq]
    convert (dy.neg.mul rz).mul rz using 1
    field_simp
  have mX : x ∈ intrinsic h := div_mem mt mg
  have mY : y ∈ intrinsic h := div_mem (pow_mem mg 2) me
  have mZ : z ∈ intrinsic h := div_mem me (pow_mem mg 2)
  have p : Flow124 h O ρ G x t ((1/μ+t+2*t^2)/2) := ⟨mX,s.st,dx⟩
  have q : Flow124 h O ρ G z (1/μ) (-(1/μ)) := ⟨mZ,rz,dz⟩
  have ms : test126 G x y z ∈ intrinsic h := by
    have n (i : ℕ) : (i:K) ∈ intrinsic h := natCast_mem _ i
    exact add_mem (add_mem (add_mem (n 11) (mul_mem (n 32) mX))
      (mul_mem (mul_mem mY mX) (add_mem (one_mem _) (mul_mem (n 2) mX))))
      (mul_mem mg (sub_mem (add_mem (mul_mem (n 19) mX) (mul_mem (n 30) (pow_mem mX 2)))
        (mul_mem (n 13) mZ)))
  have l := dg.div tiny nu
  rw [div_div_eq_mul_div _ (G^2),div_mul_cancel₀ _ s.ne] at l
  exact clock128 h co tan nd scale ng nz clock iz mg mz ms s.rg l j.dg p q exp

end QSR.Integration.Ord.AxisField.Lower

