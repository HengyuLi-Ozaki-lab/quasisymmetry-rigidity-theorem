import FiniteW1c
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 18000000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {ε : K} {e : O}
def ReflectedW1c (O : ValuationSubring K) : Prop :=
  let D := fun a : K => δ a/δ (k h)
  let q := D (j h)
  let ε := (δ (k h))⁻¹
  ∃ u d f m y z : ResidueField O,
    Reduces O (k h^3*q) u ∧ Reduces O (k h^4*D q) d ∧
    Reduces O (k h^5*D (D q)) f ∧ Reduces O (k h^6*D (D (D q))) m ∧
    Reduces O (ε^2*(k h*δ^[2] (k h))) y ∧
    Reduces O (ε^3*(k h^2*δ^[3] (k h))) z ∧
    u ≠ 0 ∧ 4+u^2 ≠ 0 ∧ FaceW1c u d f m y z ∧
    (3*(d+3*u)*(4+u^2)=0 ↔ δ (k h^3*q)=0) ∧
    (δ (k h^3*q)=0 → δ (2*j h+k h*q)=0)

theorem reflectW1c (curve : CurveFastW1b h) {O : ValuationSubring K}
    (inc : ∀ z ∈ Positions h, z ∈ O) (out : X h ∉ O) (p : curvedFaceW1c h O) :
    ReflectedW1c h O := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have co : ConstantsIn O := fun z => inc _ ((Positions h).algebraMap_mem z)
  letI : CharZero (ResidueField O) := co.characteristic
  let q := δ (j h)/δ (k h)
  let D := δ q/δ (k h)
  obtain ⟨u₀,d,f,g,y,z,ru,rd,rf,rm,ry,rz,nu,nq,face⟩ := p
  change Reduces O (k h^3*q) u₀ at ru
  change Reduces O (k h^4*D) d at rd
  have three : Reduces O 3 3 := by simpa only [map_ofNat] using co.specialize (3:ℂ)
  have s := rd.add (three.mul ru)
  obtain ⟨mk,mw⟩ := positions_mem h
  have mq : q ∈ Positions h := curve.1 _ (shear_first h mk mw).1
  have md : D ∈ Positions h := curve.1 _ mq
  have dk : δ (k h) ≠ 0 := by
    intro eq
    apply out
    rw [X,eq,zero_div]
    exact O.zero_mem
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have dq : δ q = D * δ (k h) := (div_mul_cancel₀ _ dk).symm
  have dj : δ (j h) = q * δ (k h) := (div_mul_cancel₀ _ dk).symm
  have deriv : k h * δ (k h^3*q) = δ (k h)*(k h^4*D+3*(k h^3*q)) := by
    rw [Derivation.leibniz,Derivation.leibniz_pow,dq]
    simp only [nsmul_eq_mul,smul_eq_mul,Nat.cast_ofNat,show 3-1=2 by decide]
    ring
  have eq : d+3*u₀ = 0 ↔ k h^4*D+3*(k h^3*q) = 0 := by
    constructor
    · intro zero
      by_contra nz
      have mem := add_mem (mul_mem (pow_mem mk 4) md)
        (mul_mem (natCast_mem (Positions h) 3) (mul_mem (pow_mem mk 3) mq))
      obtain ⟨w,nw,pw⟩ := base_unit67 inc ⟨_,mem⟩ (fun t => nz (congrArg Subtype.val t))
      exact nw ((pw.unique s).trans zero)
    · intro e
      rw [e] at s
      exact s.unique (Reduces.zero O)
  refine ⟨u₀,d,f,g,y,z,ru,rd,rf,rm,ry,rz,nu,nq,face,?_,?_⟩
  · change 3*(d+3*u₀)*(4+u₀^2)=0 ↔ δ (k h^3*q)=0
    rw [mul_eq_zero,mul_eq_zero,eq]
    simp only [show (3:ResidueField O) ≠ 0 by norm_num,nq,false_or,or_false]
    rw [← mul_eq_zero_iff_left dk,← deriv,mul_eq_zero_iff_left nk]
  · change δ (k h^3*q)=0 → δ (2*j h+k h*q)=0
    intro e
    rw [map_add,Derivation.leibniz,Derivation.leibniz,derivative_numeral δ 2,dq,dj]
    simp only [smul_eq_mul,mul_zero,add_zero]
    apply mul_left_cancel₀ (pow_ne_zero 3 nk)
    linear_combination k h*e-deriv

end QSR.Integration.Ord.AxisField.Lower
namespace QSR.Integration
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8000000

theorem witness_finiteW1c (bad : Witness80 1) :
    ∃ (Ω : Set V) (B : Target.Field) (p ψ : Scalar) (u : Target.Field)
      (m : Mark Ω B ψ) (r : Remaining) (h : Ready u m),
      Domain Ω ∧ Equilibrium Ω B p ∧ StrongQS Ω B p ψ u ∧ m.Sections u p r ∧ FieldRows h r ∧
      Selected80 h 1 ∧ Transcendental ℂ (Third.k h) ∧ Transcendental ℂ (W h) ∧
      (CurvatureTwo h ∨ (IsAlgebraic (IntermediateField.adjoin ℂ ({Third.k h} : Set K)) (W h) ∧
        FastTwo h (Third.k h) (X h) ∧ δ (Third.j h) ≠ 0 ∧ CurveFastW1b h ∧ ClockW1c h ∧
        ∀ O : ValuationSubring K, (∀ z ∈ Positions h, z ∈ O) → X h ∉ O → ReflectedW1c h O)) := by
  obtain ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,tk,tw,arms⟩ := witness_clockW1c bad
  refine ⟨Ω,B,p,ψ,u,m,r,h,dom,eq,qs,sec,rows,sel,tk,tw,?_⟩
  rcases arms with c|⟨q,f,dj,cur,clk⟩
  · exact Or.inl c
  · exact Or.inr ⟨q,f,dj,cur,clk,fun O inc out =>
      reflectW1c h cur inc out (finiteW1c h r rows cur clk inc out)⟩

end QSR.Integration
