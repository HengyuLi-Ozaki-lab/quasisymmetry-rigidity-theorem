import Equations86
import Carry86
import Read86
import Low86
import Slots86
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

set_option maxHeartbeats 5000000000
set_option maxRecDepth 300000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η τ σ : K} {n j : ℕ}

def defect86 := (hz83 h 1)^2+(vt83 h 1)^2

structure Observation86 (O : ValuationSubring K) (τ σ : K)
    (d p c f q z r₃ M N L T e s : ResidueField O) : Prop where
  nonzero : σ ≠ 0
  divisor : Reduces O σ s
  d1 : Reduces O (τ * hz83 h 1) d
  p1 : Reduces O (τ * vt83 h 1) p
  quad : Reduces O (τ^2 * defect86 h / σ) c
  edge : Reduces O (τ/eps83 h/σ) e
  x2 : Reduces O (τ^2 * hz83 h 2 / σ) f
  y2 : Reduces O (τ^2 * vt83 h 2 / σ) q
  x3 : Reduces O (τ^3 * hz83 h 3 / σ) z
  y3 : Reduces O (τ^3 * vt83 h 3 / σ) r₃
  x4 : Reduces O (τ^4 * hz83 h 4 / σ) M
  y4 : Reduces O (τ^4 * vt83 h 4 / σ) N
  x5 : Reduces O (τ^5 * hz83 h 5 / σ) L
  y5 : Reduces O (τ^5 * vt83 h 5 / σ) T

theorem equations86 (rows : FieldRows h r) (cert : Tests86)
    (co : ConstantsIn O) {w v : ResidueField O}
    (st : Reduces O (k h)⁻¹ 0) (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (g : Tangent69 h O η) (nx : X h ≠ 0) (vel : Speed83 h O η τ)
    (sy : Reduces O (vt83 h 0) 0) (sm : Reduces O (τ/eps83 h) 0)
    {d p c f q z r₃ M N L T e s : ResidueField O}
    (obs : Observation86 h O τ σ d p c f q z r₃ M N L T e s) :
    Equations86 (putConstant co (m.a:ℂ)) (putConstant co (m.b:ℂ)) w d p c f q z r₃ M N L T e s := by
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have nb : beta83 h ≠ 0 := div_ne_zero vel.en (pow_ne_zero _ (inv_ne_zero nk))
  have ns := obs.nonzero
  obtain ⟨one,hr,vr⟩ := normalized84 h nx
  have pairs : Divided86 h O τ σ := by
    intro i hi
    interval_cases i
    · simp only [show ¬ 2 ≤ (0:ℕ) by decide,if_false,pow_zero,one_mul,div_one,one]
      exact ⟨O.one_mem,as_member sy⟩
    · simp only [show ¬ 2 ≤ (1:ℕ) by decide,if_false,pow_zero,pow_one,div_one]
      exact ⟨vel.horizontal,vel.vertical⟩
    · simp only [show 2 ≤ (2:ℕ) by decide,if_true,pow_one]
      exact ⟨as_member obs.x2, as_member obs.y2⟩
    · simp only [show 2 ≤ (3:ℕ) by decide,if_true,pow_one]
      exact ⟨as_member obs.x3, as_member obs.y3⟩
    · simp only [show 2 ≤ (4:ℕ) by decide,if_true,pow_one]
      exact ⟨as_member obs.x4, as_member obs.y4⟩
    · simp only [show 2 ≤ (5:ℕ) by decide,if_true,pow_one]
      exact ⟨as_member obs.x5, as_member obs.y5⟩

  have sl := cap86 h r co st g (as_member hw) (as_member hu) nx pairs
  have ha : Reduces O (realInclusion m.a) _ := co.specialize (m.a:ℂ)
  have hb : Reduces O (realInclusion m.b) _ := co.specialize (m.b:ℂ)
  have ht := st
  have hx : Reduces O (beta83 h*hor81 h 0) 1 := by rw [hr,one];exact Reduces.one O
  have hy : Reduces O (beta83 h*ver81 h 0) 0 := by rw [vr];exact sy
  have hd : Reduces O (τ*beta83 h*hor81 h 1) d := by rw [mul_assoc,hr];exact obs.d1
  have hp : Reduces O (τ*beta83 h*ver81 h 1) p := by rw [mul_assoc,vr];exact obs.p1
  have hc : Reduces O (τ^2*beta83 h^2*Delta82 h/σ) c := by
    have val := obs.quad
    rw [defect86,← hr,← vr,mul_pow,mul_pow] at val
    convert val using 1
    unfold Delta82
    ring
  have he : Reduces O (τ*(k h)^2/beta83 h/σ) e := by
    have val := obs.edge
    convert val using 1
    rw [beta83,div_div_eq_mul_div,mul_assoc,← mul_pow,mul_inv_cancel₀ nk,one_pow,mul_one]
  have hσ := obs.divisor
  have hβ := vel.bs
  have hf₁ : Reduces O (τ^2*beta83 h*hor81 h 2/σ) f := by rw [mul_assoc,hr];exact obs.x2
  have hq₁ : Reduces O (τ^2*beta83 h*ver81 h 2/σ) q := by rw [mul_assoc,vr];exact obs.y2
  have hz₁ : Reduces O (τ^3*beta83 h*hor81 h 3/σ) z := by rw [mul_assoc,hr];exact obs.x3
  have hr₁ : Reduces O (τ^3*beta83 h*ver81 h 3/σ) r₃ := by rw [mul_assoc,vr];exact obs.y3
  have hM₁ : Reduces O (τ^4*beta83 h*hor81 h 4/σ) M := by rw [mul_assoc,hr];exact obs.x4
  have hN₁ : Reduces O (τ^4*beta83 h*ver81 h 4/σ) N := by rw [mul_assoc,vr];exact obs.y4
  have hL₁ : Reduces O (τ^5*beta83 h*hor81 h 5/σ) L := by rw [mul_assoc,hr];exact obs.x5
  have hT₁ : Reduces O (τ^5*beta83 h*ver81 h 5/σ) T := by rw [mul_assoc,vr];exact obs.y5

  obtain ⟨pz,hz,gz⟩ := rows84 h r rows
  have bz := vanish81 h r rows
  have der (x : Term55) : read55 h r (.der x) = δ (read55 h r x) := rfl
  have low {n j : ℕ} {row face : Term55} (hj : j≤5)
      (h0 : read55 h r row = 0) (test : check86 n j (runCode (rem86 n row face)) = true) :=
    transfer86 h r co st vel ns (as_member obs.divisor) sm (as_member obs.edge) sl hj h0 test
  constructor
  · have val := low (row:=P81) (j:=2) (by decide) pz cert.P0
    rw [read86P0] at val
    exact (carry86P0 nb ns ha hx hd hc hf₁ he).unique val
  · have val := low (row:=P81.der) (j:=3) (by decide) (by simp only [der,pz,map_zero]) cert.P1
    rw [read86P1] at val
    exact (carry86P1 nb ns ha hx hd hp hf₁ hq₁ hz₁ he).unique val
  · have val := low (row:=P81.der.der) (j:=4) (by decide) (by simp only [der,pz,map_zero]) cert.P2
    rw [read86P2] at val
    exact (carry86P2 nb ns ha hx hd hp hf₁ hq₁ hz₁ hr₁ hM₁ he hσ).unique val
  · have val := low (row:=P81.der.der.der) (j:=5) (by decide) (by simp only [der,pz,map_zero]) cert.P3
    rw [read86P3] at val
    exact (carry86P3 nb ns ha hx hd hp hf₁ hq₁ hz₁ hr₁ hM₁ hN₁ hL₁ hσ).unique val
  · have val := low (row:=H81) (j:=3) (by decide) hz cert.H0
    rw [read86H0] at val
    exact (carry86H0 nb ns ha hx hd hp hf₁ hq₁ hr₁ he).unique val
  · have val := low (row:=H81.der) (j:=4) (by decide) (by simp only [der,hz,map_zero]) cert.H1
    rw [read86H1] at val
    exact (carry86H1 nb ns ha hx hd hp hz₁ hr₁ hN₁ he).unique val
  · have val := low (row:=H81.der.der) (j:=5) (by decide) (by simp only [der,hz,map_zero]) cert.H2
    rw [read86H2] at val
    exact (carry86H2 nb ns ha hx hd hp hf₁ hq₁ hz₁ hr₁ hM₁ hN₁ hT₁ hσ).unique val
  · have val := low (row:=G81) (j:=4) (by decide) gz cert.G0
    rw [read86G0] at val
    exact (carry86G0 nb ns ha hd hp hf₁ hq₁ hz₁ hr₁ he hσ).unique val
  · have val := low (row:=G81.der) (j:=5) (by decide) (by simp only [der,gz,map_zero]) cert.G1
    rw [read86G1] at val
    exact (carry86G1 nb ns ha hd hp hf₁ hq₁ hz₁ hr₁ hM₁ hN₁ hσ).unique val
  · have val := low (row:=syn81) (j:=4) (by decide) bz cert.B0
    rw [read86B0] at val
    exact (carry86B0 nb ns ha hb hw ht hx hy hd hp hc hf₁ hq₁ hz₁ hr₁ hM₁ he hβ hσ).unique val
  · have val := low (row:=syn81.der) (j:=5) (by decide) (by simp only [der,bz,map_zero]) cert.B1
    rw [read86B1] at val
    exact (carry86B1 nb ns ha hx hd hp hc hf₁ hq₁ hz₁ hr₁ hM₁ hN₁ hL₁ he hσ).unique val

end QSR.Integration.Ord.AxisField.Lower
