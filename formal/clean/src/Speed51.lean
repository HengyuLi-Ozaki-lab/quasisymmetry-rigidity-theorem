import Velocity51
import Supply51

/-! Both physical pivots at an unrestricted speed pole. The two auxiliary
denominators are chosen before a reduction is made. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2400000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K}

theorem speed_rows (rows : FieldRows h r) {s : Fast.Scale O} {ξ : O}
    {C J R I A B' : ResidueField O} (z : VelocitySeed h s ξ C J R I A B') :
    let E := residue O s.e
    let W := residue O s.w
    let L := residue O ξ
    (5*E^2*W-7*E*R*W+I+R^2*W=0) ∧
    A-20*E^3*W*L+41*E^2*R*W*L-9*E*I*L-16*E*R^2*W*L+3*I*R*L=0 := by
  letI : CharZero (ResidueField O) := z.base.characteristic
  let a := Lead.par m r
  have ha : a.a ≠ 0 := m.a_ne
  have hn := (map_ne_zero (putConstant z.base)).mpr (Complex.ofReal_ne_zero.mpr ha)
  have p := speed_total z a ha
  have q := speed_remainder z a ha
  have eq := Double.derivative_zero rows p q
  obtain ⟨x,tx,_,dx,_⟩ := p
  obtain ⟨y,ty,yy,_,_⟩ := q
  have raw := physical_rate h r rows tx ty
  simp only [pow_one] at dx yy
  have pp := (((Reduces.self s.e).mul (Reduces.self s.w)).mul yy).add dx
  have red : Reduces O ((s.e:K)*(s.w:K)*(s.ε^4*(s.e:K)*y)+
      s.ε^(3+1)*(s.e:K)^(1+1)*(s.w:K)*δ x) 0 := by
    rw [show (s.e:K)*(s.w:K)*(s.ε^4*(s.e:K)*y)+
      s.ε^(3+1)*(s.e:K)^(1+1)*(s.w:K)*δ x =
      s.ε^4*(s.e:K)^2*(s.w:K)*(y+δ x) by ring,raw,mul_zero]
    exact Reduces.zero O
  have eq0 := pp.unique red
  field_simp [hn] at eq0 eq
  exact ⟨by linear_combination eq0/8,by linear_combination eq/8⟩

theorem velocity_pivots (rows : FieldRows h r) (branch : VelocityThree h)
    (base : ∀ z ∈ Coefficients h, z ∈ O) (out : X h ∉ O) (small : Reduces O (X h)⁻¹ 0)
    {e : O} {R : ResidueField O} (jet : CurvJet h e 2 R) :
    ∃ i p, CurvJet h e 3 i ∧ CurvJet h e 4 p ∧ RowP (residue O e) R i ∧
      RowDP (residue O e) R i p := by
  obtain ⟨t⟩ := jerk_chart O (normJet h e 3 (k h) / k h)
  obtain ⟨b⟩ := choose_fast_chart O ((t.w:K)*(normJet h e 4 (k h)/k h))
      ((t.w:K)*normJet h e 4 (j h))
  have i : Reduces O ((t.w:K)*(normJet h e 3 (k h)/k h)) (residue O t.T) :=
    ⟨t.T,t.scaled,rfl⟩
  have a : Reduces O ((b.e:K)*(t.w:K)*(normJet h e 4 (k h)/k h)) (residue O b.U) :=
    ⟨b.U,by rw [b.first,mul_assoc],rfl⟩
  have y : Reduces O ((b.e:K)*(t.w:K)*normJet h e 4 (j h)) (residue O b.V) :=
    ⟨b.V,by rw [b.second,mul_assoc],rfl⟩
  obtain ⟨C,J,seed⟩ := supply_speed h branch base out small jet i a y
  obtain ⟨p,q⟩ := speed_rows h r rows seed
  dsimp only at p q
  have tw : t.w = 1 := by
    rcases t.chart with one|⟨sm,top⟩
    · exact one
    · simp [sm,top] at p
  have wt : residue O t.w = 1 := by rw [tw,map_one]
  rw [wt] at p q
  have i3 : CurvJet h e 3 (residue O t.T) := by
    simpa [tw] using i
  have v4 : Reduces O (normJet h e 4 (j h)) 0 := by
    apply shear_zero h branch base small e 3
    intro n hi le
    interval_cases n
    · exact curv_one h base out e
    · exact curv_mem h base jet
    · exact curv_mem h base i3
  have bz := y.unique (((Reduces.self b.e).mul (Reduces.self t.w)).mul v4)
  have be : b.e = 1 := by
    rcases b.chart with one|⟨sm,top|top⟩
    · exact one
    · simp [sm,top] at q
    · simp [top] at bz
  rw [be,map_one] at q
  have i4 : CurvJet h e 4 (residue O b.U) := by
    simpa [tw,be] using a
  exact ⟨_,_,i3,i4,by simpa only [RowP,mul_one] using p,
    by unfold RowDP;linear_combination q⟩

end QSR.Integration.Ord.AxisField.Lower
