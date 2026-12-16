import Lift86
import Algebra86
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η τ σ : K} {n j : ℕ}

theorem no_infinity86 (rows : FieldRows h r) (cert : Tests86)
    (co : ConstantsIn O) {w v : ResidueField O}
    (st : Reduces O (k h)⁻¹ 0) (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (g : Tangent69 h O η) (nx : X h ≠ 0) (vel : Speed83 h O η τ) :
    ¬ Reduces O (τ/eps83 h) 0 := by
  intro sm
  letI : CharZero (ResidueField O) := co.characteristic
  let a := putConstant co (m.a:ℂ)
  have na : a ≠ 0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  obtain ⟨sy,whole⟩ := bounded84 h r rows co st nx g (as_member hw) (as_member hu) vel
  have red {x : K} (m0 : x ∈ O) : ∃ y, Reduces O x y := ⟨_,Reduces.self (⟨_,m0⟩ : O)⟩
  obtain ⟨d,hd⟩ := red vel.horizontal
  obtain ⟨p,hp⟩ := red vel.vertical
  obtain ⟨f,s0⟩ := red (whole 2 (by decide)).1
  obtain ⟨q,s1⟩ := red (whole 2 (by decide)).2
  obtain ⟨z,s2⟩ := red (whole 3 (by decide)).1
  obtain ⟨r₃,s3⟩ := red (whole 3 (by decide)).2
  obtain ⟨M,s4⟩ := red (whole 4 (by decide)).1
  obtain ⟨N,s5⟩ := red (whole 4 (by decide)).2
  obtain ⟨L,s6⟩ := red (whole 5 (by decide)).1
  obtain ⟨T,s7⟩ := red (whole 5 (by decide)).2
  have hz : Reduces O (τ^2*defect86 h) (d^2+p^2) := by
    have e := (hd.pow 2).add (hp.pow 2)
    rw [defect86,mul_add,← mul_pow,← mul_pow]
    exact e
  have head : Observation86 h O τ 1 d p (d^2+p^2) f q z r₃ M N L T 0 1 :=
    ⟨one_ne_zero,Reduces.one O,hd,hp,by rwa [div_one],by rwa [div_one],
      by simpa only [div_one] using s0,
      by simpa only [div_one] using s1,
      by simpa only [div_one] using s2,
      by simpa only [div_one] using s3,
      by simpa only [div_one] using s4,
      by simpa only [div_one] using s5,
      by simpa only [div_one] using s6,
      by simpa only [div_one] using s7⟩
  obtain ⟨null,h0,h1,h2,h3,h4,h5,h6,h7⟩ := leading86 na (equations86 h r rows cert co st hw hu g nx vel sy sm head)
  have np : p ≠ 0 := by
    intro zp
    have zd : d=0 := by rw [zp,zero_pow (by decide : 2 ≠ 0),add_zero] at null;exact pow_eq_zero null
    rcases vel.pivot with fl|fl|fl
    · rw [fl] at sm;exact zero_ne_one (sm.unique (Reduces.one O))
    · rw [fl,zd] at hd;exact zero_ne_one (hd.unique (Reduces.one O))
    · rw [fl,zp] at hp;exact zero_ne_one (hp.unique (Reduces.one O))
  let i := d/p
  have ii : i^2 = -1 := by
    unfold i
    rw [div_pow,div_eq_iff (pow_ne_zero 2 np)]
    linear_combination null
  have ip : i*p=d := div_mul_cancel₀ _ np
  rw [← ip] at hd
  rw [null] at hz
  rw [h0] at s0
  rw [h1] at s1
  rw [h2] at s2
  rw [h3] at s3
  rw [h4] at s4
  rw [h5] at s5
  rw [h6] at s6
  rw [h7] at s7
  let vec : Fin 10 → K := ![τ^2*defect86 h,τ^2*hz83 h 2,τ^2*vt83 h 2,τ^3*hz83 h 3,τ^3*vt83 h 3,τ^4*hz83 h 4,τ^4*vt83 h 4,τ^5*hz83 h 5,τ^5*vt83 h 5,τ/eps83 h]
  have all : ∀ j, Reduces O (vec j) 0 := by
    intro j
    fin_cases j
    · exact hz
    · exact s0
    · exact s1
    · exact s2
    · exact s3
    · exact s4
    · exact s5
    · exact s6
    · exact s7
    · exact sm
  have nv : vec 9 ≠ 0 := div_ne_zero vel.tn vel.en
  obtain ⟨σ,y,ns,ss,values,k0,uk⟩ := direction66 nv all
  let e := y 9 / a
  have ve : a*e = y 9 := mul_div_cancel₀ _ na
  have obs : Observation86 h O τ σ (i*p) p (y 0) (y 1) (y 2) (y 3) (y 4)
      (y 5) (y 6) (y 7) (y 8) (a*e) 0 :=
    ⟨ns,ss,hd,hp,values 0,by rw [ve];exact values 9,
     values 1,values 2,values 3,values 4,values 5,values 6,values 7,values 8⟩
  obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,te⟩ := slope86 na ii np
    (equations86 h r rows cert co st hw hu g nx vel sy sm obs)
  have vanish : y k0=0 := by
    fin_cases k0
    · exact t0
    · exact t1
    · exact t2
    · exact t3
    · exact t4
    · exact t5
    · exact t6
    · exact t7
    · exact t8
    · change y 9 = 0
      rw [← ve,te,mul_zero]
  exact zero_ne_one (vanish.symm.trans uk)

end QSR.Integration.Ord.AxisField.Lower
