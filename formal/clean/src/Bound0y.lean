import Read0y
import Rate0y

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Bound0y
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 30000000
set_option maxRecDepth 90000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {co : ConstantsIn O}
variable {w x t : ResidueField O}
variable {r : Remaining}

variable {s v : ResidueField O}

def tail (m : Mark Ω B Ψ) (r : Remaining) (co : ConstantsIn O)
    (w x v : ResidueField O) : ResidueField O :=
  let i := putConstant co
  body (i (m.a:ℂ)) (i (m.b:ℂ)) (i (m.lam:ℂ)) (i (r.K₀:ℂ))
    (i (r.p₂ 0:ℂ)) (i (r.p₂ 1:ℂ)) (i (r.p₂ 2:ℂ)) w x 0 0 v 0 0

def force (m : Mark Ω B Ψ) (co : ConstantsIn O) (v s : ResidueField O) : ResidueField O :=
  putConstant co (m.a:ℂ)*(putConstant co (m.lam:ℂ)-2*v)-s

def source (m : Mark Ω B Ψ) (r : Remaining) (co : ConstantsIn O)
    (w x v s : ResidueField O) : ResidueField O :=
  let i := putConstant co;
  -tail m r co w x v/(2*i (m.a:ℂ))-i (diff m r:ℂ)*force m co v s-
    (6*i (diff m r:ℂ)-4-i (tag m r:ℂ))*s/2

theorem inputs (d : Time0u.Base h O co w)
    (rv : Reduces O (torque h) v) (rs : Reduces O (P h) s) :
    Reduces O (F h) (force m co v s) ∧ Reduces O (G h) s := by
  have ra := co.specialize (m.a:ℂ)
  have rl := co.specialize (m.lam:ℂ)
  have rf := (ra.mul (rl.sub ((num O 2).mul rv))).sub rs
  simp only [Nat.cast_ofNat] at rf
  obtain ⟨k0,u,_,sy⟩ := pole_inverse d.out
  have sk : Reduces O (k h)⁻¹ 0 := ⟨k0,eq_inv_of_mul_eq_one_left u,sy⟩
  have rg := rs.sub ((ra.pow 2).mul (sk.pow 2))
  rw [zero_pow (by decide : 2≠0),mul_zero,sub_zero] at rg
  rw [F_value,G_value]
  exact ⟨rf,rg⟩

theorem layer (rows : FieldRows h r) (d : Time0u.Base h O co w)
    (rx : Reduces O (X h) x) (rv : Reduces O (torque h) v) :
    Reduces O (U₀ h * label h r) (-tail m r co w x v) := by
  have rx1 := d.still _ (x_mem h) (as_member rx)
  have rx2 := d.still _ (intrinsic_stable h _ (x_mem h)) (as_member rx1)
  have rt1 := d.still _ (torsion_mem h) (as_member rv)
  have rt2 := d.still _ (intrinsic_stable h _ (torsion_mem h)) (as_member rt1)
  have a := body_reduce r co d.shear rx rx1 rx2 rv rt1 rt2
  have z := (readTail r rows d (as_member rv)).sub a
  rw [add_sub_cancel_right,zero_sub] at z
  exact z

theorem noRate {E : Type} [Field E] [CharZero E] {x w : E} (nw : w≠0)
    (q : x=w ∨ 2*x=w) (i : ℚ) (hi : 0 < i) :
    2*x-3*w ≠ (i:E)*x := by
  intro eq
  rcases q with j|j
  · have nn : (i:E)+1≠0 := by exact_mod_cast (show i+1≠0 by linarith)
    apply mul_ne_zero nn nw
    linear_combination -eq+(2-(i:E))*j
  · have nn : (i:E)+4≠0 := by exact_mod_cast (show i+4≠0 by linarith)
    apply mul_ne_zero nn nw
    linear_combination -2*eq+(2-(i:E))*j

theorem bound (rows : FieldRows h r) (d : Time0u.Base h O co w)
    (rx : Reduces O (X h) x) (rv : Reduces O (torque h) v) (rs : Reduces O (P h) s)
    (q : x=w ∨ 2*x=w) (z : r.p₂ 1=0) :
    ∃ j, Reduces O (A h r) j ∧ (2*x-3*w)*j+source m r co w x v s=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have na : putConstant co (m.a:ℂ)≠0 :=
    (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have n2 : (2:ResidueField O)≠0 := by norm_num
  have l := layer rows d rx rv
  obtain ⟨rf,rg⟩ := inputs d rv rs
  have t2 : Reduces O 2 2 := by simpa only [Nat.cast_ofNat] using num O 2
  have r1 := ((t2.mul rx).sub ((num O 3).mul d.shear))
  have ru := co.specialize (diff m r:ℂ)
  have term := (((num O 6).mul ru).sub (num O 4)).sub (co.specialize (tag m r:ℂ))
  have r2 := ((l.div (t2.mul (co.specialize (m.a:ℂ))) (mul_ne_zero n2 na)).sub
    (ru.mul rf)).sub ((term.mul rg).div t2 n2)
  simp only [Nat.cast_ofNat] at r1 r2
  exact linear d rx (a_mem h r) (rate h r z) r1 r2 (noRate d.nw q)

end QSR.Integration.Ord.AxisField.Lower.Bound0y
