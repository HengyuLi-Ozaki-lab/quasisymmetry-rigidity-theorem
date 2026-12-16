import FinalTc
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 100000000
set_option maxRecDepth 85000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
namespace SmallAB
variable {s t : K} {σ : ℕ → K} {q : ℕ}

theorem Box.mono2 (g : Box O s t q σ) (n a b : ℕ) (c : ℤ)
    (u : under q a b n=true) : s⁻¹*(s^a*t^b*((c:K)*PackT.value σ n))∈O := by
  unfold under at u
  simp only [decide_eq_true_eq] at u
  obtain ⟨sm,lb⟩ := u
  have v := O.toSubring.mul_mem (intCast_mem O.toSubring c) (g.mono n)
  have f := O.toSubring.mul_mem (O.pow_mem (as_member g.sm) (a-(count q n 62+1))) (O.pow_mem g.tm (b-count 1 n 62))
  have sn := left_ne_zero_of_mul (left_ne_zero_of_mul g.nz)
  convert O.toSubring.mul_mem f v using 1
  apply mul_left_cancel₀ sn
  rw [mul_inv_cancel_left₀ sn]
  calc
    _ = (s^(a-(count q n 62+1))*s^(count q n 62+1))*(t^(b-count 1 n 62)*t^count 1 n 62)*
          ((c:K)*PackT.value σ n) := by rw [←pow_add,←pow_add,Nat.sub_add_cancel sm,Nat.sub_add_cancel lb]
    _ = _ := by ring

theorem Box.raw2 (g : Box O s t q σ) (a b : ℕ) (p : Raw)
    (u : allSmall q a b p=true) : s⁻¹*(s^a*t^b*p.meaning σ)∈O := by
  induction p with
  | nil =>
    change s⁻¹*(_*(0:K))∈O
    rw [mul_zero,mul_zero]
    exact O.zero_mem
  | node n c p ih =>
    change (under q a b n && allSmall q a b p) = true at u
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp u
    rw [Raw.mn,mul_add,mul_add]
    exact O.toSubring.add_mem (g.mono2 n a b c l) (ih r)

theorem Box.transfer2 (g : Box O s t q σ) {p : PackT.Data} {a b : ℕ} {v : K}
    (val : PackT.Correct σ v p) (u : test q a b p = true) : s⁻¹*(s^a*t^b*v)∈O := by
  obtain ⟨ok,all⟩ := Bool.and_eq_true_iff.mp u
  obtain ⟨ns,_,eq⟩ := val ok
  have sn : (p.s:K)≠0 := Nat.cast_ne_zero.mpr ns
  have inv : (p.s:K)⁻¹∈O := by simpa only [map_inv₀,map_natCast] using g.co ((p.s:ℂ)⁻¹)
  have f := g.raw2 (a+p.d) (b+p.d) p.p all
  rw [eq] at f
  have z := O.toSubring.mul_mem f (O.toSubring.mul_mem (O.pow_mem g.unit p.d) inv)
  convert z using 1
  rw [pow_add,pow_add,inv_pow,←mul_inv_rev]
  apply (eq_mul_inv_iff_mul_eq₀ (mul_ne_zero sn (pow_ne_zero _ g.nz))).mpr
  rw [mul_pow,mul_pow]
  ring
end SmallAB
namespace FastGe
variable {co : ConstantsIn O} {w : ResidueField O}
theorem square_reading (r : Remaining) (g : Time0u.Base h O co w)
    (mt : torque h/k h ∈ O) (row : Expr68) (d : ℕ) {v : PackT.Data}
    (val : Correct (symbolW0q h r) 0 v) (ok : trial row d v=true) :
    k h^2*source h r row∈O := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have sk : Reduces O (k h)⁻¹ 0 :=
    (small_iff (inv_ne_zero nk)).mpr (by rw [inv_inv];exact g.out)
  have z : (k h)⁻¹*1*k h=1 := by rw [mul_one,inv_mul_cancel₀ nk]
  have b := SmallAB.physical r g.tng co (as_member g.shear) sk O.one_mem z (q:=1)
    (by rw [pow_one,mul_one,←div_eq_inv_mul];exact mt)
  have p := (runCode_spec h r (rawForm row d)).plus val.neg
  rw [neg_zero,add_zero] at p
  have h0 := b.transfer2 p ok
  rw [one_pow,mul_one,inv_inv] at h0
  change k h*((k h)⁻¹^d*(k h^(d+1)*source h r row))∈O at h0
  rw [pow_succ,mul_assoc (k h^d),inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ nk)] at h0
  rw [sq,mul_assoc]; exact h0
theorem rowR_square (r : Remaining) (rows : FieldRows h r) (g : Time0u.Base h O co w)
    (mt : torque h/k h ∈ O) : k h^2*source h r rowR∈O :=
  square_reading r g mt rowR 1 (correctLower r rows) rowR_test
theorem rowH_square (r : Remaining) (rows : FieldRows h r) (g : Time0u.Base h O co w)
    (mt : torque h/k h ∈ O) : k h^2*source h r rowH∈O :=
  square_reading r g mt rowH 2 (h_ok r rows) rowH_test
theorem rowJ_square (r : Remaining) (rows : FieldRows h r) (g : Time0u.Base h O co w)
    (mt : torque h/k h ∈ O) : k h^2*source h r rowJ∈O :=
  square_reading r g mt rowJ 1 (SmallAB.sweep_correct r rows) rowJ_test
end FastGe
end QSR.Integration.Ord.AxisField.Lower
