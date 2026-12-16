import Core0an
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Finite0ao
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 50000000
set_option maxRecDepth 90000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {κ f y π : ResidueField O}

variable {α β γ N η θ : ℝ}
variable {z v : K}

theorem real0 (r : ℝ) : δ (realInclusion r)=0 := Derivation.map_algebraMap δ (r:ℂ)

theorem real_mem (co : ConstantsIn O) (r : ℝ) : realInclusion r∈O := co (r:ℂ)

theorem constant_zero (co : ConstantsIn O) (r : ℝ) (q : Reduces O (realInclusion r) 0) :
    r=0 :=
  Complex.ofReal_eq_zero.mp ((map_eq_zero (putConstant co)).mp ((co.specialize (r:ℂ)).unique q))

theorem num (co : ConstantsIn O) (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : K)∈O := by
  simpa only [map_natCast] using co (n:ℂ)

theorem NZ (h : Ready u m) : U₀ h ≠ 0 := pow_ne_zero 2 (inc_ne (curvature_nonzero h))

theorem tiny (co : ConstantsIn O) (a : ℝ) (i : Reduces O z 0) :
    Reduces O (realInclusion a*z) 0 := by
  simpa only [mul_zero] using (co.specialize (a:ℂ)).mul i

theorem rev (i : Reduces O z 0) (j : v∈O) :
    Reduces O (v*z) 0 := by rw [mul_comm];exact smulW1f i j

theorem kill (i : ¬Reduces O v 0) (h : Reduces O (v*z) 0) :
    Reduces O z 0 := by
  have n : v≠0 := by intro q;rw [q] at i;exact i (Reduces.zero O)
  have iv : v⁻¹∈O := by by_contra b;exact i ((small_iff n).mpr b)
  have w := rev h iv
  rwa [inv_mul_cancel_left₀ n] at w

theorem no_c (co : ConstantsIn O) (h : Ready u m) : ¬Reduces O (q68 h) 0 := by
  intro i
  have z := constant_zero co (m.a*m.b) (by rw [map_mul];exact i)
  exact m.laws.elliptic.ne' z

theorem regular_shift (_co : ConstantsIn O) (h : Ready u m) (k0 : Reduces O (k h) 0) :
    Reduces O (U₀ h) 0 := by simpa only [zero_pow (by norm_num : 2≠0)] using k0.pow 2

structure Balance (h : Ready u m) (O : ValuationSubring K)
    (z : K) (r α N η : ℝ) : Prop where
  co : ConstantsIn O
  y : mass h∈O
  ny : ¬ Reduces O (mass h) 0
  su : Reduces O (U₀ h) 0
  dx : Reduces O (X h-W h) 0
  pn : P h=realInclusion r + z
  dz : δ z=X h*z
  sz : Reduces O z 0
  nz : z≠0
  na : α≠0
  sq : z^2=realInclusion α*U₀ h
  dy : δ (mass h)=realInclusion r + realInclusion η*z-2*realInclusion N*q68 h*U₀ h

theorem centered (co : ConstantsIn O) (mk : k h∈O) (mp : P h∈O)
    (df : δ (U₀ h)∈O) (out : δ (P h)∉O)
    (sk : Reduces O (k h) 0) (dx : Reduces O (X h-W h) 0)
    (dg : Reduces O (δ (mass h)-P h) 0) (ny : ¬Reduces O (mass h) 0)
    (pd : P h^2-realInclusion α*U₀ h-realInclusion β*P h=realInclusion γ)
    (dy : δ (mass h) = -2*realInclusion N*q68 h*U₀ h+realInclusion η*P h+realInclusion θ)
    (na : α≠0) :
    Balance h O (P h-realInclusion (β/2)) (β/2) α N η := by
  let z := P h-realInclusion (β/2)
  let r := β/2
  have su := regular_shift co h sk
  have pd' : z^2-realInclusion α*U₀ h=realInclusion (γ + r^2) := by
    unfold z r
    rw [map_add,map_pow,map_div₀,map_ofNat]
    linear_combination pd
  have dz : δ z=δ (P h) := by rw [show z=P h-realInclusion r from rfl,map_sub,real0,sub_zero]
  have rate : 2*z*δ z=realInclusion α*δ (U₀ h) := by
    have t := congrArg (fun w => δ w) pd'
    dsimp only at t
    rw [sq,map_sub,Derivation.leibniz,Derivation.leibniz δ (realInclusion α),real0,real0] at t
    simp only [smul_eq_mul] at t
    linear_combination t
  have nz : z≠0 := by
    intro k0;rw [k0,map_zero] at dz
    exact out (dz ▸ O.zero_mem)
  have sz : Reduces O z 0 := by
    apply (small_iff nz).mpr
    intro i
    have w := O.toSubring.mul_mem i (O.toSubring.mul_mem (real_mem co (α/2)) df)
    apply out
    convert w using 1
    rw [←dz,map_div₀,map_ofNat]
    field_simp
    linear_combination rate
  have sum : γ+r^2=0 := by
    apply constant_zero co
    rw [←pd']
    simpa only [zero_pow (by decide : 2≠0),sub_zero] using (sz.pow 2).sub (tiny co α su)
  rw [sum,map_zero,sub_eq_zero] at pd'
  have tag : η*r+θ-r=0 := by
    apply constant_zero co
    have a := rev su (O.toSubring.mul_mem
      (O.toSubring.mul_mem (num co 2) (real_mem co N)) (c_mem h co))
    convert (dg.add a).sub (tiny co (η-1) sz) using 1
    · unfold z r
      rw [dy,map_sub,map_add,map_mul,map_sub,map_one]
      ring
    · ring
  refine ⟨co,mass_mem_of_regular co mk mp,ny,su,dx,?_,?_,sz,nz,na,pd',?_⟩
  · ring
  · change δ z=X h*z
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero nz)
    rw [rate,du]
    linear_combination -(2*X h)*pd'
  have t := congrArg (fun x => realInclusion x) tag
  dsimp only at t
  rw [map_sub,map_add,map_mul,map_zero] at t
  change δ (mass h)=realInclusion r+realInclusion η*(P h-realInclusion r)-_
  rw [dy]
  linear_combination t

end QSR.Integration.Ord.AxisField.Lower.Finite0ao
