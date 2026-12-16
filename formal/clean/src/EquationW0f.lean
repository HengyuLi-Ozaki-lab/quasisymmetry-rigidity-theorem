import IndicialW0f
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 65000000
set_option maxRecDepth 36000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K}

theorem limit0f {w u v z s C κ c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : K}
    {S T C0 C3 C5 C8 : ResidueField O}
    (co : ConstantsIn O) (rs : Reduces O s S) (rk : Reduces O κ T)
    (rx : Reduces O (u/w) S) (ry : Reduces O (v/w^2) (-S))
    (rz : Reduces O (z/w^3) (2*S))
    (rt : Reduces O w⁻¹ 0) (mc : C ∈ O)
    (rc0 : Reduces O c0 C0)
    (mc1 : c1 ∈ O)
    (mc2 : c2 ∈ O)
    (rc3 : Reduces O c3 C3)
    (mc4 : c4 ∈ O)
    (rc5 : Reduces O c5 C5)
    (mc6 : c6 ∈ O)
    (mc7 : c7 ∈ O)
    (rc8 : Reduces O c8 C8)
    (mc9 : c9 ∈ O) :
    let t := w⁻¹
    let x := u/w
    let y := v/w^2
    let r := z/w^3
    let q := C*t-2*x
    let A := κ*(-x-s+5*y+2*r)
    let B := κ*(5*s+2*(y-s))
    let D := κ*(2*s)
    let e := B*s*q+D*s*(-2*q-2*y)+(c0*x+c1*t+c2*x*t+c3*y+c4*t^2+c5*x^3+c6*x^2*t+c7*x*t^2+c8*r+c9*t^3)
    Reduces O A (-3*T*S) ∧ Reduces O B (T*S) ∧ Reduces O D (2*T*S) ∧
    Reduces O e (10*T*S^3+C0*S-C3*S+C5*S^3+2*C8*S) := by
  intro t x y r q A B D e
  letI : CharZero (ResidueField O) := co.characteristic
  have two : Reduces O (2:K) 2 := by simpa only [map_ofNat] using co.specialize 2
  have five : Reduces O (5:K) 5 := by simpa only [map_ofNat] using co.specialize 5
  have i {l : K} (m : l ∈ O) := Reduces.self (⟨l,m⟩ : O)
  have rq : Reduces O q (-2*S) := by
    convert ((i mc).mul rt).sub (two.mul rx) using 1
    ring
  have ra : Reduces O A (-3*T*S) := by
    convert rk.mul (((rx.neg.sub rs).add (five.mul ry)).add (two.mul rz)) using 1
    ring
  have rb : Reduces O B (T*S) := by
    convert rk.mul ((five.mul rs).add (two.mul (ry.sub rs))) using 1
    ring
  have rd : Reduces O D (2*T*S) := by
    convert rk.mul (two.mul rs) using 1
    ring
  refine ⟨ra,rb,rd,?_⟩
  have rr := ((rb.mul rs).mul rq).add ((rd.mul rs).mul ((two.neg.mul rq).sub (two.mul ry)))
  have tail := ((((((((((rc0.mul rx).add ((i mc1).mul rt)).add (((i mc2).mul rx).mul rt)).add (rc3.mul ry)).add ((i mc4).mul (rt.pow 2))).add (rc5.mul (rx.pow 3))).add (((i mc6).mul (rx.pow 2)).mul rt)).add (((i mc7).mul rx).mul (rt.pow 2))).add (rc8.mul rz)).add ((i mc9).mul (rt.pow 3)))
  convert rr.add tail using 1
  ring

theorem rate0f {F : Type} [Field F] [CharZero F] (T s : F) (nt : T ≠ 0) (ns : s ≠ 0)
    (l : F) (lo : Positive0c l) (hi : Positive0c (1-l)) :
    -3*T*s + T*s*(-l) + 2*T*s*(l*(l+1)) ≠ 0 := by
  intro eq
  have p : T*s*((l-1)*(2*l+3)) = 0 := by linear_combination eq
  rcases mul_eq_zero.mp ((mul_eq_zero.mp p).resolve_left (mul_ne_zero nt ns)) with e|e
  · obtain ⟨n,m,_,nm,h⟩ := hi
    rw [sub_eq_zero.mp e,sub_self,mul_zero] at h
    exact Nat.cast_ne_zero.mpr nm h.symm
  obtain ⟨n,m,nn,_,h⟩ := lo
  apply (show ((3*n+2*m:ℕ):F) ≠ 0 from Nat.cast_ne_zero.mpr (by omega))
  push_cast
  linear_combination (n:F)*e - 2*h

theorem choose0f {a k : ℂ} {S : ResidueField O} (co : ConstantsIn O)
    (nk : k ≠ 0) (eq : (putConstant co a)^2 + (putConstant co k)^4*S^2=0) :
    ∃ σ : ℂ, putConstant co σ = S ∧ a^2+k^4*σ^2=0 := by
  let σ := Complex.I*a/k^2
  have rel : a^2+k^4*σ^2=0 := by
    dsimp only [σ]
    rw [div_pow,mul_pow,Complex.I_sq]
    field_simp
    ring
  have rel' := congrArg (putConstant co) rel
  simp only [map_add,map_mul,map_zero,map_pow] at rel'
  have same : (putConstant co σ-S)*(putConstant co σ+S) = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 4 ((map_ne_zero (putConstant co)).mpr nk))
    rw [mul_zero]
    linear_combination rel'-eq
  rcases mul_eq_zero.mp same with e|e
  · exact ⟨σ,sub_eq_zero.mp e,rel⟩
  · exact ⟨-σ,by rw [map_neg];linear_combination -e,by rwa [neg_sq]⟩

theorem first_solve0f {F : Type} [Field F] [CharZero F] {x k a l s : F}
    (nk : k ≠ 0) (ns : s ≠ 0)
    (sq : a^2+k^4*s^2=0)
    (eq : -3*(8*k^12)*s*x+
      (10*(8*k^12)*s^3+(16*a^2*k^8+8*a*l*k^10)*s-
      (16*a^2*k^8 + -20*a*l*k^10)*s + (-24*k^12)*s^3 +
      2*(16*a^2*k^8 + -8*a*l*k^10)*s)=0) :
    x=a*l/(2*k^2)-a^2/k^4 := by
  have step : 2*k^4*x=a*l*k^2-2*a^2 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (12:F)≠0)
      (pow_ne_zero 8 nk)) ns)
    linear_combination -eq + 56*k^8*s*sq
  field_simp
  linear_combination k^2*step

end QSR.Integration.Ord.AxisField.Lower

