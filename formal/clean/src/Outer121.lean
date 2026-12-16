import Quad121
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16600000
set_option maxRecDepth 16000

private theorem cubicFormula121 {B V T G E ρ U C : K} (hb : B=V+T+G) (ne : E ≠ 0)
    (de : ρ*δ E=(1-(V-1))*E) (dt : ρ*δ T=U-T^2-(V-1)*T)
    (dg : ρ*δ G=(-(V-1+T)+E*C)*G) :
    let m := (2*B+G*T+2*T*(T+1))/E
    let p := (V+2*T+U+G)/E
    let y := (ρ*δ B+(1+T+2*(V-1))*B)/E
    G*T*(G+2*T)/E =
      G*m-2*(2*y+C*G*T+(G+4*T+2)*p-ρ*δ m-(2-V+2*B-2*G)*m) := by
  intro m p y
  have d2 : δ 2 = 0 := derivative_numeral δ 2
  have d1 : δ 1 = 0 := by simpa only [Nat.cast_one] using δ.map_natCast 1
  have h : ρ*δ m = (2*(ρ*δ B)+ρ*δ G*T+(G+4*T+2)*(ρ*δ T))/E-(2-V)*m := by
    unfold m
    rw [deriv_div δ _ _ ne]
    simp only [map_add,Derivation.leibniz,smul_eq_mul,d1,d2]
    field_simp [ne]
    linear_combination -(2*B+G*T+2*T*(T+1))*E*de
  rw [h,dt,dg]
  unfold m p y
  rw [hb]
  field_simp [ne]
  ring


variable {Ω : Set V} {B₀ u : Target.Field} {Ψ : Scalar} {m : Mark Ω B₀ Ψ}
variable (h : Ready u m) {O : ValuationSubring K} {η : K}
variable {ρ E T V G N C p₀ p₁ h₀ m' : K} {d t μ : ResidueField O}

private theorem rateM121 (co : ConstantsIn O) (ng : G ≠ 0) (tiny : Reduces O (G^2/E) μ)
    (st : Reduces O (T/G) t) (sg : Reduces O (G/G) 1) (tan : Tangent69 h O η)
    (nd : d ≠ 0) (scale : Reduces O (η/ρ) d)
    (ne : E ≠ 0) (rate : ρ*δ E=(1-(V-1))*E)
    (me : E ∈ intrinsic h) (mt : T ∈ intrinsic h) (mg : G ∈ intrinsic h)
    (mn : N ∈ intrinsic h) (mc : C ∈ intrinsic h)
    (mp₀ : p₀ ∈ intrinsic h) (mp₁ : p₁ ∈ intrinsic h) (mh₀ : h₀ ∈ intrinsic h) (mm : m' ∈ intrinsic h)
    (rn : Reduces O N 1) (rc : Reduces O C 1)
    (rt : Reduces O T 0) (rg : Reduces O G 0) (rv : Reduces O V 0)
    (dn : Reduces O ((ρ*δ N+N-1)/E) 0) (dc : Reduces O ((ρ*δ C+C-1)/E) 0)
    (dp₀ : Reduces O (ρ*δ p₀/E) 0) (dp₁ : Reduces O ((ρ*δ p₁+p₁)/E) 0)
    (dh₀ : Reduces O (ρ*δ h₀/E) 0)
    (dT : Reduces O ((ρ*δ T-T)/E) ((1+μ*t*(3+4*t))/2)) (dG : Reduces O ((ρ*δ G-G)/E) ((1+t)*μ))
    (em : Reduces O ((2*m'-(4*E+G*C+G*N-2*G+3*T*N-7*T+4*N-2+h₀+3*p₀+4*p₁))/E) (-(2*μ*t*(1+t)))) :
    Reduces O ((2*(ρ*δ m')-(6*E-4*T+4-4*N-4*p₁))/E) (-10*μ*t-12*μ*t^2) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have m2 : (2:K) ∈ intrinsic h := natCast_mem _ 2
  have m3 : (3:K) ∈ intrinsic h := natCast_mem _ 3
  have m4 : (4:K) ∈ intrinsic h := natCast_mem _ 4
  have m7 : (7:K) ∈ intrinsic h := natCast_mem _ 7
  have left := add_mem (add_mem (mul_mem m4 me) (mul_mem mg mc)) (mul_mem mg mn)
  have mid := sub_mem (add_mem (sub_mem left (mul_mem m2 mg)) (mul_mem (mul_mem m3 mt) mn)) (mul_mem m7 mt)
  have main := add_mem (sub_mem (add_mem mid (mul_mem m4 mn)) m2) mh₀
  have mw := sub_mem (mul_mem m2 mm) (add_mem (add_mem main (mul_mem m3 mp₀)) (mul_mem m4 mp₁))
  have der := quad121 h co tan nd scale ng tiny mt mg rt rg dT dG st sg mw em 2 2 (by push_cast <;> ring)
  have d2 : δ (2:K) = 0 := derivative_numeral δ 2
  have d3 : δ (3:K) = 0 := derivative_numeral δ 3
  have d4 : δ (4:K) = 0 := derivative_numeral δ 4
  have d7 : δ (7:K) = 0 := derivative_numeral δ 7
  simp only [map_add,map_sub,Derivation.leibniz,smul_eq_mul,d2,d3,d4,d7,mul_zero,add_zero] at der
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have three : Reduces O 3 3 := by simpa only [map_ofNat] using co.specialize (3:ℂ)
  have four : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  have six : Reduces O 6 6 := by simpa only [map_ofNat] using co.specialize (6:ℂ)
  have seven : Reduces O 7 7 := by simpa only [map_ofNat] using co.specialize (7:ℂ)
  have unit : Reduces O (E/E) 1 := by rw [div_self ne];exact Reduces.one O
  have de : Reduces O (ρ*δ E/E) 2 := by
    rw [rate,mul_div_cancel_right₀ _ ne]
    convert (Reduces.one O).sub (rv.sub (Reduces.one O)) using 1
    ring
  have gpart := (((rc.add rn).sub two).mul dG).add (rg.mul (dc.add dn))
  have tpart := (((three.mul rn).sub seven).mul dT).add ((three.mul rt).mul dn)
  have rest := (((four.mul dn).add dh₀).add (three.mul dp₀)).add (four.mul dp₁)
  convert ((((der.add (four.mul de)).add gpart).add tpart).add rest).sub
    (six.mul unit) using 1 <;> ring

/-- Final cancellation uses the derivative of the model for 2m, including
the two independent corrections in p and the constant part of w. -/
theorem outer121 {U y p : K}
    (co : ConstantsIn O) (tan : Tangent69 h O η) (nd : d ≠ 0) (scale : Reduces O (η/ρ) d)
    (ne : E ≠ 0) (ng : G ≠ 0) (tiny : Reduces O (G^2/E) μ)
    (rate : ρ*δ E=(1-(V-1))*E)
    (dt : ρ*δ T=U-T^2-(V-1)*T) (dg : ρ*δ G=(-(V-1+T)+E*C)*G)
    (me : E ∈ intrinsic h) (mt : T ∈ intrinsic h) (mg : G ∈ intrinsic h)
    (mn : N ∈ intrinsic h) (mc : C ∈ intrinsic h)
    (mp₀ : p₀ ∈ intrinsic h) (mp₁ : p₁ ∈ intrinsic h) (mh₀ : h₀ ∈ intrinsic h) (mm : m' ∈ intrinsic h)
    (rn : Reduces O N 1) (rc : Reduces O C 1)
    (rt : Reduces O T 0) (rg : Reduces O G 0) (rv : Reduces O V 0)
    (dn : Reduces O ((ρ*δ N+N-1)/E) 0) (dc : Reduces O ((ρ*δ C+C-1)/E) 0)
    (dp₀ : Reduces O (ρ*δ p₀/E) 0) (dp₁ : Reduces O ((ρ*δ p₁+p₁)/E) 0)
    (dh₀ : Reduces O (ρ*δ h₀/E) 0)
    (dT : Reduces O ((ρ*δ T-T)/E) ((1+μ*t*(3+4*t))/2)) (dG : Reduces O ((ρ*δ G-G)/E) ((1+t)*μ))
    (st : Reduces O (T/G) t) (sg : Reduces O (G/G) 1)
    (sv : Reduces O ((V+2*T+G)/E) ((1-μ*t*(1+2*t))/2))
    (ep : Reduces O ((p-(N+T+p₀+p₁))/E) 0)
    (vg : Reduces O (V/G) (-2*t-1)) (pg : Reduces O ((p-N)/G) t)
    (ey : Reduces O ((2*y-(E+G*C-G*N+4*G-T*N+5*T+h₀+p₀))/E) (μ*t*(1+2*t)))
    (em : Reduces O ((2*m'-(4*E+G*C+G*N-2*G+3*T*N-7*T+4*N-2+h₀+3*p₀+4*p₁))/E) (-(2*μ*t*(1+t))))
    (mg' : Reduces O ((2*m'-(4*N-2))/G) (-4*t))
    (mp : p=(V+2*T+U+G)/E)
    (mx : m'=(2*(V+T+G)+G*T+2*T*(T+1))/E)
    (my : y=(ρ*δ (V+T+G)+(1+T+2*(V-1))*(V+T+G))/E) :
    Reduces O ((G*T*(G+2*T)/E+11*G+32*T-13*E)/E) (-19*μ*t-30*μ*t^2) := by
  letI : CharZero (ResidueField O) := co.characteristic
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have dm := rateM121 h co ng tiny st sg tan nd scale ne rate me mt mg mn mc mp₀ mp₁ mh₀ mm
    rn rc rt rg rv dn dc dp₀ dp₁ dh₀ dT dG em
  have cub : G*T*(G+2*T)/E = G*m'-2*(2*y+C*G*T+(G+4*T+2)*p-
      ρ*δ m'-(2-V+2*(V+T+G)-2*G)*m') := by
    rw [mx,mp,my]
    exact cubicFormula121 rfl ne rate dt dg
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have four : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  have eight : Reduces O 8 8 := by simpa only [map_ofNat] using co.specialize (8:ℂ)
  have unit : Reduces O (E/E) 1 := by rw [div_self ne];exact Reduces.one O
  have gt := prod119 ng tiny sg st
  have gp := prod119 ng tiny sg pg
  have tp := prod119 ng tiny st pg
  have gm := prod119 ng tiny sg mg'
  have vm := prod119 ng tiny vg mg'
  have tm := prod119 ng tiny st mg'
  have xy := (((ey.add (rc.mul gt)).add gp).add (four.mul tp)).add (two.mul ep)
  have low := (((eight.mul rn).sub four).mul sv).sub (two.mul unit)
  have all := (((((gm.sub (four.mul xy)).add (two.mul dm)).add (four.mul em)).add
      (two.mul (vm.add (two.mul tm)))).add low)
  have pair : Reduces O (2*((G*T*(G+2*T)/E+11*G+32*T-13*E)/E)) (2*(-19*μ*t-30*μ*t^2)) := by
    rw [cub]
    convert all using 1 <;> ring
  have q := pair.div two two_ne_zero
  rwa [mul_div_cancel_left₀ _ two_ne_zero,mul_div_cancel_left₀ _ two_ne_zero] at q

end QSR.Integration.Ord.AxisField.Lower


