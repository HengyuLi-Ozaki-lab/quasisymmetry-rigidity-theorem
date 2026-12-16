import DefsAP
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.RawAP
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 700000000
set_option maxRecDepth 172000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

open CubicI ShiftedAH MixedAK
theorem chart {x y z r : K} {X Y Q M U ξ : ResidueField O} {Z Z' : K} {Z₀ : ResidueField O}
    (hz : Reduces O z n)
    (hx : Wave O r x (-2) (-2) X)
    (hy : Wave O r y 0 0 Y)
    (dy : Wave O r (η*δ y) 0 0 Q)
    (sz : Wave O r (η*δ z) (z*(2-z)) (n*(2-n)) M)
    (ddz : Wave O r (η*δ (η*δ z)) ((2-2*z)*(z*(2-z))) ((2-2*n)*(n*(2-n))) U)
    (rz : Wave O r Z Z' Z₀ (-n*ξ*Z₀)) :
    Wave O r (y+2*x^2) 8 8 (Y-8*X) ∧
    Wave O r (η*δ y+7*x*y+6*x^3) (-48) (-48) (Q-14*Y+72*X) ∧
    Wave O r (Z*(z-x)) (Z'*(z+2)) (Z₀*(n+2)) ((-n*ξ*Z₀)*(n+2)-Z₀*X) ∧
    Wave O r (Z*(η*δ z-y+z*(z-x))) (4*z*Z') (4*n*Z₀) ((-n*ξ*Z₀)*(4*n)+Z₀*(M-Y-n*X)) ∧
    Wave O r (Z*(η*δ (η*δ z)-η*δ y+η*δ z*(z-x)+z*(η*δ z-y)+(x+z)*(η*δ z-y+z*(z-x))))
      0 0 (Z₀*(U-Q+M*(n+2)-n*(2-n)*X+n*(M-Y)+X*4*n+(n-2)*(M-Y-n*X))) := by
  have c := Wave.nat O r
  have u := Wave.zero r hz
  have m := u.sub hx
  have l := (sz.sub hy).add (u.mul m)
  refine ⟨?_,?_,?_,?_,?_⟩
  · convert hy.add ((c 2).mul (hx.pow 2)) using 1 <;> norm_num <;> ring
  · convert (dy.add (((c 7).mul hx).mul hy)).add ((c 6).mul (hx.pow 3)) using 1 <;> norm_num <;> ring
  · convert rz.mul m using 1 <;> ring
  · convert rz.mul l using 1 <;> ring
  · convert rz.mul ((((ddz.sub dy).add (sz.mul m)).add (u.mul (sz.sub hy))).add ((hx.add u).mul l))
      using 1 <;> ring

theorem remove {k z z₀ a m f d : K} {u v m₀ m₁ f₀ d₀ ξ : ResidueField O}
    (co : ConstantsIn O) (ne : η≠0)
    (hk : Reduces O k u) (hz : Wave O η z z₀ v (-n*ξ*v))
    (hm : Reduces O m m₀) (nu : u≠0) (nv : v≠0)
    (st : Tiny134 O (η^2) (2*(k*z*a+η*f)+η^2*d))
    (hf : Reduces O ((f- -(k*z₀*m))/η) f₀)
    (hd : Reduces O d d₀)
    (eq : 2*f₀+d₀= -2*u*v*(m₁-n*ξ*m₀)) :
    Reduces O ((a/η-m)/η) m₁ := by
  letI : CharZero (ResidueField O) := co.characteristic
  have two : Reduces O 2 2 := by simpa using num O 2
  have nt : (2 : ResidueField O)≠0 := by norm_num
  unfold Tiny134 at st
  have x := (st.sub ((two.mul hf).add hd)).sub (((two.mul hk).mul hm).mul hz.slope)
  rw [eq] at x
  have nz := mul_ne_zero (mul_ne_zero nt nu) nv
  have sc := x.div ((two.mul hk).mul hz.term) nz
  have nk := hk.nonzero nu
  have nx := hz.term.nonzero nv
  convert sc using 1
  · rw [eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) nk) nx)]
    field_simp
    ring
  · rw [eq_div_iff nz]
    ring

end QSR.Integration.Ord.AxisField.Lower.RawAP
