import OriginAK
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.MixedAK
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 150000000
set_option maxRecDepth 110000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

open CubicI ShiftedAH
variable {a b r z x y N : K} {A U C L₀ J H R₀ : ResidueField O}


theorem dstep {x : K} {l d : ResidueField O}
    (g : Tangent69 h O η) (mx : x∈intrinsic h)
    (dp : Pair74 h O η (r⁻¹) l d) (hx : Reduces O (x/r) l) :
    Reduces O ((η*δ x)/r) d := by
  rw [div_eq_inv_mul] at hx
  rw [div_eq_inv_mul,←mul_assoc]
  exact replace2g g dp mx hx

theorem jets (g : Tangent69 h O η)
    (nr : r≠0) (rr : Reduces O r 0)
    (hz : Reduces O z n) (mz : z∈intrinsic h) (mr : r∈intrinsic h)
    (my : y∈intrinsic h)
    (hy : Wave O r y 0 0 (-12*n))
    (sz : Wave O r (η*δ z) (z*(2-z)) (n*(2-n)) (-2*n^2))
    (sr : Reduces O ((η*δ r)/r) n) :
    Wave O r (η*δ y) 0 0 (-24*n) ∧
    Wave O r (η*δ (η*δ z)) ((2-2*z)*(z*(2-z))) ((2-2*n)*(n*(2-n))) (6*n^2*(n-2)) := by
  have dn : Pair74 h O η 1 n (n*(2-n)) :=
    ⟨z,mz,by rw [one_mul];exact hz,by rw [one_mul];exact sz.term⟩
  have dr : Pair74 h O η r⁻¹ 1 n :=
    ⟨r,mr,by rw [inv_mul_cancel₀ nr];exact Reduces.one O,by rw [mul_assoc,←div_eq_inv_mul];exact sr⟩
  have d1 : Pair74 h O η r⁻¹ (-12*n) (-24*n) := by
    convert (negPair74 (dn.num 12)).times dr using 1 <;> push_cast <;> ring
  have d2 : Pair74 h O η r⁻¹ (-2*n^2) (-2*n^2*(4-n)) := by
    convert (negPair74 ((dn.times dn).num 2)).times dr using 1 <;> push_cast <;> ring
  have sy := hy.slope
  rw [sub_zero] at sy
  have py := dstep g my d1 sy
  have two : Reduces O 2 2 := by simpa using num O 2
  have l := two.sub (two.mul hz)
  have mz' : η*δ z-z*(2-z)∈intrinsic h :=
    sub_mem (mul_mem g.inside (intrinsic_stable h _ mz)) (mul_mem mz (sub_mem (ofNat_mem _ 2) mz))
  have sc := dstep g mz' d2 sz.slope
  have e : η*δ (z*(2-z))=(2-2*z)*(η*δ z) := by
    rw [Derivation.leibniz,map_sub,Fast.derivative_numeral δ 2,smul_eq_mul,smul_eq_mul]
    ring
  rw [map_sub,mul_sub,e] at sc
  refine ⟨Wave.make rr nr (Reduces.zero O) (by rwa [sub_zero]), Wave.make rr nr (l.mul sz.base) ?_⟩
  convert sc.add (l.mul sz.slope) using 1 <;> ring

theorem constZ {Z S T : K} {Z₀ : ResidueField O}
    (nr : r≠0) (rr : Reduces O r 0) (hz : Reduces O z n) (hZ : Reduces O Z Z₀) (nn : n≠0)
    (eq : S*T=Z*(4*z^2*r+4*z)) :
    Wave O r Z (S*T/(4*z)) Z₀ (-n*Z₀) := by
  have nz := hz.nonzero nn
  have e : S*T/(4*z)=Z*(1+z*r) := by
    rw [eq]
    field_simp
    ring
  rw [e]
  have u := hZ.mul ((Reduces.one O).add (hz.mul rr))
  rw [mul_zero,add_zero,mul_one] at u
  refine ⟨u,hZ,?_⟩
  convert hz.neg.mul hZ using 1
  field_simp
  ring

theorem chart {Z Z' : K} {Z₀ : ResidueField O}
    (hz : Reduces O z n)
    (hx : Wave O r x (-2) (-2) (-6*n))
    (hy : Wave O r y 0 0 (-12*n))
    (dy : Wave O r (η*δ y) 0 0 (-24*n))
    (sz : Wave O r (η*δ z) (z*(2-z)) (n*(2-n)) (-2*n^2))
    (ddz : Wave O r (η*δ (η*δ z)) ((2-2*z)*(z*(2-z))) ((2-2*n)*(n*(2-n))) (6*n^2*(n-2)))
    (rz : Wave O r Z Z' Z₀ (-n*Z₀)) :
    Wave O r (y+2*x^2) 8 8 (36*n) ∧
    Wave O r (η*δ y+7*x*y+6*x^3) (-48) (-48) (-288*n) ∧
    Wave O r (Z*(z-x)) (Z'*(z+2)) (Z₀*(n+2)) (-n*Z₀*(n-4)) ∧
    Wave O r (Z*(η*δ z-y+z*(z-x))) (4*z*Z') (4*n*Z₀) (12*n*Z₀) ∧
    Wave O r (Z*(η*δ (η*δ z)-η*δ y+η*δ z*(z-x)+z*(η*δ z-y)+(x+z)*(η*δ z-y+z*(z-x))))
      0 0 (-12*n^2*Z₀) := by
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
end QSR.Integration.Ord.AxisField.Lower.MixedAK
