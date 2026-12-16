import DefsAK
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


theorem affine (co : ConstantsIn O) (nn : n≠0)
    (dn : Pair74 h O η 1 n (n*(2-n))) (dt : Pair74 h O η 1 t (4*t))
    (dw : Pair74 h O η 1 w 0) (dl : Pair74 h O η 1 L₀ (-8*L₀))
    (dj : Pair74 h O η 1 J 0) (dh : Pair74 h O η 1 H 0)
    (pe : Pair74 h O η N R₀ ((n+2)*R₀)) :
    let A := a₁ n t w L₀ J H * R₀
    let U := u₁ n t w L₀ J H * R₀
    let C := c₁ n t * R₀
    Pair74 h O η N A (U+(36*n^3-576*n^2)*C+da n t w L₀ J*R₀) ∧
    Pair74 h O η N U ((2*n-8)*A+(6-n)*U+(12*n^4+552*n^3-1152*n^2)*C+db n t w L₀ J*R₀) ∧
    Pair74 h O η N C (3*C*n) ∧
    A*(-8*n^2-96*n+96)+C*(-48*n^5-864*n^4-2304*n^3)+U*(4*n^2+24*n-48)+ob n t w L₀ J H*R₀=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have pn := CubicI.pn h O η
  have n2 := dn.times dn
  have n3 := n2.times dn
  have d2 := (pn 68).times n2
  have d3 := (pn 408).times n3
  have nd2 : (↑(68:ℕ):ResidueField O)*(n*n)≠0 := mul_ne_zero (by norm_num) (mul_ne_zero nn nn)
  have nd3 : (↑(408:ℕ):ResidueField O)*(n*n*n)≠0 :=
    mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero nn nn) nn)
  have a3 := (((((dh.num 408).add (dj.num 544)).add (dl.num 5712)).add (dt.num 8)).add
    (negPair74 (dw.num 1292))).times n3
  have a2 := (((((dh.num 816).add (dj.num 1360)).add (dl.num 13056)).add (dt.num 15)).add
    (negPair74 (dw.num 5576))).times n2
  have a1 := ((dt.num 112).add (dw.num 8160)).times dn
  have a := divPair79 (negPair74 (((a3.add (negPair74 a2)).add (negPair74 a1)).add (dt.num 2328))) d2 nd2
  have b3 := (((((dh.num 816).add (dj.num 2448)).add (dl.num 24480)).add (dt.num 547)).add
    (negPair74 (dw.num 8772))).times n3
  have b2 := (((((dh.num 1632).add (dj.num 2720)).add (dl.num 26112)).add (negPair74 (dt.num 514))).add
    (negPair74 (dw.num 19312))).times n2
  have b1 := ((dt.num 2552).add (dw.num 16320)).times dn
  have b := divPair79 (negPair74 (((b3.add (negPair74 b2)).add (negPair74 b1)).add (dt.num 4656))) d2 nd2
  have c := divPair79 ((negPair74 (dt.num 19)).times (dn.add (negPair74 (pn 2)))) d3 nd3
  dsimp only
  unfold a₁ u₁ c₁ da db ob
  refine ⟨?_,?_,?_,?_⟩
  · convert a.times pe using 1 <;> push_cast <;> field_simp <;> ring_nf
    have m6 : n^6*n⁻¹^6=1 := by rw [←mul_pow,mul_inv_cancel₀ nn,one_pow]
    linear_combination (-3773184*H*R₀*n^7 + 7546368*H*R₀*n^6 - 3773184*J*R₀*n^7 + 12577280*J*R₀*n^6 + 166020096*L₀*R₀*n^7 - 362225664*L₀*R₀*n^6 - 226576*R₀*n^7*t - 1886592*R₀*n^7*w + 1451936*R₀*n^6*t + 23896832*R₀*n^6*w - 30222464*R₀*n^5*t - 21529344*R₀*n^4*t)*m6
  · convert b.times pe using 1 <;> push_cast <;> field_simp <;> ring_nf
    have m6 : n^6*n⁻¹^6=1 := by rw [←mul_pow,mul_inv_cancel₀ nn,one_pow]
    linear_combination (-7546368*H*R₀*n^7 + 15092736*H*R₀*n^6 - 32700928*J*R₀*n^7 + 25154560*J*R₀*n^6 + 573523968*L₀*R₀*n^7 - 724451328*L₀*R₀*n^6 - 22611360*R₀*n^7*t + 72948224*R₀*n^7*w + 9340480*R₀*n^6*t - 27670016*R₀*n^6*w - 17386240*R₀*n^5*t - 43058688*R₀*n^4*t)*m6
  · convert c.times pe using 1 <;> push_cast <;> field_simp <;> ring_nf
    have m9 : n^9*n⁻¹^9=1 := by rw [←mul_pow,mul_inv_cancel₀ nn,one_pow]
    linear_combination (57*R₀*n^2*t - 114*R₀*n*t)*m9
  · field_simp; ring_nf
    have m7 : n^7*n⁻¹^7=1 := by rw [←mul_pow,mul_inv_cancel₀ nn,one_pow]
    linear_combination (288*H*R₀*n^2 - 576*H*R₀*n - 80*J*R₀*n^3 - 96*J*R₀*n^2 - 768*L₀*R₀*n^3 - 576*L₀*R₀*n^2 - 29*R₀*n^3*t + 364*R₀*n^3*w - 178*R₀*n^2*t + 792*R₀*n^2*w + 336*R₀*n*t - 3312*R₀*n*w + 912*R₀*t)*m7
end QSR.Integration.Ord.AxisField.Lower.MixedAK
