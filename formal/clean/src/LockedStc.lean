import ElimStc
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Delay
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 880000000
set_option maxRecDepth 230000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {co : ConstantsIn O}
variable {w x t : ResidueField O}
variable {r : Remaining}

open PackT Bound0y
open Strong0aa StationaryStrong
variable {e : K} {σ : ℕ → K}

theorem restrict {E : Type} [Field E] [CharZero E] (φ : ℝ →+* E)
    {w c s : E} (pr : profile m r) (sl : StrongLabels m r)
    (sq : 2*w^2+φ m.a*φ m.b=0)
    (eq : coreW (φ (coef0 (m.a) (m.b) (m.lam) (r.K₀) (r.p₂ 0) (r.p₂ 1) (r.p₂ 2) (r.m₂ 0) (r.m₂ 1) (r.m₂ 2) (r.f₃ 0) (r.f₃ 1) (r.f₃ 2) (r.f₃ 3))) (φ (coef1 (m.a) (m.b) (m.lam) (r.K₀) (r.p₂ 0) (r.p₂ 1) (r.p₂ 2) (r.m₂ 0) (r.m₂ 1) (r.m₂ 2) (r.f₃ 0) (r.f₃ 1) (r.f₃ 2) (r.f₃ 3))) (φ (coef2 (m.a) (m.b) (m.lam) (r.K₀) (r.p₂ 0) (r.p₂ 1) (r.p₂ 2) (r.m₂ 0) (r.m₂ 1) (r.m₂ 2) (r.f₃ 0) (r.f₃ 1) (r.f₃ 2) (r.f₃ 3))) (φ (coef3 (m.a) (m.b) (m.lam) (r.K₀) (r.p₂ 0) (r.p₂ 1) (r.p₂ 2) (r.m₂ 0) (r.m₂ 1) (r.m₂ 2) (r.f₃ 0) (r.f₃ 1) (r.f₃ 2) (r.f₃ 3))) (φ (coef4 (m.a) (m.b) (m.lam) (r.K₀) (r.p₂ 0) (r.p₂ 1) (r.p₂ 2) (r.m₂ 0) (r.m₂ 1) (r.m₂ 2) (r.f₃ 0) (r.f₃ 1) (r.f₃ 2) (r.f₃ 3))) (φ (coef5 (m.a) (m.b) (m.lam) (r.K₀) (r.p₂ 0) (r.p₂ 1) (r.p₂ 2) (r.m₂ 0) (r.m₂ 1) (r.m₂ 2) (r.f₃ 0) (r.f₃ 1) (r.f₃ 2) (r.f₃ 3))) w (φ (StrongRead.torsion m r))*(-(φ m.a*φ m.b)-w^2)
      -lower (φ (m.a)) (φ (m.b)) (φ (m.lam)) (φ (r.p₂ 0)) (φ (r.p₂ 1)) (φ (r.p₂ 2)) w (φ (StrongRead.torsion m r)) (-4*c) c (2*c) s (-s) 0=0) :
    9*r.K₀*m.a*m.b+9*m.a*m.b*m.lam+18*m.a*m.b*(StrongRead.torsion m r)*(tag m r-10)+4*m.a*(tag m r)^2
      -10*m.a*tag m r-608*m.a-72*m.b*r.f₃ 2+288*m.b*r.m₂ 2=0 := by
  have na := (map_ne_zero φ).mpr m.a_ne
  have nw : w≠0 := by
    intro hw
    rw [hw,zero_pow (by decide : 2≠0),mul_zero,zero_add] at sq
    exact (map_ne_zero φ).mpr m.laws.elliptic.ne' ((map_mul φ _ _).trans sq)
  have ξ : tag m r = 4*r.p₂ 0-2*(m.b*r.p₂ 2/m.a)-m.b*m.lam := by unfold tag;ring
  unfold profile at pr
  dsimp only at pr
  have pp : 12*r.p₂ 0-(5*tag m r-22)-6*m.b*m.lam=0 := by
    rw [ξ]
    linear_combination 12*pr.2.1
  have rr : 6*m.b*r.p₂ 2-m.a*(2*tag m r-22+3*m.b*m.lam)=0 := by
    rw [ξ]
    have v := pr.2.2
    rw [div_eq_iff m.a_ne] at v
    linear_combination 6*v

  have rp := congrArg φ pp
  have rq := congrArg φ rr
  simp only [map_mul,map_sub,map_add,map_zero,map_ofNat] at rp rq

  have od : m.a*(r.f₃ 1-3*r.m₂ 1)-m.b*r.f₃ 3=0 := by
    have l := sl.1
    unfold Label0z.D at l
    have k := m.a_ne
    field_simp at l
    linear_combination l
  have u := congrArg φ od
  simp only [map_mul,map_sub,map_zero,map_ofNat] at u
  have v0 : φ (coef0 (m.a) (m.b) (m.lam) (r.K₀) (r.p₂ 0) (r.p₂ 1) (r.p₂ 2) (r.m₂ 0) (r.m₂ 1) (r.m₂ 2) (r.f₃ 0) (r.f₃ 1) (r.f₃ 2) (r.f₃ 3)) = coef0 (φ (m.a)) (φ (m.b)) (φ (m.lam)) (φ (r.K₀)) (φ (r.p₂ 0)) (φ (r.p₂ 1)) (φ (r.p₂ 2)) (φ (r.m₂ 0)) (φ (r.m₂ 1)) (φ (r.m₂ 2)) (φ (r.f₃ 0)) (φ (r.f₃ 1)) (φ (r.f₃ 2)) (φ (r.f₃ 3)) := by
    simp only [coef0,map_add,map_mul,map_sub,map_neg,map_pow,map_ofNat]
  have v1 : φ (coef1 (m.a) (m.b) (m.lam) (r.K₀) (r.p₂ 0) (r.p₂ 1) (r.p₂ 2) (r.m₂ 0) (r.m₂ 1) (r.m₂ 2) (r.f₃ 0) (r.f₃ 1) (r.f₃ 2) (r.f₃ 3)) = coef1 (φ (m.a)) (φ (m.b)) (φ (m.lam)) (φ (r.K₀)) (φ (r.p₂ 0)) (φ (r.p₂ 1)) (φ (r.p₂ 2)) (φ (r.m₂ 0)) (φ (r.m₂ 1)) (φ (r.m₂ 2)) (φ (r.f₃ 0)) (φ (r.f₃ 1)) (φ (r.f₃ 2)) (φ (r.f₃ 3)) := by
    simp only [coef1,map_add,map_mul,map_sub,map_neg,map_pow,map_ofNat]
  have v2 : φ (coef2 (m.a) (m.b) (m.lam) (r.K₀) (r.p₂ 0) (r.p₂ 1) (r.p₂ 2) (r.m₂ 0) (r.m₂ 1) (r.m₂ 2) (r.f₃ 0) (r.f₃ 1) (r.f₃ 2) (r.f₃ 3)) = coef2 (φ (m.a)) (φ (m.b)) (φ (m.lam)) (φ (r.K₀)) (φ (r.p₂ 0)) (φ (r.p₂ 1)) (φ (r.p₂ 2)) (φ (r.m₂ 0)) (φ (r.m₂ 1)) (φ (r.m₂ 2)) (φ (r.f₃ 0)) (φ (r.f₃ 1)) (φ (r.f₃ 2)) (φ (r.f₃ 3)) := by
    simp only [coef2,map_add,map_mul,map_sub,map_neg,map_pow,map_ofNat]
  have v3 : φ (coef3 (m.a) (m.b) (m.lam) (r.K₀) (r.p₂ 0) (r.p₂ 1) (r.p₂ 2) (r.m₂ 0) (r.m₂ 1) (r.m₂ 2) (r.f₃ 0) (r.f₃ 1) (r.f₃ 2) (r.f₃ 3)) = coef3 (φ (m.a)) (φ (m.b)) (φ (m.lam)) (φ (r.K₀)) (φ (r.p₂ 0)) (φ (r.p₂ 1)) (φ (r.p₂ 2)) (φ (r.m₂ 0)) (φ (r.m₂ 1)) (φ (r.m₂ 2)) (φ (r.f₃ 0)) (φ (r.f₃ 1)) (φ (r.f₃ 2)) (φ (r.f₃ 3)) := by
    simp only [coef3,map_add,map_mul,map_sub,map_neg,map_pow,map_ofNat]
  have v4 : φ (coef4 (m.a) (m.b) (m.lam) (r.K₀) (r.p₂ 0) (r.p₂ 1) (r.p₂ 2) (r.m₂ 0) (r.m₂ 1) (r.m₂ 2) (r.f₃ 0) (r.f₃ 1) (r.f₃ 2) (r.f₃ 3)) = coef4 (φ (m.a)) (φ (m.b)) (φ (m.lam)) (φ (r.K₀)) (φ (r.p₂ 0)) (φ (r.p₂ 1)) (φ (r.p₂ 2)) (φ (r.m₂ 0)) (φ (r.m₂ 1)) (φ (r.m₂ 2)) (φ (r.f₃ 0)) (φ (r.f₃ 1)) (φ (r.f₃ 2)) (φ (r.f₃ 3)) := by
    simp only [coef4,map_add,map_mul,map_sub,map_neg,map_pow,map_ofNat]
  have v5 : φ (coef5 (m.a) (m.b) (m.lam) (r.K₀) (r.p₂ 0) (r.p₂ 1) (r.p₂ 2) (r.m₂ 0) (r.m₂ 1) (r.m₂ 2) (r.f₃ 0) (r.f₃ 1) (r.f₃ 2) (r.f₃ 3)) = coef5 (φ (m.a)) (φ (m.b)) (φ (m.lam)) (φ (r.K₀)) (φ (r.p₂ 0)) (φ (r.p₂ 1)) (φ (r.p₂ 2)) (φ (r.m₂ 0)) (φ (r.m₂ 1)) (φ (r.m₂ 2)) (φ (r.f₃ 0)) (φ (r.f₃ 1)) (φ (r.f₃ 2)) (φ (r.f₃ 3)) := by
    simp only [coef5,map_add,map_mul,map_sub,map_neg,map_pow,map_ofNat]

  rw [v0,v1,v2,v3,v4,v5,pr.1,map_zero] at eq
  have val := necessary na nw sq rp rq u eq
  apply φ.injective
  simp only [map_mul,map_sub,map_add,map_pow,map_ofNat,map_zero]
  linear_combination val

theorem relation (lab : StrongLabels m r)
    (v : 9*r.K₀*m.a*m.b+9*m.a*m.b*m.lam+18*m.a*m.b*(StrongRead.torsion m r)*(tag m r-10)+4*m.a*(tag m r)^2
      -10*m.a*tag m r-608*m.a-72*m.b*r.f₃ 2+288*m.b*r.m₂ 2=0) :
    -14*(tag m r)^2-88*tag m r+2200-384*Label0z.M m r=
      120*m.b*StrongRead.torsion m r*(tag m r-12) := by
  have val : 36*m.a*m.b*StrongRead.torsion m r=
      63*r.K₀*m.a*m.b+27*m.a*m.b*m.lam+216*m.a*r.f₃ 0-576*m.a*r.m₂ 0-
      144*m.b*r.f₃ 2+432*m.b*r.m₂ 2-m.a*((tag m r)^2+92*tag m r+280) := by
    unfold StrongRead.torsion
    rw [mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero (by norm_num) m.a_ne)
      (right_ne_zero_of_mul m.laws.elliptic.ne'))]
  have q := lab.2
  apply mul_left_cancel₀ m.a_ne
  unfold Label0z.M Label0z.F at q
  unfold Label0z.M
  have na := m.a_ne
  linear_combination (norm := field_simp <;> ring) (20/3)*val-(20/3)*v+6*m.a*q


end QSR.Integration.Ord.AxisField.Lower.Delay
