import Project0aa

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Strong0aa
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 240000000
set_option maxRecDepth 230000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {co : ConstantsIn O}
variable {w x t : ResidueField O}
variable {r : Remaining}

open PackT Bound0y

open Static0z

theorem split_real {E : Type} [Field E] [CharZero E] (φ : ℝ →+* E)
    {w t c s : E} (pr : profile m r)
    (sq : 2*w^2+φ m.a*φ m.b=0)
    (eq : read4 (φ m.a) (φ m.b) (φ m.lam) (φ r.K₀) (φ (r.p₂ 0)) (φ (r.p₂ 1)) (φ (r.p₂ 2))
      (φ (r.m₂ 0)) (φ (r.m₂ 1)) (φ (r.m₂ 2))
      (φ (r.f₃ 0)) (φ (r.f₃ 1)) (φ (r.f₃ 2)) (φ (r.f₃ 3)) w t (-4*c) c (2*c) (8*c)
      (40*c) s (-s) 0=0) : StrongLabels m r := by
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
  rw [pr.1,map_zero] at eq
  have rp := congrArg φ pp
  have rq := congrArg φ rr
  simp only [map_mul,map_sub,map_add,map_zero,map_ofNat] at rp rq
  have rel := project na nw sq rp rq eq
  obtain ⟨ev,od,mu⟩ := realpack φ m r
  rw [ev,od,mu] at rel
  simp only [map_mul] at rel
  let A : ℝ := 40*(6*Label0z.F m r+3*m.b*r.K₀)-24*Label0z.M m r+
      (tag m r)^2-128*tag m r-620
  have re : φ (m.a*A) + w*φ (-336*Label0z.D m r)=0 := by
    apply mul_left_cancel₀ na
    unfold A
    simp only [map_mul,map_sub,map_add,map_pow,map_ofNat,map_neg]
    linear_combination rel
  have sq' : w^2= -φ (m.a*m.b/2) := by
    rw [map_div₀,map_mul,map_ofNat]
    linear_combination sq/2
  obtain ⟨u,v⟩ := separate φ (half_pos m.laws.elliptic) sq' re
  exact ⟨(mul_eq_zero.mp v).resolve_left (by norm_num),(mul_eq_zero.mp u).resolve_left m.a_ne⟩

theorem mixed (pr : profile m r) (sl : StrongLabels m r) (bd : Static m r) :
    diff m r=1 ∧ tag m r= -10 ∧ m.b*m.lam= -70/3 := by
  have h := strong_tag pr
  have eq := sl.2
  rcases bd.2.2 with ⟨d,f,u⟩|⟨d,f,u⟩
  · have x : tag m r= -10 := by linarith only [h,d]
    rw [x] at eq u
    exact ⟨d,x,by linarith only [eq,f,u]⟩
  · have x : tag m r=2 := by linarith only [h,d]
    rw [x] at eq u
    exfalso
    linarith only [eq,f,u]

end QSR.Integration.Ord.AxisField.Lower.Strong0aa
