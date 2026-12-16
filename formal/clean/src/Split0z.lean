import Label0z
import Tag0y

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Static0z
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 210000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {co : ConstantsIn O}
variable {w x t : ResidueField O}
variable {r : Remaining}

open PackT Bound0y
open Label0z
variable {E : Type} [Field E] [CharZero E]

theorem separate (φ : ℝ →+* E) {A B c : ℝ} {w : E}
    (hc : 0<c) (sq : w^2= -φ c) (eq : φ A + w*φ B=0) : A=0 ∧ B=0 := by
  have ev : A^2+c*B^2=0 := by
    apply φ.injective
    rw [map_add,map_mul,map_pow,map_pow,map_zero]
    linear_combination (φ A-w*φ B)*eq+(φ B)^2*sq
  have l : 0≤A^2 := sq_nonneg _
  have r : 0≤c*B^2 := mul_nonneg hc.le (sq_nonneg _)
  have z : c*B^2=0 := by linarith only [l,r,ev]
  exact ⟨sq_eq_zero_iff.mp (by linarith only [l,r,ev]),
    sq_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_left hc.ne')⟩

theorem recover (φ : ℝ →+* E) {w : E} {C : ℝ}
    (sq : w^2= -(φ m.a*φ m.b))
    (eq : φ m.a*(φ m.a*(φ C-3*φ m.b*φ r.K₀)-6*φ (m.a*Label0z.F m r))+
      6*w*φ (m.a*Label0z.D m r)=0) :
    Label0z.D m r=0 ∧ 6*Label0z.F m r=C-3*m.b*r.K₀ := by
  have ev : φ (m.a*(m.a*(C-3*m.b*r.K₀)-6*(m.a*Label0z.F m r)))+
      w*φ (6*(m.a*Label0z.D m r))=0 := by
    simp only [map_mul,map_sub,map_ofNat] at eq ⊢
    linear_combination eq
  obtain ⟨ex,ey⟩ := separate φ m.laws.elliptic (by rw [map_mul];exact sq) ev
  have ej := (mul_eq_zero.mp ex).resolve_left m.a_ne
  refine ⟨(mul_eq_zero.mp ((mul_eq_zero.mp ey).resolve_left (by norm_num))).resolve_left m.a_ne,?_⟩
  apply mul_left_cancel₀ m.a_ne
  linear_combination -ej

theorem xi (m : Mark Ω B Ψ) (r : Remaining) :
    tag m r=2*r.p₂ 0+2*diff m r-m.b*m.lam := by
  unfold tag diff
  ring

theorem type1 (φ : ℝ →+* E) {w : E} (sq : w^2= -(φ m.a*φ m.b))
    (ed : diff m r=1)
    (hh : (φ m.a)^2*(φ m.a*(6*φ m.b*φ r.K₀+6*φ (r.p₂ 0)-18-φ m.b*φ m.lam)+
       12*φ (m.a*Label0z.F m r)+2*φ (m.a*Label0z.M m r))-12*φ m.a*w*φ (m.a*Label0z.D m r)=0)
    (jj : φ m.a*(φ m.a*(7-3*φ m.b*φ r.K₀)-6*φ (m.a*Label0z.F m r))+
      6*w*φ (m.a*Label0z.D m r)=0) :
    Label0z.D m r=0 ∧ 6*Label0z.F m r=7-3*m.b*r.K₀ ∧ Label0z.M m r=5-3*tag m r/2-m.b*m.lam := by
  obtain ⟨od,ev⟩ := recover (C:=7) φ sq (by rw [map_ofNat];exact jj)
  rw [od,mul_zero,map_zero,mul_zero,sub_zero] at hh
  have eq : m.a^2*(m.a*(6*m.b*r.K₀+6*r.p₂ 0-18-m.b*m.lam)+12*(m.a*Label0z.F m r)+2*(m.a*Label0z.M m r))=0 := by
    apply φ.injective
    simpa only [map_mul,map_ofNat,map_pow,map_zero,map_add,map_sub] using hh
  have e := (mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ m.a_ne)
  refine ⟨od,ev,?_⟩
  rw [xi,ed]
  apply mul_left_cancel₀ m.a_ne
  linear_combination e/2 - m.a*ev

theorem type2 (φ : ℝ →+* E) {w : E} (sq : w^2= -(φ m.a*φ m.b))
    (ed : diff m r=2)
    (hh : 2*(φ m.a)^2*(φ m.a*(3*φ m.b*φ r.K₀+6*φ (r.p₂ 0)-30-3*φ m.b*φ m.lam)+
       6*φ (m.a*Label0z.F m r)+φ (m.a*Label0z.M m r))-12*φ m.a*w*φ (m.a*Label0z.D m r)=0)
    (jj : φ m.a*(φ m.a*(26-3*φ m.b*φ r.K₀)-6*φ (m.a*Label0z.F m r))+
      6*w*φ (m.a*Label0z.D m r)=0) :
    Label0z.D m r=0 ∧ 6*Label0z.F m r=26-3*m.b*r.K₀ ∧ Label0z.M m r=16-3*tag m r := by
  obtain ⟨od,ev⟩ := recover (C:=26) φ sq (by rw [map_ofNat];exact jj)
  rw [od,mul_zero,map_zero,mul_zero,sub_zero] at hh
  have eq : 2*m.a^2*(m.a*(3*m.b*r.K₀+6*r.p₂ 0-30-3*m.b*m.lam)+6*(m.a*Label0z.F m r)+m.a*Label0z.M m r)=0 := by
    apply φ.injective
    simpa only [map_mul,map_ofNat,map_pow,map_zero,map_add,map_sub] using hh
  have e := (mul_eq_zero.mp eq).resolve_left (mul_ne_zero two_ne_zero (pow_ne_zero _ m.a_ne))
  refine ⟨od,ev,?_⟩
  rw [xi,ed]
  apply mul_left_cancel₀ m.a_ne
  linear_combination e - m.a*ev

end QSR.Integration.Ord.AxisField.Lower.Static0z
