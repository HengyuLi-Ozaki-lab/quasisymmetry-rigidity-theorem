import ForceTL
import DominantTL
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTL
open FaceZ





open CommonTF (Clock frame_x)
open CommonTB EndW0r Time0s Time0t Bound0y
variable {E ρ η : K} {R Z T : ResidueField O} {χ t : ℂ} {r : Remaining}

theorem notImaginary {F : Type} [Field F] [CharZero F]
    (φ : ℝ →+* F) (x y : ℝ) {t : F} (st : t^2= -119795/3711)
    (c : φ x+t*φ y=0) : x=0 := by
  have f : x^2+(119795/3711)*y^2=0 := by
    apply φ.injective
    simp only [map_zero,map_add,map_div₀,map_ofNat,map_pow,map_mul]
    linear_combination (φ x-t*φ y)*c+(φ y)^2*st
  by_contra nx
  have p : 0<x^2 := sq_pos_of_ne_zero nx
  have u : 0≤(119795/3711)*y^2 := by positivity
  linarith

theorem Scene.zero (z : Scene h r O χ t) (rows : FieldRows h r) : r.p₂ 1=0 := by
  letI : CharZero (ResidueField O) := z.co.characteristic
  let φ := (putConstant z.co).comp Complex.ofRealHom
  have profile := congrArg φ (CommonTD.xcoef m r)
  simp only [map_mul,map_sub,map_add,map_ofNat,map_zero] at profile
  obtain ⟨p,A,B₀,C,g,_,_,_⟩ := z.order rows
  have eq := g.transport
  rw [one_mul] at eq
  subst B₀
  have na := (map_ne_zero φ).mpr m.a_ne
  have nb := (map_ne_zero φ).mpr (right_ne_zero_of_mul m.laws.elliptic.ne')
  have z0 := forced na nb (z.law.map (putConstant z.co)) profile
    (g.stepR z.spot r rows) (g.stepH z.spot r rows) (g.stepF z.spot r rows)
  rcases z0 with v|⟨s,v⟩
  · exact (map_eq_zero_iff φ φ.injective).mp v
  have n : 5216502503140*m.a^2*m.b*r.p₂ 1=0 := by
    apply notImaginary φ _ (mix m.a m.b m.lam r.K₀ (r.p₂ 1) (r.p₂ 2) (r.m₂ 2) (r.f₃ 2)) s
    unfold mix at v ⊢
    simp only [map_mul,map_pow,map_ofNat,map_neg,map_sub,map_add]
    exact v
  exact (mul_eq_zero.mp n).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num)
    (pow_ne_zero 2 m.a_ne)) (right_ne_zero_of_mul m.laws.elliptic.ne'))

theorem zero (r : Remaining) (rows : FieldRows h r) (ends : EndsW0j h)
    (co : ConstantsIn O) (kout : k h∉O) (wout : W h∉O) (ix : X h/k h∈O) :
    r.p₂ 1=0 := by
  obtain ⟨χ,t,z⟩ := scene r rows ends co kout wout ix
  exact z.zero rows

end CommonTL
end QSR.Integration.Ord.AxisField.Lower
