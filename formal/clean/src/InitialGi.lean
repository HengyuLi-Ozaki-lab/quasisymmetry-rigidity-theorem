import InputGi
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGi
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf FastGe FastGg.Taylor
open FastGg (axisX axisZ gaugeB gaugeN)
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 150000000
set_option maxRecDepth 130000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {w x t : ℂ} {r : Remaining}

structure Run (h : Ready u m) (O : ValuationSubring K) (s : K) (w : ℂ)
    (q : Params) (Z : K) (Xv Tv : ℕ → K) : Prop where
  co : ConstantsIn O
  base : Time0u.Base h O co (putConstant co w)
  pole : Reduces O (X h) (putConstant co (w/2))
  sn : s≠0
  sm : Reduces O s 0
  ms : s∈intrinsic h
  nw : w≠0
  mz : Z∈intrinsic h
  mx : ∀ j, Xv j∈intrinsic h
  mt : ∀ j, Tv j∈intrinsic h
  rz : Reduces O Z (putConstant co 1)
  rx : Reduces O (Xv 0) (putConstant co (1/2))
  rt : Reduces O (Tv 0) (putConstant co q.N)
  ds : δ s= -2*c w*Xv 0*s
  dz : δ Z=c w*(1+(70/3)*s+c q.B*s^2-Z^2-2*s*Tv 0)
  dx : ∀ j, δ (Xv j)=c w*Xv (j+1)
  dt : ∀ j, δ (Tv j)=c w*Tv (j+1)

variable {s Z : K} {q : Params} {Xv Tv : ℕ → K}

theorem Run.mem (f : Run h O s w q Z Xv Tv) (a : Curve) : a.atK q s∈intrinsic h := by
  have v (e : Expr68) : e.read (point q s)∈intrinsic h := by
    induction e with
    | atom j =>
      change point q s j∈intrinsic h
      unfold point
      split_ifs <;> first | exact f.ms | exact (intrinsic h).algebraMap_mem _ | exact one_mem _
    | lit n => exact natCast_mem _ n
    | neg _ a => exact neg_mem a
    | add _ _ a b => exact add_mem a b
    | mul _ _ a b => exact mul_mem a b
    | pow _ n a => exact pow_mem a _
  exact div_mem (v _) (natCast_mem _ _)

theorem Run.frame (f : Run h O s w q Z Xv Tv) : Frame O s (point q s) :=
  point_frame q f.co f.sn f.sm


theorem diffT (h : Ready u m) (w : ℂ) (j : ℕ) (nw : w≠0) :
    δ (axisV h w j) = c w * axisV h w (j+1) := by
  have nz : c w≠0 := (map_ne_zero _).mpr nw
  have na : c m.a≠0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have a (v : ℂ) : δ (c v)=0 := Derivation.map_algebraMap δ v
  unfold axisV
  simp only [div_eq_mul_inv,Derivation.leibniz,smul_eq_mul,Derivation.leibniz_inv,
    Derivation.leibniz_pow,a,smul_zero,nsmul_zero,mul_zero,zero_add,add_zero,
    Function.iterate_succ_apply']
  field_simp
  ring

theorem diffS (h : Ready u m) (w : ℂ) (nw : w≠0) :
    δ (axisS h w)= -2*c w*axisX h w 0*axisS h w := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have nz : c w≠0 := (map_ne_zero _).mpr nw
  have a (v : ℂ) : δ (c v)=0 := Derivation.map_algebraMap δ v
  unfold axisS axisX X
  simp only [div_eq_mul_inv,Derivation.leibniz,smul_eq_mul,Derivation.leibniz_inv,Derivation.leibniz_pow, nsmul_eq_mul,a,
    mul_zero,add_zero,Function.iterate_zero_apply,pow_one]
  field_simp
  ring


theorem diffZ (h : Ready u m) (g : w≠0) (sq : w^2= -(m.a:ℂ)*m.b) (lab : Fixed m r) :
    δ (axisZ h w)=c w*(1+(70/3)*axisS h w+c (gaugeB m w)*(axisS h w)^2-
                       (axisZ h w)^2-2*axisS h w*axisV h w 0) := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have nw : c w≠0 := (map_ne_zero _).mpr g
  have na : c m.a≠0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have id : c w^2 = -q68 h := by
    unfold c q68
    rw [←map_pow,sq,map_mul,map_neg,neg_mul]
  have dw : δ (W h) = c m.a*c m.lam/k h^2-(c m.a)^2/k h^4-
      2*(c m.a*torque h/k h^2)+c w^2-W h^2 := by
    rw [id]
    change δ (W h) = realInclusion m.a*realInclusion m.lam/k h^2-(realInclusion m.a)^2/k h^4-
      2*(realInclusion m.a*torque h/k h^2)+ -q68 h-W h^2
    have law : δ (W h)+q68 h+W h^2= realInclusion m.a*realInclusion m.lam/k h^2-
      (realInclusion m.a)^2/k h^4-2*(realInclusion m.a*torque h/k h^2) := shear_law h
    linear_combination law
  have a (v : ℂ) : δ (c v)=0 := Derivation.map_algebraMap δ v

  have cl : c m.lam=70*c m.a/(3*(c w)^2) := by
    unfold c
    rw [(lab.terms sq g).2.1,map_div₀,map_mul,map_mul,map_pow,map_ofNat,map_ofNat]
  have cB : c (gaugeB m w)= -(c w)^6/(c m.a)^2 := by
    unfold c gaugeB;rw [map_div₀,map_neg,map_pow,map_pow]
  have sa : axisS h w=c m.a^2/(c w)^4/k h^2 := by
    unfold axisS scale c;rw [map_div₀,map_pow,map_pow]
  have sY : axisS h w *axisV h w 0 = c m.a*torque h/(c w)^2/k h^2 := by
    rw [sa]
    unfold axisV
    rw [Function.iterate_zero_apply,pow_zero,mul_one]
    field_simp <;> ring
  rw [mul_assoc 2,sY,cB,sa]
  unfold axisZ
  rw [div_eq_mul_inv,Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.leibniz_inv,
    smul_eq_mul,a,mul_zero,mul_zero,zero_add,dw,cl]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_pow]
  have hw := mul_inv_cancel₀ nw
  have ha := mul_inv_cancel₀ na
  have hw7 : (c w*(c w)⁻¹)^7=1 := by rw [hw,one_pow]
  have ha2 : (c m.a*(c m.a)⁻¹)^2=1 := by rw [ha,one_pow]
  linear_combination
    ((c w)⁻¹*(c m.a)^4*(c m.a)⁻¹^2*(k h)⁻¹^4)*hw7+
    ((c w)⁻¹*(c m.a)^2*(k h)⁻¹^4)*ha2+
    (2*torque h*(c w)⁻¹*c m.a*(k h)⁻¹^2-
      (70/3)*(c w)⁻¹^3*(c m.a)^2*(k h)⁻¹^2+
      (c w)⁻¹*(W h)^2+c w)*hw

end QSR.Integration.Ord.AxisField.Lower.FastGi
