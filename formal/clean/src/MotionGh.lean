import DeltaGg
import RealGg
import PathGg

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGh
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf FastGe FastGg FastGg.Taylor
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 150000000
set_option maxRecDepth 130000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {w x t : ℂ} {r : Remaining}

noncomputable def profile7 (m : Mark Ω B Ψ) (r : Remaining) (w : ℂ) : Params :=
  ⟨gaugeB m w,gaugeD m r w,gaugeN m r w⟩

structure Run (h : Ready u m) (O : ValuationSubring K) (s : K) (w : ℂ)
    (q : Params) (Z : K) (Xv Tv : ℕ → K) : Prop where
  co : ConstantsIn O
  sn : s≠0
  sm : Reduces O s 0
  ms : s∈intrinsic h
  nw : w≠0
  mz : Z∈intrinsic h
  mx : ∀ j, Xv j∈intrinsic h
  mt : ∀ j, Tv j∈intrinsic h
  rz : Reduces O Z (putConstant co 1)
  rx : Reduces O (Xv 0) (putConstant co (7/16))
  rt : Reduces O (Tv 0) (putConstant co 1)
  ds : δ s= -c w*Xv 0*s
  dz : δ Z=c w*(force.atK q s-Z^2-2*s*Tv 0)
  dx : ∀ j, δ (Xv j)=c w*Xv (j+1)
  dt : ∀ j, δ (Tv j)=c w*(Tv (j+1)-Xv 0*Tv j)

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

theorem diffX (h : Ready u m) (w : ℂ) (j : ℕ) (nw : w≠0) :
    δ (axisX h w j) = c w * axisX h w (j+1) := by
  have nz : c w≠0 := (map_ne_zero _).mpr nw
  have a : δ (c w)=0 := Derivation.map_algebraMap δ w
  unfold axisX
  rw [div_eq_mul_inv,Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.leibniz_inv,
    smul_eq_mul,Derivation.leibniz_pow,a,smul_zero,nsmul_zero,mul_zero,mul_zero,zero_add,
    Function.iterate_succ_apply']
  field_simp
  ring

theorem diffT (h : Ready u m) (w t : ℂ) (j : ℕ) (nw : w≠0) :
    δ (axisT h w t j) = c w*(axisT h w t (j+1)-axisX h w 0*axisT h w t j) := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have nz : c w≠0 := (map_ne_zero _).mpr nw
  have a (v : ℂ) : δ (c v)=0 := Derivation.map_algebraMap δ v
  have y : δ (32:K)=0 := by simpa only [c,map_ofNat] using a 32
  have f (n : ℕ) : axisT h w t n*(c w)^n*k h=32*c t*δ^[n] (torque h) := by
    unfold axisT
    rw [div_mul_cancel₀ _ (pow_ne_zero n nz),mul_assoc _ (_ / _),div_mul_cancel₀ _ nk]
  have z := congrArg (fun u : K=>δ u) (f j)
  simp only [Derivation.leibniz,smul_eq_mul,Derivation.leibniz_pow,
    a,y,mul_zero,nsmul_zero,zero_add,add_zero] at z
  have d := f (j+1)
  rw [pow_succ,Function.iterate_succ_apply'] at d
  have x : axisX h w 0*c w*k h=δ (k h) := by
    unfold axisX X
    rw [pow_one,Function.iterate_zero_apply,div_mul_cancel₀ _ nz,div_mul_cancel₀ _ nk]
  apply mul_right_cancel₀ nk
  apply mul_right_cancel₀ (pow_ne_zero j nz)
  rw [←x] at z
  linear_combination z-d

theorem diffS (h : Ready u m) (w t : ℂ) (nw : w≠0) :
    δ (axisS h w t)= -c w*axisX h w 0*axisS h w t := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have nz : c w≠0 := (map_ne_zero _).mpr nw
  have a (v : ℂ) : δ (c v)=0 := Derivation.map_algebraMap δ v
  unfold axisS axisX X
  simp only [div_eq_mul_inv,Derivation.leibniz,smul_eq_mul,Derivation.leibniz_inv,a,
    mul_zero,add_zero,Function.iterate_zero_apply,pow_one]
  field_simp
  ring

end QSR.Integration.Ord.AxisField.Lower.FastGh
