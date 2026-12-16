import MotionGh
import PolarGg
import TipsGg
import AdvanceZGg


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

variable {s Z : K} {q : Params} {Xv Tv : ℕ → K} {p : Probe h O}
variable {d U V J : ℂ}

structure Weight (p : Probe h O) (s : K) (w d : ℂ) : Prop where
  M5 : s^5*p.M∈O
  slope : p.ν=d*w
  good : d≠2

theorem derivative {u : K} (f : Run h O s w q Z Xv Tv) (a : Weight p s w d)
    (D : Drift p s u J) (m : u∈intrinsic h) :
    Drift p s (δ u/c w) (-d*J) := by
  have v := (D.derive m).factor (as_member f.sm) (Near.fixed O s w⁻¹)
  rw [a.slope,show -(d*w)*J*w⁻¹= -d*J by have := f.nw;field_simp;ring,
    show c w⁻¹=(c w)⁻¹ from map_inv₀ _ _,←div_eq_mul_inv] at v
  exact v

theorem shift {u : K} (f : Run h O s w q Z Xv Tv) (a : Weight p s w d)
    (q' : Curve) (m : u∈intrinsic h)
    (D : Drift p s (u-q'.atK q s) J) (M : Drift p s (Xv 0-phase5.atK q s) U) :
    Drift p s (δ u/c w+phase5.atK q s*q'.rate.atK q s) (-d*J) := by
  have z := derivative f a D (sub_mem m (f.mem q'))
  have rm := q'.rate.near q f.co (as_member f.sm)
  rw [q'.flat] at rm
  have b := z.sub (M.factor (as_member f.sm) rm)
  rw [mul_zero,sub_zero,map_sub,q'.derivative q f.ds] at b
  have nw : c w≠0 := (map_ne_zero _).mpr f.nw
  convert b using 1
  field_simp
  ring

theorem xStep (f : Run h O s w q Z Xv Tv) (a : Weight p s w d)
    (M : Drift p s (Xv 0-phase5.atK q s) U) (i : ℕ) (z y : Curve)
    (e : Small O s (y.atK q s+phase5.atK q s*z.rate.atK q s))
    (D : Drift p s (Xv i-z.atK q s) J) :
    Drift p s (Xv (i+1)-y.atK q s) (-d*J) := by
  have v := (shift f a z (f.mx i) D M).sub
    (Drift.negligible p f.sn (as_member f.sm) a.M5 e)
  rw [f.dx i,mul_div_cancel_left₀ _ ((map_ne_zero _).mpr f.nw),sub_zero,
    add_sub_add_right_eq_sub] at v
  exact v

theorem tStep (f : Run h O s w q Z Xv Tv) (a : Weight p s w d)
    (M : Drift p s (Xv 0-phase5.atK q s) U) (i : ℕ) (z y : Curve)
    (e : Small O s (y.atK q s+phase5.atK q s*(z.rate.atK q s-z.atK q s)))
    (S : z.start q=(7/16)^i)
    (D : Drift p s (Tv i-z.atK q s) J) :
    Drift p s (Tv (i+1)-y.atK q s) ((7/16-d)*J+(7/16)^i*U) := by
  have ms := as_member f.sm
  have x0 : Tilt p s (Xv 0) (phase5.atK q s) (7/16) U :=
    ⟨by rw [←start5 q];exact phase5.near q f.co ms,M⟩
  have t0 : Tilt p s (Tv i) (z.atK q s) ((7/16)^i) J :=
    ⟨by rw [←S];exact z.near q f.co ms,D⟩
  have v := ((shift f a z (f.mt i) D M).add (x0.mul t0 ms).drift).sub
    (Drift.negligible p f.sn ms a.M5 e)
  rw [f.dt i,mul_div_cancel_left₀ _ ((map_ne_zero _).mpr f.nw)] at v
  convert v using 1 <;> ring

theorem zZero (f : Run h O s w q Z Xv Tv) (a : Weight p s w d)
    (M : Drift p s (Xv 0-phase5.atK q s) U)
    (T : Drift p s (Tv 0-phase10.atK q s) V)
    (D : Drift p s (Z-phase4.atK q s) J) : J=0 := by
  have ms := as_member f.sm
  have z0 : Tilt p s Z (phase4.atK q s) 1 J :=
    ⟨by rw [←start4 q];exact phase4.near q f.co ms,D⟩
  have nz : Near O s (2*s) 0 := ⟨2,by simpa only [map_ofNat] using f.co 2,by
    rw [show c 0=0 from map_zero _,zero_add,mul_comm]⟩
  have sh := ((shift f a phase4 f.mz D M).add (z0.mul z0 ms).drift).add (T.factor ms nz)
  rw [f.dz,mul_div_cancel_left₀ _ ((map_ne_zero _).mpr f.nw)] at sh
  have y := moveZ f.frame
  have e : phase0.atK q s=s := by
    change s/((1:ℕ):K)=s
    rw [Nat.cast_one,div_one]
  rw [e] at y
  have z := sh.sub (Drift.negligible p f.sn ms a.M5 y)
  have b : Drift p s 0 ((2-d)*J) := by convert z using 1 <;> ring
  have k := b.value
  rw [mul_zero,map_zero] at k
  exact (mul_eq_zero.mp k.symm).resolve_left (sub_ne_zero.mpr (Ne.symm a.good))

end QSR.Integration.Ord.AxisField.Lower.FastGh
