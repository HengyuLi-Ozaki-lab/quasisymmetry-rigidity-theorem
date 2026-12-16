import Start1F
import FaceH1F
import FaceR1F
import FaceJ1F
import NormR1F
import NormJ1F
import Constants1F
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Bounded1.Next
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT SmallAB FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1100000000
set_option maxRecDepth 148000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

open SmallAC Bounded1

variable {r : Remaining} {T : ℂ} {w t : ResidueField O}

noncomputable def errH (h : Ready u m) := k h^2*(δ (δ (torque h))-W h*δ (torque h))

noncomputable def errR (h : Ready u m) (r : Remaining) := -(k h^2)*
    (k h^2*(δ (X h)+3*W h*X h+q68 h-2*W h^2) +
      radial (algebraMap ℂ K) m r (W h) (torque h) (δ (torque h)))

noncomputable def errJ (h : Ready u m) (r : Remaining) := -(k h^2)*
    (k h^2*((X h-W h)*(3*(X h-W h)-W h)) +
      adjoint (algebraMap ℂ K) m r (W h) (torque h) (δ (torque h)))

theorem restore (co : ConstantsIn O) (s : ℂ) (ns : s≠0)
    {e y : K} (p : Reduces O (algebraMap ℂ K s*e-y) 0) (r : Reduces O y t) :
    Reduces O e (t/putConstant co s) := by
  have u := (p.add r).div (co.specialize s) ((map_ne_zero _).mpr ns)
  rw [sub_add_cancel,zero_add,mul_div_cancel_left₀ _ ((map_ne_zero _).mpr ns)] at u
  exact u

theorem Setup.band (b : Setup h O r T w) : Small h O r hp :=
  hotH r b.rows b.test b.good b.hot

theorem Setup.outH (b : Setup h O r T w) :
    let a := putConstant b.co (m.a:ℂ)
    let u := putConstant b.co (m.b:ℂ)
    let l := putConstant b.co (m.lam:ℂ)
    let t := putConstant b.co T
    Reduces O (errH h) (h0 a u l t+h1 a t*w^2) := by
  letI : CharZero (ResidueField O) := b.co.characteristic
  dsimp only
  have y := liftrhsH r b.co b.rt b.rw
  have p := b.band
  unfold Small at p
  rw [readhp] at p
  rw [←hEval _ _ _ _ _ ((map_ne_zero _).mpr (nb m))]
  have z : Reduces O (algebraMap ℂ K (2*(m.b:ℂ))*errH h-readW0q h r rhsH) 0 := by
    convert p using 1
    simp only [map_mul,map_ofNat,evalInc,errH]
    ring
  have f := restore b.co _ (mul_ne_zero (by norm_num) (nb m)) z y
  rw [map_mul,map_ofNat] at f
  exact f

theorem Setup.outR (b : Setup h O r T w) :
    let a := putConstant b.co (m.a:ℂ)
    let u := putConstant b.co (m.b:ℂ)
    let l := putConstant b.co (m.lam:ℂ)
    let t := putConstant b.co T
    Reduces O (errR h r) (r0 a u l t+r1 a u l t*w^2) := by
  letI : CharZero (ResidueField O) := b.co.characteristic
  dsimp only
  have y := liftrhsR r b.co b.rt b.rw
  have p := (show Reduces O (k h^2*readW0q h r topR1 + readW0q h r rhsR) 0 from
    faceR r b.rows b.test b.good b.hot b.band).neg
  rw [neg_zero,←normalizeR] at p
  have z : Reduces O (algebraMap ℂ K (4*cst m)*errR h r-readW0q h r rhsR) 0 := by
    convert p using 1
    unfold errR
    ring
  have q := (map_ne_zero (putConstant b.co)).mpr (nc m)
  unfold cst at q
  rw [map_mul] at q
  rw [←rEval _ _ _ _ _ q]
  have f := restore b.co _ (mul_ne_zero (by norm_num) (nc m)) z y
  simp only [cst,map_mul,map_pow,map_ofNat] at f
  exact f

theorem Setup.outJ (b : Setup h O r T w) :
    let a := putConstant b.co (m.a:ℂ)
    let u := putConstant b.co (m.b:ℂ)
    let l := putConstant b.co (m.lam:ℂ)
    let t := putConstant b.co T
    Reduces O (errJ h r) (j0 a u l t+j1 a u l t*w^2+j2 t*(w^2)^2) := by
  letI : CharZero (ResidueField O) := b.co.characteristic
  dsimp only
  have y := liftrhsJ r b.co b.rt b.rw
  have p := (show Reduces O (k h^2*readW0q h r topJ1 + readW0q h r rhsJ) 0 from
    faceJ r b.rows b.test b.good b.hot b.band).neg
  rw [neg_zero,←normalizeJ] at p
  have z : Reduces O (algebraMap ℂ K (48*(cst m)^2)*errJ h r-readW0q h r rhsJ) 0 := by
    convert p using 1
    unfold errJ
    ring
  have q := (map_ne_zero (putConstant b.co)).mpr (nc m)
  unfold cst at q
  rw [map_mul] at q
  rw [←jEval _ _ _ _ _ q]
  have f := restore b.co _ (mul_ne_zero (by norm_num) (pow_ne_zero _ (nc m))) z y
  simp only [cst,map_mul,map_pow,map_ofNat] at f
  exact f

end QSR.Integration.Ord.AxisField.Lower.Bounded1.Next
