import Combine1G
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

variable {r : Remaining} {T : ℂ} {w : ResidueField O}

noncomputable def eData {E : Type} [_root_.Field E] (a b c l d t z : E) :=
  let F := linF c l d t
  let i := j1 a b l t+3*t^4
  cubic (eConst c (j0 a b l t)) (eOne c a t (a*(l-2*t)) i (r0 a b l t) (h0 a b l t) F)
    (eTwo c t i (j2 t) (r1 a b l t) (h1 a t) F) (eThree c (j2 t)) z

theorem Setup.initial (s : Setup h O r T w) :
    let ι := algebraMap ℂ K
    let a : ℂ := m.a
    let b : ℂ := m.b
    let l : ℂ := m.lam
    let c := cst m
    let d := moment m r
    let p := putConstant s.co
    Reduces O (k h^2*constraint (ι a) (ι c) (ι l) (ι d) (ι (offset m r))
      (W h) (torque h) (δ (torque h)))
      (eData (p a) (p b) (p c) (p l) (p d) (p T) (w^2)) := by
  let q := Lift.cst h s.co 1
  let b := Pair74.cst (h:=h) (η:=1) s.co
  have p := Next.initial s.co s.tang ((map_ne_zero (algebraMap ℂ K)).mpr (nc m)) s.rx
    (q (cst m)) (q (m.lam:ℂ)) (q (moment m r)) (q (offset m r)) s.jw s.jt s.jf s.jy
    (b (cst m)) (b _) (b _) (b _) (pair h (inW h) s.rw s.dw) s.gRead
  dsimp only at p ⊢
  rw [map_add,map_mul (putConstant s.co) 3,map_pow (putConstant s.co) T,map_ofNat,
    mapJ0,mapJ1,mapJ2] at p
  exact p

end QSR.Integration.Ord.AxisField.Lower.Bounded1.Next
