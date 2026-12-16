import Adj1G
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

section
variable {E : Type} [_root_.Field E]
variable (ι : ℂ →+* E)

theorem mapH0 (a b l t : ℂ) :
    ι (h0 a b l t)=h0 (ι a) (ι b) (ι l) (ι t) := by
  simp only [h0,polyrhsH,
    map_add,map_mul,map_sub,map_pow,map_neg,map_one,map_zero,map_ofNat,map_div₀]

theorem mapH1 (a t : ℂ) :
    ι (h1 a t)=h1 (ι a) (ι t) := by
  simp only [h1,
    map_add,map_mul,map_sub,map_pow,map_neg,map_one,map_zero,map_ofNat,map_div₀]

theorem mapR0 (a b l t : ℂ) :
    ι (r0 a b l t)=r0 (ι a) (ι b) (ι l) (ι t) := by
  simp only [r0,polyrhsR,
    map_add,map_mul,map_sub,map_pow,map_neg,map_one,map_zero,map_ofNat,map_div₀]

theorem mapR1 (a b l t : ℂ) :
    ι (r1 a b l t)=r1 (ι a) (ι b) (ι l) (ι t) := by
  simp only [r1,r0,polyrhsR,
    map_add,map_mul,map_sub,map_pow,map_neg,map_one,map_zero,map_ofNat,map_div₀]

theorem mapJ0 (a b l t : ℂ) :
    ι (j0 a b l t)=j0 (ι a) (ι b) (ι l) (ι t) := by
  simp only [j0,polyrhsJ,
    map_add,map_mul,map_sub,map_pow,map_neg,map_one,map_zero,map_ofNat,map_div₀]

theorem mapJ1 (a b l t : ℂ) :
    ι (j1 a b l t)=j1 (ι a) (ι b) (ι l) (ι t) := by
  simp only [j1,j0,polyrhsJ,
    map_add,map_mul,map_sub,map_pow,map_neg,map_one,map_zero,map_ofNat,map_div₀]

theorem mapJ2 (t : ℂ) :
    ι (j2 t)=j2 (ι t) := by
  simp only [j2,
    map_add,map_mul,map_sub,map_pow,map_neg,map_one,map_zero,map_ofNat,map_div₀]

end

variable {r : Remaining} {T : ℂ} {w : ResidueField O}

theorem Setup.gRead (s : Setup h O r T w) :
    let ι := algebraMap ℂ K
    let a : ℂ := m.a
    let b : ℂ := m.b
    let l : ℂ := m.lam
    let c := cst m
    let y := correction h
    let G := ι c*W h*y -
      pJ (ι c) (ι l) (ι (moment m r)) 0 (ι (offset m r)) (W h) (torque h) (δ (torque h))
    let p := putConstant s.co
    Reduces O (k h^2*G) (p c*(p (j0 a b l T)+p (j1 a b l T+3*T^4)*w^2+p (j2 T)*(w^2)^2)) := by
  dsimp only
  have e := (s.co.specialize (cst m)).mul (((num O 3).mul (s.ry.pow 2)).add s.outJ)
  simp only [Nat.cast_ofNat] at e
  have nc' := (map_ne_zero (algebraMap ℂ K)).mpr (nc m)
  convert e using 1
  · rw [errJ,adjoint,s.test.force0,map_zero,← momentIdentity _ _ _ _ _ _ _ nc']
    unfold correction
    ring
  · rw [map_add,map_mul,map_pow,map_ofNat,mapJ0,mapJ1,mapJ2]
    ring

theorem pairG {c g i j : ResidueField O}
    (pc : Pair74 h O 1 1 c 0) (pg : Pair74 h O 1 1 g 0)
    (pi : Pair74 h O 1 1 i 0) (pj : Pair74 h O 1 1 j 0)
    (pw : Pair74 h O 1 1 w (-(w^2+c))) :
    Pair74 h O 1 1 (c*(g+i*w^2+j*(w^2)^2)) (-2*c*w*(w^2+c)*(i+2*j*w^2)) := by
  have z := square pw
  convert pc.times ((pg.add (pi.times z)).add (pj.times (square z))) using 1
  ring

end QSR.Integration.Ord.AxisField.Lower.Bounded1.Next
