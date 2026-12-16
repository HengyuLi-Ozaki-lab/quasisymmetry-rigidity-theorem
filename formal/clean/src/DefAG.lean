import WeightAG
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAG
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 480000000
set_option maxRecDepth 150000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

variable {x e d y R A : K}

noncomputable def full (x e d y : K) : K := d^2*(2*x^2 - 2*x) + d*(-3*e*x^2 + 2*e*x - 32*x^2 + 144*x - 288) - 48*e*x + 32*x^4 + x^3*(-4*e - 192) + x^2*(e^2 + 32*e) + 32*y^2 + y*(2*d^2 - 3*d*e - 16*d + e^2 - 4*e*x + 24*e + 64*x^2 - 160*x - 192)
noncomputable def cone (x e d : K) : K :=
    -240*d^2+(6*e^2-96*e*x+256*x^2)*d+x*e*(e^2-12*e*x+32*x^2)
noncomputable def rest (x e d y : K) : K := 672*d^3*x^2 - 672*d^3*x + 672*d^3*y - 6*d^2*e^2*x^2 + 6*d^2*e^2*x - 6*d^2*e^2*y + 48*d^2*e*x^3 - 1344*d^2*e*x^2 + 48*d^2*e*x*y + 960*d^2*e*x - 1296*d^2*e*y - 160*d^2*x^4 - 800*d^2*x^3 - 256*d^2*x^2*y - 1728*d^2*x^2 - 864*d^2*x*y + 16128*d^2*x - 96*d^2*y^2 - 192*d^2*y + 9*d*e^3*x^2 - 6*d*e^3*x + 9*d*e^3*y - 72*d*e^2*x^3 + 912*d*e^2*x^2 - 72*d*e^2*x*y - 720*d*e^2*x + 816*d*e^2*y + 240*d*e*x^4 - 1408*d*e*x^3 + 384*d*e*x^2*y + 8064*d*e*x^2 - 960*d*e*x*y + 144*d*e*y^2 + 2880*d*e*y + 13312*d*x^4 - 56064*d*x^3 + 24320*d*x^2*y - 52992*d*x*y + 11520*d*y^2 - 3*e^4*x^2 - 3*e^4*y + 36*e^3*x^3 - 240*e^3*x^2 + 36*e^3*x*y - 216*e^3*y - 272*e^2*x^4 + 1728*e^2*x^3 - 416*e^2*x^2*y + 1440*e^2*x*y - 144*e^2*y^2 + 1088*e*x^5 - 9856*e*x^4 + 2048*e*x^3*y - 13440*e*x^2*y + 960*e*x*y^2 - 4608*e*y^2 - 2560*x^6 - 6656*x^4*y - 8704*x^3*y - 5632*x^2*y^2 - 7680*x*y^2 - 1536*y^3
noncomputable def facm (x e d y : K) : K := 48*d - 3*e^2 + 24*e*x + 72*e - 80*x^2 + 672*x - 48*y - 1152
noncomputable def facd (x e d y : K) : K := 1152*d*x^2 - 1152*d*x + 1152*d*y - 864*e*x^2 + 576*e*x - 864*e*y - 9216*x^2 + 41472*x - 4608*y - 82944
noncomputable def facy (x e d y : K) : K := -144*d^2 + 216*d*e + 1152*d - 72*e^2 + 288*e*x - 1728*e - 4608*x^2 + 11520*x - 4608*y + 13824
noncomputable def facx (x e d y : K) : K := 1152*d^2*x - 576*d^2 - 1728*d*e*x + 576*d*e - 18432*d*x + 41472*d + 576*e^2*x - 3456*e*x^2 + 18432*e*x - 1152*e*y - 13824*e + 36864*x^3 - 165888*x^2 + 36864*x*y - 46080*y
noncomputable def faceE (x e d y : K) : K := -864*d*x^2 + 576*d*x - 864*d*y + 576*e*x^2 + 576*e*y - 1152*x^3 + 9216*x^2 - 1152*x*y - 13824*x + 6912*y

theorem link (x e d y : K) : full x e d y = 4*eqB2g (x-2) ((e-d)/4) e (y+2*x) := by
  unfold full eqB2g
  ring

theorem fullI (h : Ready u m) (mx : x∈intrinsic h) (me : e∈intrinsic h)
    (md : d∈intrinsic h) (my : y∈intrinsic h) : full x e d y∈intrinsic h := by
  unfold full
  repeat' first | assumption | (exact ofNat_mem (intrinsic h) _) | apply mul_mem | apply sub_mem |
    apply add_mem | apply neg_mem | apply pow_mem

theorem intFactors (mx : x∈O) (me : e∈O) (md : d∈O) (my : y∈O) :
    facm x e d y ∈ O ∧ facd x e d y ∈ O ∧ facy x e d y ∈ O := by
  unfold facm facd facy
  repeat' first | constructor | assumption | (exact ofNat_mem O.toSubring _) |
    apply O.toSubring.mul_mem | apply O.toSubring.sub_mem | apply O.toSubring.add_mem |
    apply O.toSubring.neg_mem | apply O.toSubring.pow_mem

theorem algebra (x e d y D M : K) :
    144*cone x e d+rest x e d y =
    facm x e d y*full x e d y +
    (facx x e d y*(2*x+y)+faceE x e d y*((2-(e-d)/4)*e)
      +facd x e d y*((2-(e-d)/4)*e-4*M)-4*facy x e d y*D) +
    facd x e d y*(eqM2g (x-2) ((e-d)/4) e M) +
    facy x e d y*(eqQ2g (x-2) ((e-d)/4) e (y+2*x) (D+2*(y+2*x))) := by
  unfold cone rest facm facx faceE facd facy full eqM2g eqQ2g
  ring

end QSR.Integration.Ord.AxisField.Lower.OriginAG
