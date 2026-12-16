import ZeroP2m
import ZeroH2m
import ZeroG2m
import Forcing2l
import Profile2m
import Conclusion2m
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 200000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
  {h : Ready u m} {O : ValuationSubring K} {η : K}
  {w t d X₀ Y₀ B₀ : ResidueField O}

noncomputable def Test2m (m : Mark Ω B Ψ) (r : Remaining) (O : ValuationSubring K)
    (co : ConstantsIn O) (s : ℂ) (w d : ResidueField O) : Prop :=
  let f := putConstant co
  let a := f (m.a:ℂ)
  let b := f (m.b:ℂ)
  let l := f (m.lam:ℂ)
  let j := a*(3*l-f (r.K₀:ℂ))/f s
  let L := profile2m a b l w (f (r.p₂ 0:ℂ)) (f (r.p₂ 1:ℂ)) (f (r.p₂ 2:ℂ)) (f s)
  d^2-(2*j+5*w)*d+12*j*w+12*w^2+2*L=0

theorem solve2m (co : ConstantsIn O) (r : Remaining) (s : ℂ) (g : Tangent69 h O η)
    (de : Reduces O (δ η) 0) (hw : Pair74 h O η 1 w 0) (hd : Pair74 h O η 1 d 0)
    (ht : Pair74 h O η 1 t (t*(2-0))) (nt : t≠0)
    (ns : putConstant co s≠0) (sq : s^2= -4*(m.a:ℂ)^2)
    (hh : B₀-4*Y₀=t+4*(putConstant co s/t^2)*(0^2-4)-10*w+d*(0+2))
    (good : Correct2k h O η η⁻¹ 0 t w (putConstant co s/t^2)
      (putConstant co (m.a:ℂ)*(3*putConstant co (m.lam:ℂ)-putConstant co (r.K₀:ℂ))/putConstant co s)
      X₀ Y₀ B₀ 1)
    (inp : Forcing2l h r O co s η 0 t w X₀ Y₀ B₀) : Test2m m r O co s w d := by
  letI : CharZero (ResidueField O) := co.characteristic
  have na : putConstant co (m.a:ℂ)≠0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have sq₁ : (putConstant co s)^2+4*(putConstant co (m.a:ℂ))^2=0 := by
    rw [←map_pow,sq,map_mul,map_neg,map_ofNat,map_pow]
    ring
  have x : X₀= -d-t+5*w := by linear_combination good.x/4-hh/2
  have y : Y₀=8*(putConstant co s/t^2)+d/2+t/8-5*w/2 := by linear_combination good.y/16+hh/4
  have b : B₀=16*(putConstant co s/t^2)+4*d+3*t/2-20*w := by linear_combination hh+4*y
  have ht' : Pair74 h O η 1 t (2*t) := by convert ht using 1;ring
  obtain ⟨hA,hJ⟩ := ratesAJ2k co (s:=s) r nt ht
  rw [show 2*((0:ResidueField O)-2)= -4 by norm_num] at hA
  have hv := (Pair74.cst (h:=h) (η:=η) co (m.a:ℂ)).fixed (Pair74.cst co (m.b:ℂ))
  obtain ⟨hL,hR⟩ := profile2m_spec co s m.a m.b m.lam (r.p₂ 0) (r.p₂ 1) (r.p₂ 2) hw ht' nt
  unfold Forcing2l at inp
  dsimp only at inp
  rw [x,y,b] at inp
  have p0 := zeroP2m _ (putConstant co (m.b:ℂ)) (putConstant co (m.lam:ℂ)) w _
    (putConstant co (r.K₀:ℂ)) (putConstant co (r.p₂ 0:ℂ)) (putConstant co (r.p₂ 1:ℂ)) (putConstant co (r.p₂ 2:ℂ)) _ d ns nt na sq₁
  have h0 := zeroH2m _ (putConstant co (m.b:ℂ)) (putConstant co (m.lam:ℂ)) w _
    (putConstant co (r.K₀:ℂ)) (putConstant co (r.p₂ 0:ℂ)) (putConstant co (r.p₂ 1:ℂ)) (putConstant co (r.p₂ 2:ℂ)) _ d ns nt na sq₁
  have g0 := zeroG2m _ (putConstant co (m.b:ℂ)) (putConstant co (m.lam:ℂ)) w _
    (putConstant co (r.K₀:ℂ)) (putConstant co (r.p₂ 0:ℂ)) (putConstant co (r.p₂ 1:ℂ)) (putConstant co (r.p₂ 2:ℂ)) _ d ns nt na sq₁
  dsimp only at p0 h0 g0
  rw [p0,h0,g0] at inp
  have z : putConstant co s/t=putConstant co s/t^2*t := by field_simp <;> ring
  rw [z] at inp
  exact conclude2m co g de hA ht' hw hd hJ hv hL hR inp

end QSR.Integration.Ord.AxisField.Lower
