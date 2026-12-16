import Conclusion2o
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1800000000
set_option maxRecDepth 200000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
  {h : Ready u m} {O : ValuationSubring K} {η : K}
  {p w t d X₀ Y₀ B₀ : ResidueField O}

noncomputable def Test2o (h : Ready u m) (r : Remaining) (O : ValuationSubring K)
    (co : ConstantsIn O) (s : ℂ) (η : K) (p t w d : ResidueField O) : Prop :=
  let f := putConstant co
  let a := f (m.a:ℂ)
  let b := f (m.b:ℂ)
  let l := f (m.lam:ℂ)
  let j := a*(3*l-f (r.K₀:ℂ))/f s
  let L := profile2m a b l w (f (r.p₂ 0:ℂ)) (f (r.p₂ 1:ℂ)) (f (r.p₂ 2:ℂ)) (f s)
  let A := f s/t^2
  let R := profileB2m a b l w (f (r.p₂ 0:ℂ)) (f (r.p₂ 1:ℂ)) (f (r.p₂ 2:ℂ)) (f s)/t
  let Z := fixedZ2n a l d j w (f s)
  Reduces O (η⁻¹*η⁻¹*first2o h r s η) (numO2n p A t w d j (a*b) L R Z/(8*(p+2))) ∧
  Reduces O (η⁻¹*η⁻¹*second2o h r s η) (numS2n p A t w d j (a*b) L R Z/(8*(p+2)))

theorem solve2o (co : ConstantsIn O) (r : Remaining) (s : ℂ) (g : Tangent69 h O η)
    (de : Reduces O (δ η) (-p)) (np : p+2≠0)
    (hp : Pair74 h O η 1 p (-p*(p+2))) (hw : Pair74 h O η 1 w 0) (hd : Pair74 h O η 1 d 0)
    (ht : Pair74 h O η 1 t (t*(2-p))) (nt : t≠0)
    (ns : putConstant co s≠0) (sq : s^2= -4*(m.a:ℂ)^2)
    (hh : B₀-4*Y₀=t+4*(putConstant co s/t^2)*(p^2-4)-10*w+d*(p+2))
    (good : Correct2k h O η η⁻¹ p t w (putConstant co s/t^2)
      (putConstant co (m.a:ℂ)*(3*putConstant co (m.lam:ℂ)-putConstant co (r.K₀:ℂ))/putConstant co s)
      X₀ Y₀ B₀ 1)
    (inp : Forcing2o h r O co s η p t w X₀ Y₀ B₀) : Test2o h r O co s η p t w d := by
  letI : CharZero (ResidueField O) := co.characteristic
  have na : putConstant co (m.a:ℂ)≠0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have sq₁ : (putConstant co s)^2+4*(putConstant co (m.a:ℂ))^2=0 := by
    rw [←map_pow,sq,map_mul,map_neg,map_ofNat,map_pow]
    ring
  let A := putConstant co s/t^2
  let j := putConstant co (m.a:ℂ)*(3*putConstant co (m.lam:ℂ)-putConstant co (r.K₀:ℂ))/putConstant co s
  have x : X₀=centerX2n p A t w d j := by
    unfold centerX2n
    linear_combination good.x/4+(p-2)*hh/4
  have y : Y₀=centerY2n p A t w d j := by
    apply mul_left_cancel₀ np
    unfold centerY2n A j
    linear_combination good.y/8+(p+1)*hh/2
  have b : B₀=centerB2n p A t w d j := by
    unfold centerB2n A j
    unfold centerY2n A j at y
    linear_combination hh+4*y
  obtain ⟨hA,hJ⟩ := ratesAJ2k co (s:=s) r nt ht
  have hZ := profileZ2n_spec co s m.a m.lam hd hJ hw
  have hv := (Pair74.cst (h:=h) (η:=η) co (m.a:ℂ)).fixed (Pair74.cst co (m.b:ℂ))
  obtain ⟨hL,hR⟩ := profile2n_spec co s m.a m.b m.lam (r.p₂ 0) (r.p₂ 1) (r.p₂ 2) hw ht nt
  unfold Forcing2o at inp
  dsimp only at inp
  rw [x,y,b] at inp
  have p0 := zeroP2n _ (putConstant co (m.b:ℂ)) (putConstant co (m.lam:ℂ)) w _
    (putConstant co (r.K₀:ℂ)) (putConstant co (r.p₂ 0:ℂ)) (putConstant co (r.p₂ 1:ℂ)) (putConstant co (r.p₂ 2:ℂ)) _ d p ns nt na sq₁ np
  have h0 := zeroH2n _ (putConstant co (m.b:ℂ)) (putConstant co (m.lam:ℂ)) w _
    (putConstant co (r.K₀:ℂ)) (putConstant co (r.p₂ 0:ℂ)) (putConstant co (r.p₂ 1:ℂ)) (putConstant co (r.p₂ 2:ℂ)) _ d p ns nt na sq₁ np
  have g0 := zeroG2n _ (putConstant co (m.b:ℂ)) (putConstant co (m.lam:ℂ)) w _
    (putConstant co (r.K₀:ℂ)) (putConstant co (r.p₂ 0:ℂ)) (putConstant co (r.p₂ 1:ℂ)) (putConstant co (r.p₂ 2:ℂ)) _ d p ns nt na sq₁ np
  dsimp only at p0 h0 g0
  rw [p0,h0,g0] at inp
  have z : putConstant co s/t=putConstant co s/t^2*t := by field_simp <;> ring
  rw [z] at inp
  exact conclude2o co g de np hp hA ht hw hd hJ hv hL hR hZ inp


end QSR.Integration.Ord.AxisField.Lower
