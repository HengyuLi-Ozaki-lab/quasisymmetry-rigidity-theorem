import MoveI
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ChangeI
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 45000000
set_option maxRecDepth 110000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

def Mstep (h : Ready u m) (s : ℂ) :=
  (centreN h s - First2x.centre h s)/First2x.amp h s

def Dstep (h : Ready u m) (s : ℂ) :=
  (shiftN h s - First2x.shift h s)/First2x.amp h s

/-- The limits are computed on the same residue field without differentiating
    a formal series. In particular n need not be stationary. -/
theorem changes (g : Tangent69 h O (X h)⁻¹) (face : FaceW2 h O co v t p c q e)
    (data : Null2g h O co s v t p q Q n b M) (hp : p= -2) (bn : b=4*n) :
    let I := putConstant co (-s/2)
    Reduces O (1+rel h s) 1 ∧ First2x.amp h s≠0 ∧
    ampN h s = First2x.amp h s*(1+rel h s) ∧
    Reduces O (Mstep h s) (-(n+4)*(8*I*n^2/t^3)) ∧
    Reduces O (Dstep h s) (128*I*n^2/t^3) := by
  intro I
  letI : CharZero (ResidueField O) := co.characteristic
  have hx : (X h)⁻¹ * X h = 1 := inv_mul_cancel₀ (fun e => g.ne (by rw [e,inv_zero]))
  have rs := co.specialize s
  have ns : putConstant co s ≠ 0 := by
    rw [data.sign]
    exact mul_ne_zero (by norm_num) (mul_ne_zero face.nt face.nv)
  have nz := rs.nonzero ns
  have na : First2x.amp h s ≠ 0 := div_ne_zero (mul_ne_zero g.ne data.nonzero) nz
  have sa : Reduces O (First2x.amp h s) 0 := by
    simpa only [zero_div] using data.small.div rs ns
  have four : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have bf := data.factor
  rw [bn] at bf
  have pi : Reduces O (rel h s/First2x.amp h s) (8*I*n^2/t^3) := by
    rw [ratio h s nz data.nonzero g.ne]
    have cc := ((rs.neg.div four (by norm_num)).mul (bf.pow 2)).div (face.speed.pow 3)
      (pow_ne_zero _ face.nt)
    convert cc using 1
    unfold I
    rw [map_div₀,map_neg,map_ofNat]
    ring
  have rr := pi.mul sa
  rw [div_mul_cancel₀ _ na,mul_zero] at rr
  have ru := (Reduces.one O).add rr
  rw [add_zero] at ru
  have nu := ru.nonzero one_ne_zero
  have pc := face.curvature
  rw [hp] at pc
  have mc : Reduces O (First2x.centre h s) n := data.rate
  have mstep : Reduces O (Mstep h s) (-(n+4)*(8*I*n^2/t^3)) := by
    unfold Mstep
    rw [change_centre h s hx nz data.nonzero nu]
    convert (pi.mul ((pc.sub mc).sub two)).div ru one_ne_zero using 1
    · unfold First2z.P; ring
    · ring
  refine ⟨ru,na,?_,mstep,?_⟩
  · unfold ampN First2x.amp
    rw [factor h s nz data.nonzero]
    ring
  unfold Dstep
  rw [change_shift h s nz data.nonzero nu]
  convert ((bf.neg.mul pi).div ru one_ne_zero).sub (four.mul mstep) using 1
  · unfold Mstep; ring
  · ring

end QSR.Integration.Ord.AxisField.Lower.ChangeI
