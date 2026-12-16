import ClockGb
import ReadPGb
import ReadHGb
import PhysZ
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ShearGb
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack Time0s EndW0r TraceGa FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 60000000
set_option maxRecDepth 80000
attribute [local instance] czW1f

theorem algebra {F : Type} [Field F] [CharZero F] {R b : F} (pr : PosIW1i R)
    (face : let z := b+1
            let a := R+1+2*0
            z^2*(3*b*z-2*b^2+10*b*a+2*b*0+4*(a+R)*a+4*a^2-8*a*0)=0)
    (faceH : 6*b*(b+1)^3*(13*R+18*1+26*0)=0) : b= -1 := by
  obtain ⟨u,hu,rfl⟩ := pr
  have nb : b≠0 := by
    rintro rfl
    have p : (4*(u+1)*(3*u+2):ℚ)≠0 := by positivity
    have eq : ((4*(u+1)*(3*u+2):ℚ): F)≠0 := Rat.cast_ne_zero.mpr p
    push_cast at eq
    apply eq
    dsimp only at face
    linear_combination face
  have p : (13*u+18:ℚ)≠0 := by positivity
  have eq : ((13*u+18:ℚ): F)≠0 := Rat.cast_ne_zero.mpr p
  push_cast at eq
  by_contra bad
  have z : b+1≠0 := fun e => bad (eq_neg_of_add_eq_zero_left e)
  apply (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (6:F)≠0) nb) (pow_ne_zero 3 z)) eq)
  linear_combination faceH

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {e : K} {R b κ : ResidueField O}

theorem normalize (r : Remaining) (rows : FieldRows h r) (g : Local h O e R b κ) :
    R=1 ∧ b= -1 := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  have h0 := g.toInputsGb
  have eq := algebra g.pos (readPGb r rows h0) (readHGb r rows h0)
  have low : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mw := low (first_coords h).2.1
  have dif := g.still _ (mul_mem g.me mw) (as_member g.hw)
  have step := (g.de.add g.slope).mul g.hw
  have nw : W h ≠ 0 := fun z => g.out (z.symm ▸ O.zero_mem)
  rw [show (δ e+e*δ (W h)/W h)*(e*W h)=e*δ (e*W h) by
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul];field_simp;ring] at step
  have rel := step.unique dif
  rw [eq] at rel
  exact ⟨by linear_combination rel,eq⟩

theorem unit_clock {n : ℕ} {g : Fin n → K}
    (gen : intrinsic h = IntermediateField.adjoin ℂ (Set.range g))
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1)
    (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O)
    (out : mass h ∉ O) (ik : Reduces O (k h) κ) (nz : κ≠0) :
    Local h O (speed h) 1 (-1) κ := by
  obtain ⟨R,b,v⟩ := setup gen rank r rows co out ik nz
  obtain ⟨rfl,rfl⟩ := normalize r rows v
  exact v

theorem unit_trace (g : Local h O (speed h) 1 (-1) κ) (out : mass h∉O) :
    Reduces O (traceTerm h) (-κ^2) ∧ Reduces O (traceTerm h/mass h) 0 ∧
    Reduces O (traceTerm h-2*mass h*δ (traceTerm h)/δ (mass h)) (-κ^2) := by
  have t := (g.hk.pow 2).mul g.hw
  rw [←speed_formula,mul_neg_one] at t
  exact ⟨t,read_trace out g.te g.still t⟩

theorem fast (g : Local h O e 1 (-1) κ) : Reduces O (e^2*torque h) 0 := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  obtain ⟨_,_,_,_,_,_,_,_,_,top⟩ := dataGb g.toInputsGb
  have nk := g.hk.nonzero g.nz
  rw [V76,neg_add_cancel,mul_zero,
    show (k h)⁻¹^2*e^2*((k h)^2*S74 h)=e^2*S74 h by field_simp;ring] at top
  have ra := g.co.specialize (m.a:ℂ)
  have rz := g.co.specialize (m.lam:ℂ)
  have na : putConstant g.co (m.a:ℂ)≠0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have r₁ := (ra.mul rz).div (g.hk.pow 2) (pow_ne_zero _ g.nz)
  have r₂ := (ra.pow 2).div (g.hk.pow 4) (pow_ne_zero _ g.nz)
  have tiny := as_member (r₁.sub r₂)
  have val := ssubW1f (smulW1f (by simpa using g.te.pow 2 : Reduces O (e^2) 0) tiny) top
  have id : e^2*(realInclusion m.a*realInclusion m.lam/k h^2 - (realInclusion m.a)^2/k h^4) -
      e^2*S74 h = 2*(e^2*U h) := by
    have law := shear_law h
    change δ (W h)+realInclusion m.a*realInclusion m.b+W h^2 =
      realInclusion m.a*realInclusion m.lam/k h^2-(realInclusion m.a)^2/k h^4-2*U h at law
    rw [S74,show q68 h = realInclusion m.a*realInclusion m.b from rfl]
    linear_combination -e^2*law
  change Reduces O (e^2*(realInclusion m.a*realInclusion m.lam/k h^2 - (realInclusion m.a)^2/k h^4) -
    e^2*S74 h) 0 at val
  rw [id] at val
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using g.co.specialize (2:ℂ)
  have ans := val.div two two_ne_zero
  rw [mul_div_cancel_left₀ _ two_ne_zero,zero_div] at ans
  have endp := (ans.mul (g.hk.pow 2)).div ra na
  rw [zero_mul,zero_div] at endp
  convert endp using 1
  have a0 := ra.nonzero na
  unfold U torque
  field_simp
  ring
end QSR.Integration.Ord.AxisField.Lower.ShearGb
