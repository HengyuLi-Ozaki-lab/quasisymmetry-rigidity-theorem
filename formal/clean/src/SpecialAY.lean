import ArgAW
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.RealAY
open QSR.Target QSR.LocalJet Third IsLocalRing Fast First2x First2z Force2aa CubicI ShiftedAH MixedAK
open PackT PackT.U2 PackT.U2.GenI
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 650000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M ξ : ResidueField O} {s : ℂ}
open TestAL RawAP JointAR StationAV ChainAW

variable {Z T W R L : K} {l : ResidueField O}

theorem factors (co : ConstantsIn O) (hn : n≠0) (rz : Reduces O Z n)
    (rt : Reduces O T t) (rw : Reduces O W w) (rr : Reduces O R ξ) (rl : Reduces O L l) :
    Reduces O (force Z T W R L) (force n t w ξ l) ∧
    Reduces O (factorK Z T W R L) (factorK n t w ξ l) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have m := CubicI.num O
  have u : Reduces O 1 1 := Reduces.one O
  have d2 : Reduces O 2 2 := by simpa using m 2
  have d4 : Reduces O 4 4 := by simpa using m 4
  have d9 : Reduces O 9 9 := by simpa using m 9
  have d10 : Reduces O 10 10 := by simpa using m 10
  have d16 : Reduces O 16 16 := by simpa using m 16
  have d19 : Reduces O 19 19 := by simpa using m 19
  have d41 : Reduces O 41 41 := by simpa using m 41
  have d152 : Reduces O 152 152 := by simpa using m 152
  have key := (d19.mul (((((d4.mul (rz.pow 2)).mul rr).add
    ((d16.mul rz).mul rl)).sub ((u.add (d2.div rz hn)).mul rt)).add
    (d10.mul rw))).sub ((d16.mul rz).mul rw)
  have f : Reduces O (force Z T W R L) (force n t w ξ l) :=
    (rt.mul (((d41.sub (d16.mul rz)).mul key).sub
      (((d9.mul rz).mul (rz.add u)).mul rw))).div (d152.mul (rz.pow 3))
        (mul_ne_zero (by norm_num) (pow_ne_zero _ hn))
  exact ⟨f,(d2.mul f).add ((rt.mul ((d16.mul key).add ((d9.mul rz).mul rw))).div
    (d152.mul (rz.pow 2)) (mul_ne_zero (by norm_num) (pow_ne_zero _ hn)))⟩

theorem specialValues {F : Type} [_root_.Field F] [CharZero F] {t w ξ l : F}
    (eq : 16*ξ=2*t-8*w-32*l) :
    force 2 t w ξ l=0 ∧ factorK 2 t w ξ l=3*t*w/16 := by
  have key : 19*(4*(2:F)^2*ξ+16*2*l-(1+2/2)*t+10*w)-16*2*w=6*w := by
    linear_combination 19*eq
  unfold factorK force
  rw [key]
  constructor <;> ring

theorem special (co : ConstantsIn O) (rz : Reduces O Z n)
    (rt : Reduces O T t) (rw : Reduces O W w) (rr : Reduces O R ξ)
    (rl : Reduces O L l) (hn : n=2) (eq : 16*ξ=2*t-8*w-32*l) :
    Reduces O (force Z T W R L) 0 ∧ Reduces O (factorK Z T W R L) (3*t*w/16) := by
  letI : CharZero (ResidueField O) := co.characteristic
  subst n
  obtain ⟨h₁,h₂⟩ := factors co (by norm_num) rz rt rw rr rl
  obtain ⟨e₁,e₂⟩ := specialValues eq
  rw [e₁] at h₁
  rw [e₂] at h₂
  exact ⟨h₁,h₂⟩

end QSR.Integration.Ord.AxisField.Lower.RealAY
