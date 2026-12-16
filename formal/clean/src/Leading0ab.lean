import Clock0ab
import ReadP0ab
import ReadH0ab
import PhysZ
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Faint0ab
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack Time0s EndW0r TraceGa FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 60000000
set_option maxRecDepth 80000
attribute [local instance] czW1f

theorem algebra {F : Type} [Field F] [CharZero F] {R b p : F}
    (pr : PosIW1i R) (pk : PosIW1i p)
    (face :
      let z := b+(1+2*p)
      let a := R+(1+2*p)+2*(-p)
      z^2*(3*b*z-2*b^2+10*b*a+2*b*(-p)+4*(a+R)*a+4*a^2-8*a*(-p))=0)
    (faceH : 6*b*(b+(1+2*p))^3*(13*R+18*(1+2*p)+26*(-p))=0) :
    b= -(1+2*p) := by
  obtain ⟨u,hu,rfl⟩ := pr
  obtain ⟨v,hv,rfl⟩ := pk
  have nb : b≠0 := by
    rintro rfl
    have p : (4*(1+2*v)^2*(u+1)*(3*u+2+2*v):ℚ)≠0 := by positivity
    have eq : ((4*(1+2*v)^2*(u+1)*(3*u+2+2*v):ℚ): F)≠0 := Rat.cast_ne_zero.mpr p
    push_cast at eq
    apply eq
    dsimp only at face
    linear_combination face
  have p : (13*u+18+10*v:ℚ)≠0 := by positivity
  have eq : ((13*u+18+10*v:ℚ): F)≠0 := Rat.cast_ne_zero.mpr p
  push_cast at eq
  by_contra bad
  have z : b+(1+2*(v:F))≠0 := fun e => bad (eq_neg_of_add_eq_zero_left e)
  apply (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (6:F)≠0) nb) (pow_ne_zero 3 z)) eq)
  linear_combination faceH

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {e : K} {R b p : ResidueField O}

theorem normalize (r : Remaining) (rows : FieldRows h r) (g : Local h O e R b p) :
    R=1+2*p ∧ b= -(1+2*p) := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  have h0 := g.toTest
  have eq := algebra g.pos g.pk (readPGb r rows h0) (readHGb r rows h0)
  have low : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mw := low (first_coords h).2.1
  have dif := g.still _ (mul_mem g.me mw) (as_member g.hw)
  have step := (g.de.add g.slope).mul g.hw
  have nw : W h ≠ 0 := fun z => g.out (z.symm ▸ O.zero_mem)
  rw [show (δ e+e*δ (W h)/W h)*(e*W h)=e*δ (e*W h) by
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul];field_simp;ring] at step
  have rel := step.unique dif
  rw [eq] at rel
  obtain ⟨v,hv,hp⟩ := g.pk
  have nz : ((1+2*v:ℚ):ResidueField O)≠0 :=
    Rat.cast_ne_zero.mpr (by positivity)
  push_cast at nz
  rw [←hp] at nz
  have z := (mul_eq_zero.mp rel).resolve_right (neg_ne_zero.mpr nz)
  exact ⟨by linear_combination -z,eq⟩

theorem weak_clock {n : ℕ} {g : Fin n → K}
    (gen : intrinsic h = IntermediateField.adjoin ℂ (Set.range g))
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1)
    (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O)
    (out : mass h ∉ O) (ik : Reduces O (k h) 0) :
    ∃ p, Local h O (speed h) (1+2*p) (-(1+2*p)) p := by
  obtain ⟨R,b,p,v⟩ := setup gen rank r rows co out ik
  obtain ⟨rfl,rfl⟩ := normalize r rows v
  exact ⟨p,v⟩

theorem velocity_pole (g : Local h O e R b p) : δ (k h^2) ∉ O := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  obtain ⟨v,hv,hp⟩ := g.pk
  have nz : p≠0 := hp.symm ▸ Rat.cast_ne_zero.mpr hv.ne'
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  intro iu
  have sm := smulW1f g.se iu
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using g.co.specialize (2:ℂ)
  have z := two.mul g.hx
  rw [show e*(k h)⁻¹^2*δ (k h^2)=2*(e*X h) by
    rw [Derivation.leibniz_pow,nsmul_eq_mul,smul_eq_mul,Nat.cast_ofNat,show 2-1=1 by decide,pow_one,X]
    field_simp
    ring] at sm
  exact (mul_ne_zero two_ne_zero (neg_ne_zero.mpr nz)) (z.unique sm)

end QSR.Integration.Ord.AxisField.Lower.Faint0ab
