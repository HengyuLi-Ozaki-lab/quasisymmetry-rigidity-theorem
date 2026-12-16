import MappingTF
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTF
open FaceZ





open Time0s Time0t EndW0r CommonTB
variable {w x t : ℂ} {r : Remaining}


theorem scales {p q : Expr68} {n : ℕ} (r : Remaining) (E : K) (ok : scaleCheck p q n=true) :
    q.read (fun j => (scale j).read (flat h r E)) = E^n*p.read (old h r) := by
  let σ : ℕ → K := fun j => if j < 4 then 1 else flat h r E (j-4)
  have nz : Pack.basis σ ≠ 0 := by change (1:K)*1 ≠ 0; simp
  have val (j : ℕ) : Pack.Correct σ (flat h r E j) (ref68 j) := by
    have e : σ (4+j) = flat h r E j := by simp [σ]
    rw [← e]
    exact Pack.Correct.atom σ (4+j)
  have orig (j : ℕ) : Pack.Correct σ (old h r j) ((initial j).code ref68) := by
    have a := (initial j).code_spec val
    by_cases eq : j=26
    · subst j
      exact a
    rw [initial,if_neg eq] at a ⊢
    change Pack.Correct σ (flat h r E j) _ at a
    rw [flat,if_neg eq] at a
    exact a
  have left := q.code_spec (fun j => (scale j).code_spec val)
  have right := ((val 26).power n).mul (p.code_spec orig)
  exact add_neg_eq_zero.mp (Pack.zero_spec (left.plus right.neg) nz ok)

theorem raw_read (p : Expr68) (r : Remaining) :
    readW0q h r (p.term entry) = p.read (old h r) := by
  induction p with
  | lit | atom => rfl
  | neg _ z => exact congrArg Neg.neg z
  | add _ _ s t => exact congrArg₂ (·+·) s t
  | mul _ _ s t => exact congrArg₂ (·*·) s t
  | pow _ n z => exact congrArg (fun v => v^n) z

theorem align (r : Remaining) {i : ℂ} (ne : tilt h i≠0) (j : ℕ) :
    (scale j).read (flat h r (eps h i))=(shifted j).read (inputs h r i) := by
  have one : eps h i*tilt h i=1 := inv_mul_cancel₀ ne
  by_cases jh : j≤28
  · interval_cases j <;> first | rfl | skip
    · change eps h i*W h = (↑(1:ℕ):K) + -(turn i*realInclusion m.a*eps h i*(k h)⁻¹^2)
      rw [Nat.cast_one]
      unfold CommonTB.tilt at one
      linear_combination one
    · change eps h i^1*torque h=turn i*((↑(1:ℕ):K)+ -(normX h (eps h i) 0))+
        eps h i*(shift h i+realInclusion m.lam/2)
      rw [Nat.cast_one]
      unfold normX CommonTB.shift
      simp only [Function.iterate_zero_apply,pow_one]
      linear_combination turn i*one
    · change eps h i^2*δ (torque h)=turn i*(-(↑(1:ℕ):K)+ -(normX h (eps h i) 1))+
        eps h i*(eps h i*sh1 h i)
      rw [Nat.cast_one]
      unfold normX CommonTB.sh1
      simp only [Function.iterate_one]
      linear_combination -turn i*(eps h i*tilt h i+1)*one
    · change eps h i^3*δ (δ (torque h))=turn i*((↑(2:ℕ):K)+ -(normX h (eps h i) 2))+
        eps h i*(eps h i^2*sh2 h i)
      rw [Nat.cast_ofNat]
      unfold normX CommonTB.sh2
      change eps h i^3*δ (δ (torque h))=turn i*(2+ -(eps h i^3*δ (δ (X h))))+
        eps h i*(eps h i^2*(δ (δ (torque h))-turn i*(2*(tilt h i)^3-δ (δ (X h)))))
      linear_combination 2*turn i*((eps h i*tilt h i)^2+eps h i*tilt h i+1)*one
    · change eps h i^4*δ (δ (δ (torque h)))=turn i*(-(↑(6:ℕ):K)+ -(normX h (eps h i) 3))+
        eps h i*(eps h i^3*sh3 h i)
      rw [Nat.cast_ofNat]
      unfold normX CommonTB.sh3
      change eps h i^4*δ (δ (δ (torque h)))=turn i*(-6+ -(eps h i^4*δ (δ (δ (X h)))))+
        eps h i*(eps h i^3*(δ (δ (δ (torque h)))-turn i*(-6*(tilt h i)^4-δ (δ (δ (X h))))))
      linear_combination -6*turn i*((eps h i*tilt h i)^3+(eps h i*tilt h i)^2+eps h i*tilt h i+1)*one
  unfold scale shifted
  split_ifs <;> first | rfl | omega

open Time0s Time0t EndW0r CommonTB
variable {w x t : ℂ} {r : Remaining}


theorem from_checked (r : Remaining) {i : ℂ} (hi : i^2= -1) (ne : tilt h i≠0)
    {n : ℕ} {p q v z : Expr68} {c : PackT.Data}
    (val : PackT.Correct (symbolW0q h r) 0 c) (ok : connects p c=true)
    (ok1 : scaleCheck p q n=true) (ok2 : offsetCheck q v z=true) :
    v.read (inputs h r i)=0 := by
  have orig := (runCode_spec h r (p.term entry)).plus val.neg
  have a := PackT.zero_spec orig (PackT.basis_ne h r) ok
  rw [neg_zero,add_zero,raw_read] at a
  have b := scales (h:=h) r (eps h i) ok1
  rw [a,mul_zero] at b
  have change_vars : (fun j => (scale j).read (flat h r (eps h i)))=
      fun j => (shifted j).read (inputs h r i) := funext (align r ne)
  rw [change_vars] at b
  have e := expr_equal68 (inputs h r i) shifted q
    (.add (.mul (.atom 26) v) (.mul (.add (.pow (.atom 29) 2) (.lit 1)) z)) ok2
  rw [b] at e
  change 0 = eps h i*v.read (inputs h r i)+((turn i)^2+(↑(1:ℕ):K))*z.read (inputs h r i) at e
  have ix : (turn i)^2= -1 := CommonTB.root (algebraMap ℂ K) hi
  rw [Nat.cast_one,ix,neg_add_cancel,zero_mul,add_zero] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (inv_ne_zero ne)

end CommonTF
end QSR.Integration.Ord.AxisField.Lower
