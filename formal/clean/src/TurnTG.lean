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
namespace CommonTG
open FaceZ





open Time0s Time0t EndW0r CommonTF CommonTB
variable {s z x E : K} {d y u0 : ResidueField O}


variable {i : ℂ}

noncomputable def center (h : Ready u m) (r : Remaining) (i : ℂ) (j : ℕ) : K :=
  if j=17 then tilt h i else
  if 22≤j ∧ j≤25 then δ^[j-22] (shift h i) else
  if j=30 then turn i else if j=31 then realInclusion m.lam / 2 else old h r j

noncomputable def rr1 : Expr68 :=
  .add (.add (.neg (.mul (.atom 2) (.atom 3)))
    (.neg (.mul (.mul (.mul (.lit 2) (.atom 2)) (.atom 22)) (.pow (.atom 1) 2))))
    (.neg (.pow (.atom 17) 2))

noncomputable def rr2 : Expr68 :=
  .add (.neg (.mul (.mul (.mul (.lit 2) (.atom 2))
    (.add (.atom 23) (.neg (.mul (.mul (.lit 2) (.atom 18)) (.atom 22))))) (.pow (.atom 1) 2)))
    (.neg (.mul (.mul (.lit 2) (.atom 17)) rr1))

noncomputable def rr3 : Expr68 :=
  .add (.add (.neg (.mul (.mul (.mul (.lit 2) (.atom 2))
    (.add (.add (.add (.atom 24) (.neg (.mul (.mul (.lit 2) (.atom 19)) (.atom 22))))
      (.neg (.mul (.mul (.lit 4) (.atom 18)) (.atom 23))))
      (.mul (.mul (.lit 4) (.pow (.atom 18) 2)) (.atom 22)))) (.pow (.atom 1) 2)))
    (.neg (.mul (.lit 2) (.pow rr1 2)))) (.neg (.mul (.mul (.lit 2) (.atom 17)) rr2))

noncomputable def rotate (j : ℕ) : Expr68 :=
  if j=4 then .mul (.lit 2) (.atom 31) else
  if j=17 then .add (.atom 17) (.neg (.mul (.mul (.atom 30) (.atom 2)) (.pow (.atom 1) 2))) else
  if j=22 then .add (.add (.atom j) (.mul (.atom 30) (.add (.atom 17) (.neg (.atom 18))))) (.atom 31) else
  if j=23 then .add (.atom j) (.mul (.atom 30) (.add rr1 (.neg (.atom 19)))) else
  if j=24 then .add (.atom j) (.mul (.atom 30) (.add rr2 (.neg (.atom 20)))) else
  if j=25 then .add (.atom j) (.mul (.atom 30) (.add rr3 (.neg (.atom 21)))) else
  if 26≤j then .lit 0 else .atom j

noncomputable def conn (p q t : Expr68) :=
  equal68 rotate p (.add q (.mul (.add (.pow (.atom 30) 2) (.lit 1)) t))

theorem dinv (h : Ready u m) : δ (((k h)⁻¹)^2) = -2*X h*((k h)⁻¹)^2 := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have dk : δ (k h)=X h*k h := (div_mul_cancel₀ _ nk).symm
  rw [pow_two,Derivation.leibniz,smul_eq_mul,Derivation.leibniz_inv,smul_eq_mul,dk]
  field_simp
  <;> ring

theorem ric1 (h : Ready u m) (r : Remaining) (hi : i^2= -1) :
    rr1.read (center h r i) = δ (tilt h i) := by
  change -(q68 h)+ -((↑(2:ℕ):K)*realInclusion m.a*shift h i*((k h)⁻¹)^2)+
    -(tilt h i)^2=_
  rw [Nat.cast_ofNat]
  linear_combination -CommonTB.law h hi

theorem ric2 (h : Ready u m) (r : Remaining) (hi : i^2= -1) :
    rr2.read (center h r i) = δ (δ (tilt h i)) := by
  have t := congrArg δ (CommonTB.law h hi)
  have da : δ (realInclusion m.a)=0 := δ.map_algebraMap _
  have z : δ (q68 h)=0 := by
    unfold q68
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.map_algebraMap,
      Derivation.map_algebraMap,mul_zero,mul_zero,zero_add]
  have dt : δ 2=0 := nat_d67 δ 2
  rw [map_add,map_sub,map_neg,z,Derivation.leibniz_pow,nsmul_eq_mul,smul_eq_mul,
    Nat.cast_ofNat,pow_one,Derivation.leibniz,smul_eq_mul,smul_eq_mul,dinv,
    Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul,dt,da] at t
  change -((↑(2:ℕ):K)*realInclusion m.a*(δ (shift h i)+
    -((↑(2:ℕ):K)*X h*shift h i))*((k h)⁻¹)^2)+
    -((↑(2:ℕ):K)*tilt h i*rr1.read (center h r i))=_
  rw [Nat.cast_ofNat,ric1 h r hi]
  linear_combination -t

theorem ric3 (h : Ready u m) (r : Remaining) (hi : i^2= -1) :
    rr3.read (center h r i) = δ (δ (δ (tilt h i))) := by
  have t := ric2 h r hi
  change -((↑(2:ℕ):K)*realInclusion m.a*(δ (shift h i)+
    -((↑(2:ℕ):K)*X h*shift h i))*((k h)⁻¹)^2)+
    -((↑(2:ℕ):K)*tilt h i*rr1.read (center h r i))=_ at t
  rw [Nat.cast_ofNat,ric1 h r hi] at t
  have q := congrArg δ t
  have da : δ (realInclusion m.a)=0 := δ.map_algebraMap _
  have dt : δ 2=0 := nat_d67 δ 2
  simp only [map_add,map_neg,Derivation.leibniz,smul_eq_mul,dinv,dt,da] at q
  change -((↑(2:ℕ):K)*realInclusion m.a*(δ (δ (shift h i))+
    -((↑(2:ℕ):K)*δ (X h)*shift h i)+ -((↑(4:ℕ):K)*X h*δ (shift h i))+
    (↑(4:ℕ):K)*(X h)^2*shift h i)*((k h)⁻¹)^2)+
    -((↑(2:ℕ):K)*(rr1.read (center h r i))^2)+
    -((↑(2:ℕ):K)*tilt h i*rr2.read (center h r i))=_
  rw [Nat.cast_ofNat,Nat.cast_ofNat,ric1 h r hi,ric2 h r hi]
  linear_combination q

open Time0s Time0t EndW0r CommonTF CommonTB
variable {s z x E : K} {d y u0 : ResidueField O}


variable {i : ℂ}

theorem align (h : Ready u m) (r : Remaining) (hi : i^2= -1) (j : ℕ) :
    (rotate j).read (center h r i)=old h r j := by
  have z : δ (turn i)=0 := δ.map_algebraMap _
  have c : δ (realInclusion m.lam/2)=0 := by
    simpa only [map_div₀,map_ofNat,realInclusion] using δ.map_algebraMap ((m.lam:ℂ)/2)
  have f : δ (shift h i)=δ (torque h)-turn i*(δ (tilt h i)-δ (X h)) := by
    rw [CommonTB.shift,map_sub,c,map_sub,Derivation.leibniz,smul_eq_mul,smul_eq_mul,z,map_sub]
    ring
  have t := congrArg δ f
  rw [map_sub,Derivation.leibniz,smul_eq_mul,smul_eq_mul,z,map_sub,mul_zero,add_zero] at t
  have u := congrArg δ t
  rw [map_sub,Derivation.leibniz,smul_eq_mul,smul_eq_mul,z,map_sub,mul_zero,add_zero] at u
  by_cases l : j≤25
  · interval_cases j <;> first | rfl | skip
    · change (↑(2:ℕ):K)*(realInclusion m.lam/2) = realInclusion m.lam
      rw [Nat.cast_ofNat]
      ring
    · change tilt h i+ -(turn i*realInclusion m.a*((k h)⁻¹)^2)=W h
      unfold CommonTB.tilt
      ring
    · change shift h i+turn i*(tilt h i+ -(X h))+realInclusion m.lam/2 = torque h
      unfold CommonTB.shift
      ring
    · change δ (shift h i)+turn i*(rr1.read (center h r i)+ -δ (X h))=δ (torque h)
      rw [ric1 h r hi,f]
      ring
    · change δ (δ (shift h i))+turn i*(rr2.read (center h r i)+ -δ (δ (X h)))=δ (δ (torque h))
      rw [ric2 h r hi,t]
      ring
    · change δ (δ (δ (shift h i)))+turn i*(rr3.read (center h r i)+ -δ (δ (δ (X h))))=
        δ (δ (δ (torque h)))
      rw [ric3 h r hi,u]
      ring
  unfold old entry rotate
  split_ifs <;> first | rfl | omega

theorem centered (r : Remaining) (hi : i^2= -1) {p q t : Expr68}
    (val : p.read (old h r)=0) (ok : conn p q t=true) :
    q.read (center h r i)=0 := by
  have v := expr_equal68 (center h r i) rotate p
    (.add q (.mul (.add (.pow (.atom 30) 2) (.lit 1)) t)) ok
  rw [show (fun j => (rotate j).read (center h r i))=old h r from funext (align h r hi),val] at v
  change 0=q.read (center h r i)+((turn i)^2+(↑(1:ℕ):K))*t.read (center h r i) at v
  have s : (turn i)^2= -1 := CommonTB.root (algebraMap ℂ K) hi
  rwa [Nat.cast_one,s,neg_add_cancel,zero_mul,add_zero,eq_comm] at v

end CommonTG
end QSR.Integration.Ord.AxisField.Lower
