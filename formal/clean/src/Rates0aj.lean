import Law0aj
import Eval0aj
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Double0aj
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Triple0ac ShearGd Cone0ag Fiber0ah
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 260000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {s t z e i : K} {ν : ℚ} {ι : ResidueField O}


noncomputable def admitted (j : ℕ) : Bool := decide
  (j=0 ∨ (2≤j ∧ j≤16) ∨ j=41 ∨ (42≤j ∧ j<47) ∨ (52≤j ∧ j<57))
noncomputable def inside (j : ℕ) : Bool := decide
  (j=1 ∨ (2≤j ∧ j≤16) ∨ j=41 ∨ (42≤j ∧ j<47) ∨ (52≤j ∧ j<57))

noncomputable def site (j : ℕ) : ShearGd.Dual :=
  if j=1 then ⟨.atom 41,runCode (.neg (.mul (.lit 2) (.div (.atom 2) (.pow (.atom 0) 2))))⟩
    else Dual.lift (.atom j)

theorem site_valid (h : Ready u m) (r : Remaining) (i : K) (j : ℕ) (hj : inside j=true) :
    Dual.Valid (aux h r i) i (tag h r i j) (site j) := by
  by_cases h1 : j=1
  · subst j
    let u : Term55 := .neg (.mul (.lit 2) (.div (.atom 2) (.pow (.atom 0) 2)))
    refine ⟨ShearGd.Z h i,pval (aux h r i) u,Correct.atom (aux h r i) 41,
      pval_spec _ (aux_ne h r i) u,?_⟩
    change Z₂ h i=ShearGd.Z h i+i*(-(((2:ℕ):K)*A h))
    rw [Nat.cast_ofNat]
    unfold Z₂;ring
  have h0 : j≠0 := by intro v;subst j;contradiction
  rw [site,if_neg h1,show tag h r i j=aux h r i j by rw [aux,if_neg h0]]
  exact Dual.real i (Correct.atom _ _)

noncomputable def A0 : Term55 := (.add (.add (.add (.div (.atom 1) (.lit 2)) (.div (.atom 52) (.lit 2))) (.div (.atom 41) (.lit 2))) (.div (.atom 42) (.lit 2)))

theorem adm0 : legal inside A0=true := by decide +kernel

theorem rate0 (rot : Rotation h i) :
    δ^[0] (X h) = (((((Z₂ h i)/((2:ℕ):K))+((N h i)/((2:ℕ):K)))+((ShearGd.Z h i)/((2:ℕ):K)))+((P h i)/((2:ℕ):K))) := by
  rw [Function.iterate_zero_apply,lawX h i]
  norm_num
  ring

noncomputable def A1 : Term55 := (.add (.sub (.add (.sub (.add (.add (.mul (.neg (.atom 2)) (.atom 3)) (.div (.atom 43) (.lit 2))) (.div (.atom 53) (.lit 2))) (.div (.pow (.atom 1) 2) (.lit 2))) (.div (.mul (.atom 52) (.sub (.atom 1) (.atom 41))) (.lit 2))) (.div (.pow (.atom 41) 2) (.lit 2))) (.div (.mul (.atom 42) (.add (.neg (.atom 1)) (.atom 41))) (.lit 2)))

theorem adm1 : legal inside A1=true := by decide +kernel

theorem rate1 (rot : Rotation h i) :
    δ^[1] (X h) = ((((((((-(realInclusion m.a))*(realInclusion m.b))+((δ (P h i))/((2:ℕ):K)))+((δ (N h i))/((2:ℕ):K)))-(((Z₂ h i)^2)/((2:ℕ):K)))+(((N h i)*((Z₂ h i)-(ShearGd.Z h i)))/((2:ℕ):K)))-(((ShearGd.Z h i)^2)/((2:ℕ):K)))+(((P h i)*((-(Z₂ h i))+(ShearGd.Z h i)))/((2:ℕ):K))) := by
  rw [show δ^[1] (X h)=δ (δ^[0] (X h)) from rfl,rate0 rot]
  simp only [div_eq_mul_inv,map_add,map_sub,map_neg,Derivation.map_natCast,Derivation.leibniz,
    Derivation.leibniz_pow,Derivation.leibniz_inv,smul_eq_mul,nsmul_eq_mul,lawW rot,lawZ rot,
    show δ (realInclusion m.a)=0 from Derivation.map_algebraMap _ _,
    show δ (realInclusion m.b)=0 from Derivation.map_algebraMap _ _]
  rw [show q68 h=realInclusion m.a*realInclusion m.b from rfl]
  push_cast
  ring

noncomputable def A2 : Term55 := (.add (.add (.add (.add (.add (.add (.add (.div (.mul (.atom 43) (.add (.neg (.atom 1)) (.atom 41))) (.lit 2)) (.div (.atom 44) (.lit 2))) (.div (.mul (.atom 53) (.sub (.atom 1) (.atom 41))) (.lit 2))) (.div (.atom 54) (.lit 2))) (.div (.mul (.atom 1) (.add (.mul (.mul (.lit 2) (.atom 2)) (.atom 3)) (.mul (.lit 2) (.pow (.atom 1) 2)))) (.lit 2))) (.div (.mul (.atom 52) (.add (.add (.mul (.atom 1) (.sub (.neg (.atom 1)) (.mul (.lit 2) (.atom 41)))) (.mul (.atom 52) (.add (.neg (.atom 1)) (.atom 41)))) (.mul (.lit 3) (.pow (.atom 41) 2)))) (.lit 2))) (.div (.mul (.atom 41) (.add (.mul (.mul (.lit 2) (.atom 2)) (.atom 3)) (.mul (.lit 2) (.pow (.atom 41) 2)))) (.lit 2))) (.div (.mul (.atom 42) (.add (.sub (.mul (.atom 1) (.sub (.mul (.lit 3) (.atom 1)) (.mul (.lit 2) (.atom 41)))) (.pow (.atom 41) 2)) (.mul (.atom 42) (.sub (.atom 1) (.atom 41))))) (.lit 2)))

theorem adm2 : legal inside A2=true := by decide +kernel

theorem rate2 (rot : Rotation h i) :
    δ^[2] (X h) = ((((((((((δ (P h i))*((-(Z₂ h i))+(ShearGd.Z h i)))/((2:ℕ):K))+((δ (δ (P h i)))/((2:ℕ):K)))+(((δ (N h i))*((Z₂ h i)-(ShearGd.Z h i)))/((2:ℕ):K)))+((δ (δ (N h i)))/((2:ℕ):K)))+(((Z₂ h i)*(((((2:ℕ):K)*(realInclusion m.a))*(realInclusion m.b))+(((2:ℕ):K)*((Z₂ h i)^2))))/((2:ℕ):K)))+(((N h i)*((((Z₂ h i)*((-(Z₂ h i))-(((2:ℕ):K)*(ShearGd.Z h i))))+((N h i)*((-(Z₂ h i))+(ShearGd.Z h i))))+(((3:ℕ):K)*((ShearGd.Z h i)^2))))/((2:ℕ):K)))+(((ShearGd.Z h i)*(((((2:ℕ):K)*(realInclusion m.a))*(realInclusion m.b))+(((2:ℕ):K)*((ShearGd.Z h i)^2))))/((2:ℕ):K)))+(((P h i)*((((Z₂ h i)*((((3:ℕ):K)*(Z₂ h i))-(((2:ℕ):K)*(ShearGd.Z h i))))-((ShearGd.Z h i)^2))+((P h i)*((Z₂ h i)-(ShearGd.Z h i)))))/((2:ℕ):K))) := by
  rw [show δ^[2] (X h)=δ (δ^[1] (X h)) from rfl,rate1 rot]
  simp only [div_eq_mul_inv,map_add,map_sub,map_neg,Derivation.map_natCast,Derivation.leibniz,
    Derivation.leibniz_pow,Derivation.leibniz_inv,smul_eq_mul,nsmul_eq_mul,lawW rot,lawZ rot,
    show δ (realInclusion m.a)=0 from Derivation.map_algebraMap _ _,
    show δ (realInclusion m.b)=0 from Derivation.map_algebraMap _ _]
  rw [show q68 h=realInclusion m.a*realInclusion m.b from rfl]
  push_cast
  ring

noncomputable def A3 : Term55 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.mul (.neg (.lit 2)) (.pow (.atom 2) 2)) (.pow (.atom 3) 2)) (.div (.mul (.atom 43) (.add (.sub (.mul (.atom 1) (.sub (.mul (.lit 4) (.atom 1)) (.mul (.lit 2) (.atom 41)))) (.mul (.lit 2) (.pow (.atom 41) 2))) (.mul (.atom 42) (.sub (.mul (.lit 3) (.atom 1)) (.mul (.lit 3) (.atom 41)))))) (.lit 2))) (.div (.mul (.atom 44) (.add (.neg (.atom 1)) (.atom 41))) (.lit 2))) (.div (.mul (.atom 53) (.add (.add (.add (.mul (.atom 1) (.sub (.mul (.neg (.lit 2)) (.atom 1)) (.mul (.lit 2) (.atom 41)))) (.mul (.atom 52) (.add (.mul (.neg (.lit 3)) (.atom 1)) (.mul (.lit 3) (.atom 41))))) (.mul (.lit 4) (.pow (.atom 41) 2))) (.mul (.atom 42) (.add (.neg (.atom 1)) (.atom 41))))) (.lit 2))) (.div (.atom 45) (.lit 2))) (.div (.mul (.atom 54) (.sub (.atom 1) (.atom 41))) (.lit 2))) (.div (.mul (.pow (.atom 1) 2) (.sub (.mul (.mul (.neg (.lit 8)) (.atom 2)) (.atom 3)) (.mul (.lit 6) (.pow (.atom 1) 2)))) (.lit 2))) (.div (.atom 55) (.lit 2))) (.div (.mul (.atom 52) (.add (.add (.add (.add (.mul (.atom 43) (.sub (.atom 1) (.atom 41))) (.mul (.atom 1) (.add (.add (.mul (.mul (.lit 6) (.atom 2)) (.atom 3)) (.mul (.atom 1) (.add (.mul (.lit 2) (.atom 1)) (.mul (.lit 2) (.atom 41))))) (.mul (.lit 8) (.pow (.atom 41) 2))))) (.mul (.atom 52) (.add (.sub (.add (.mul (.atom 1) (.add (.neg (.atom 1)) (.mul (.lit 8) (.atom 41)))) (.mul (.atom 52) (.sub (.atom 1) (.atom 41)))) (.mul (.lit 7) (.pow (.atom 41) 2))) (.mul (.atom 42) (.sub (.atom 1) (.atom 41)))))) (.mul (.atom 41) (.sub (.mul (.mul (.neg (.lit 6)) (.atom 2)) (.atom 3)) (.mul (.lit 12) (.pow (.atom 41) 2))))) (.mul (.pow (.atom 42) 2) (.add (.neg (.atom 1)) (.atom 41))))) (.lit 2))) (.div (.mul (.pow (.atom 41) 2) (.sub (.mul (.mul (.neg (.lit 8)) (.atom 2)) (.atom 3)) (.mul (.lit 6) (.pow (.atom 41) 2)))) (.lit 2))) (.div (.mul (.atom 42) (.add (.add (.mul (.atom 1) (.add (.add (.mul (.mul (.neg (.lit 6)) (.atom 2)) (.atom 3)) (.mul (.atom 1) (.add (.mul (.neg (.lit 12)) (.atom 1)) (.mul (.lit 8) (.atom 41))))) (.mul (.lit 2) (.pow (.atom 41) 2)))) (.mul (.atom 41) (.add (.mul (.mul (.lit 6) (.atom 2)) (.atom 3)) (.mul (.lit 2) (.pow (.atom 41) 2))))) (.mul (.atom 42) (.add (.sub (.mul (.atom 1) (.add (.mul (.neg (.lit 7)) (.atom 1)) (.mul (.lit 8) (.atom 41)))) (.pow (.atom 41) 2)) (.mul (.atom 42) (.add (.neg (.atom 1)) (.atom 41))))))) (.lit 2)))

theorem adm3 : legal inside A3=true := by decide +kernel

theorem rate3 (rot : Rotation h i) :
    δ^[3] (X h) = (((((((((((((-((2:ℕ):K))*((realInclusion m.a)^2))*((realInclusion m.b)^2))+(((δ (P h i))*((((Z₂ h i)*((((4:ℕ):K)*(Z₂ h i))-(((2:ℕ):K)*(ShearGd.Z h i))))-(((2:ℕ):K)*((ShearGd.Z h i)^2)))+((P h i)*((((3:ℕ):K)*(Z₂ h i))-(((3:ℕ):K)*(ShearGd.Z h i))))))/((2:ℕ):K)))+(((δ (δ (P h i)))*((-(Z₂ h i))+(ShearGd.Z h i)))/((2:ℕ):K)))+(((δ (N h i))*(((((Z₂ h i)*(((-((2:ℕ):K))*(Z₂ h i))-(((2:ℕ):K)*(ShearGd.Z h i))))+((N h i)*(((-((3:ℕ):K))*(Z₂ h i))+(((3:ℕ):K)*(ShearGd.Z h i)))))+(((4:ℕ):K)*((ShearGd.Z h i)^2)))+((P h i)*((-(Z₂ h i))+(ShearGd.Z h i)))))/((2:ℕ):K)))+((δ (δ (δ (P h i))))/((2:ℕ):K)))+(((δ (δ (N h i)))*((Z₂ h i)-(ShearGd.Z h i)))/((2:ℕ):K)))+((((Z₂ h i)^2)*((((-((8:ℕ):K))*(realInclusion m.a))*(realInclusion m.b))-(((6:ℕ):K)*((Z₂ h i)^2))))/((2:ℕ):K)))+((δ (δ (δ (N h i))))/((2:ℕ):K)))+(((N h i)*((((((δ (P h i))*((Z₂ h i)-(ShearGd.Z h i)))+((Z₂ h i)*((((((6:ℕ):K)*(realInclusion m.a))*(realInclusion m.b))+((Z₂ h i)*((((2:ℕ):K)*(Z₂ h i))+(((2:ℕ):K)*(ShearGd.Z h i)))))+(((8:ℕ):K)*((ShearGd.Z h i)^2)))))+((N h i)*(((((Z₂ h i)*((-(Z₂ h i))+(((8:ℕ):K)*(ShearGd.Z h i))))+((N h i)*((Z₂ h i)-(ShearGd.Z h i))))-(((7:ℕ):K)*((ShearGd.Z h i)^2)))+((P h i)*((Z₂ h i)-(ShearGd.Z h i))))))+((ShearGd.Z h i)*((((-((6:ℕ):K))*(realInclusion m.a))*(realInclusion m.b))-(((12:ℕ):K)*((ShearGd.Z h i)^2)))))+(((P h i)^2)*((-(Z₂ h i))+(ShearGd.Z h i)))))/((2:ℕ):K)))+((((ShearGd.Z h i)^2)*((((-((8:ℕ):K))*(realInclusion m.a))*(realInclusion m.b))-(((6:ℕ):K)*((ShearGd.Z h i)^2))))/((2:ℕ):K)))+(((P h i)*((((Z₂ h i)*(((((-((6:ℕ):K))*(realInclusion m.a))*(realInclusion m.b))+((Z₂ h i)*(((-((12:ℕ):K))*(Z₂ h i))+(((8:ℕ):K)*(ShearGd.Z h i)))))+(((2:ℕ):K)*((ShearGd.Z h i)^2))))+((ShearGd.Z h i)*(((((6:ℕ):K)*(realInclusion m.a))*(realInclusion m.b))+(((2:ℕ):K)*((ShearGd.Z h i)^2)))))+((P h i)*((((Z₂ h i)*(((-((7:ℕ):K))*(Z₂ h i))+(((8:ℕ):K)*(ShearGd.Z h i))))-((ShearGd.Z h i)^2))+((P h i)*((-(Z₂ h i))+(ShearGd.Z h i)))))))/((2:ℕ):K))) := by
  rw [show δ^[3] (X h)=δ (δ^[2] (X h)) from rfl,rate2 rot]
  simp only [div_eq_mul_inv,map_add,map_sub,map_neg,Derivation.map_natCast,Derivation.leibniz,
    Derivation.leibniz_pow,Derivation.leibniz_inv,smul_eq_mul,nsmul_eq_mul,lawW rot,lawZ rot,
    show δ (realInclusion m.a)=0 from Derivation.map_algebraMap _ _,
    show δ (realInclusion m.b)=0 from Derivation.map_algebraMap _ _]
  rw [show q68 h=realInclusion m.a*realInclusion m.b from rfl]
  push_cast
  ring

noncomputable def A4 : Term55 := (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.div (.mul (.atom 43) (.add (.add (.add (.mul (.atom 43) (.sub (.mul (.lit 3) (.atom 1)) (.mul (.lit 3) (.atom 41)))) (.mul (.atom 1) (.add (.add (.mul (.mul (.neg (.lit 12)) (.atom 2)) (.atom 3)) (.mul (.atom 1) (.add (.mul (.neg (.lit 20)) (.atom 1)) (.mul (.lit 10) (.atom 41))))) (.mul (.lit 4) (.pow (.atom 41) 2))))) (.mul (.atom 41) (.add (.mul (.mul (.lit 12) (.atom 2)) (.atom 3)) (.mul (.lit 6) (.pow (.atom 41) 2))))) (.mul (.atom 42) (.add (.sub (.mul (.atom 1) (.add (.mul (.neg (.lit 25)) (.atom 1)) (.mul (.lit 26) (.atom 41)))) (.pow (.atom 41) 2)) (.mul (.atom 42) (.add (.mul (.neg (.lit 6)) (.atom 1)) (.mul (.lit 6) (.atom 41)))))))) (.lit 2)) (.div (.mul (.atom 44) (.add (.sub (.mul (.atom 1) (.sub (.mul (.lit 5) (.atom 1)) (.mul (.lit 2) (.atom 41)))) (.mul (.lit 3) (.pow (.atom 41) 2))) (.mul (.atom 42) (.sub (.mul (.lit 4) (.atom 1)) (.mul (.lit 4) (.atom 41)))))) (.lit 2))) (.div (.mul (.atom 53) (.add (.add (.add (.add (.mul (.atom 53) (.add (.mul (.neg (.lit 3)) (.atom 1)) (.mul (.lit 3) (.atom 41)))) (.mul (.atom 1) (.add (.add (.mul (.mul (.lit 12) (.atom 2)) (.atom 3)) (.mul (.atom 1) (.add (.mul (.lit 6) (.atom 1)) (.mul (.lit 4) (.atom 41))))) (.mul (.lit 10) (.pow (.atom 41) 2))))) (.mul (.atom 52) (.add (.sub (.add (.mul (.atom 1) (.add (.neg (.atom 1)) (.mul (.lit 26) (.atom 41)))) (.mul (.atom 52) (.sub (.mul (.lit 6) (.atom 1)) (.mul (.lit 6) (.atom 41))))) (.mul (.lit 25) (.pow (.atom 41) 2))) (.mul (.atom 42) (.sub (.mul (.lit 6) (.atom 1)) (.mul (.lit 6) (.atom 41))))))) (.mul (.atom 41) (.sub (.mul (.mul (.neg (.lit 12)) (.atom 2)) (.atom 3)) (.mul (.lit 20) (.pow (.atom 41) 2))))) (.mul (.atom 42) (.sub (.mul (.atom 1) (.sub (.mul (.lit 5) (.atom 1)) (.mul (.lit 2) (.atom 41)))) (.mul (.lit 3) (.pow (.atom 41) 2)))))) (.lit 2))) (.div (.mul (.atom 45) (.add (.neg (.atom 1)) (.atom 41))) (.lit 2))) (.div (.atom 46) (.lit 2))) (.div (.mul (.atom 54) (.add (.add (.add (.mul (.atom 1) (.sub (.mul (.neg (.lit 3)) (.atom 1)) (.mul (.lit 2) (.atom 41)))) (.mul (.atom 52) (.add (.mul (.neg (.lit 4)) (.atom 1)) (.mul (.lit 4) (.atom 41))))) (.mul (.lit 5) (.pow (.atom 41) 2))) (.mul (.atom 42) (.add (.mul (.neg (.lit 2)) (.atom 1)) (.mul (.lit 2) (.atom 41)))))) (.lit 2))) (.div (.mul (.atom 1) (.add (.mul (.mul (.lit 16) (.pow (.atom 2) 2)) (.pow (.atom 3) 2)) (.mul (.pow (.atom 1) 2) (.add (.mul (.mul (.lit 40) (.atom 2)) (.atom 3)) (.mul (.lit 24) (.pow (.atom 1) 2)))))) (.lit 2))) (.div (.mul (.atom 55) (.sub (.atom 1) (.atom 41))) (.lit 2))) (.div (.mul (.atom 52) (.add (.add (.add (.add (.add (.mul (.atom 43) (.add (.add (.mul (.atom 1) (.sub (.mul (.neg (.lit 3)) (.atom 1)) (.mul (.lit 2) (.atom 41)))) (.mul (.lit 5) (.pow (.atom 41) 2))) (.mul (.atom 42) (.add (.mul (.neg (.lit 6)) (.atom 1)) (.mul (.lit 6) (.atom 41)))))) (.mul (.atom 44) (.sub (.mul (.lit 2) (.atom 1)) (.mul (.lit 2) (.atom 41))))) (.mul (.atom 1) (.add (.mul (.atom 1) (.sub (.add (.mul (.mul (.neg (.lit 14)) (.atom 2)) (.atom 3)) (.mul (.atom 1) (.sub (.mul (.neg (.lit 6)) (.atom 1)) (.mul (.lit 4) (.atom 41))))) (.mul (.lit 10) (.pow (.atom 41) 2)))) (.mul (.atom 41) (.sub (.mul (.mul (.neg (.lit 36)) (.atom 2)) (.atom 3)) (.mul (.lit 40) (.pow (.atom 41) 2))))))) (.mul (.atom 52) (.add (.add (.add (.mul (.atom 1) (.sub (.add (.mul (.mul (.neg (.lit 12)) (.atom 2)) (.atom 3)) (.mul (.atom 1) (.add (.mul (.lit 4) (.atom 1)) (.mul (.lit 6) (.atom 41))))) (.mul (.lit 60) (.pow (.atom 41) 2)))) (.mul (.atom 52) (.add (.add (.add (.mul (.atom 1) (.sub (.mul (.lit 7) (.atom 1)) (.mul (.lit 22) (.atom 41)))) (.mul (.atom 52) (.add (.neg (.atom 1)) (.atom 41)))) (.mul (.lit 15) (.pow (.atom 41) 2))) (.mul (.atom 42) (.add (.mul (.neg (.lit 2)) (.atom 1)) (.mul (.lit 2) (.atom 41))))))) (.mul (.atom 41) (.add (.mul (.mul (.lit 12) (.atom 2)) (.atom 3)) (.mul (.lit 50) (.pow (.atom 41) 2))))) (.mul (.atom 42) (.add (.mul (.atom 1) (.sub (.atom 1) (.mul (.lit 10) (.atom 41)))) (.mul (.lit 9) (.pow (.atom 41) 2))))))) (.mul (.pow (.atom 41) 2) (.add (.mul (.mul (.lit 50) (.atom 2)) (.atom 3)) (.mul (.lit 60) (.pow (.atom 41) 2))))) (.mul (.atom 42) (.add (.add (.mul (.atom 1) (.sub (.mul (.atom 1) (.sub (.mul (.lit 2) (.atom 1)) (.mul (.lit 2) (.atom 41)))) (.mul (.lit 2) (.pow (.atom 41) 2)))) (.mul (.lit 2) (.pow (.atom 41) 3))) (.mul (.atom 42) (.add (.add (.mul (.atom 1) (.sub (.mul (.lit 9) (.atom 1)) (.mul (.lit 10) (.atom 41)))) (.pow (.atom 41) 2)) (.mul (.atom 42) (.sub (.mul (.lit 2) (.atom 1)) (.mul (.lit 2) (.atom 41)))))))))) (.lit 2))) (.div (.mul (.atom 41) (.add (.mul (.mul (.lit 16) (.pow (.atom 2) 2)) (.pow (.atom 3) 2)) (.mul (.pow (.atom 41) 2) (.add (.mul (.mul (.lit 40) (.atom 2)) (.atom 3)) (.mul (.lit 24) (.pow (.atom 41) 2)))))) (.lit 2))) (.div (.mul (.atom 42) (.add (.add (.mul (.atom 1) (.add (.mul (.atom 1) (.sub (.add (.mul (.mul (.lit 50) (.atom 2)) (.atom 3)) (.mul (.atom 1) (.sub (.mul (.lit 60) (.atom 1)) (.mul (.lit 40) (.atom 41))))) (.mul (.lit 10) (.pow (.atom 41) 2)))) (.mul (.atom 41) (.sub (.mul (.mul (.neg (.lit 36)) (.atom 2)) (.atom 3)) (.mul (.lit 4) (.pow (.atom 41) 2)))))) (.mul (.pow (.atom 41) 2) (.sub (.mul (.mul (.neg (.lit 14)) (.atom 2)) (.atom 3)) (.mul (.lit 6) (.pow (.atom 41) 2))))) (.mul (.atom 42) (.add (.add (.mul (.atom 1) (.add (.add (.mul (.mul (.lit 12) (.atom 2)) (.atom 3)) (.mul (.atom 1) (.sub (.mul (.lit 50) (.atom 1)) (.mul (.lit 60) (.atom 41))))) (.mul (.lit 6) (.pow (.atom 41) 2)))) (.mul (.atom 41) (.add (.mul (.mul (.neg (.lit 12)) (.atom 2)) (.atom 3)) (.mul (.lit 4) (.pow (.atom 41) 2))))) (.mul (.atom 42) (.add (.add (.mul (.atom 1) (.sub (.mul (.lit 15) (.atom 1)) (.mul (.lit 22) (.atom 41)))) (.mul (.lit 7) (.pow (.atom 41) 2))) (.mul (.atom 42) (.sub (.atom 1) (.atom 41))))))))) (.lit 2))) (.div (.atom 56) (.lit 2)))

theorem adm4 : legal inside A4=true := by decide +kernel

theorem rate4 (rot : Rotation h i) :
    δ^[4] (X h) = ((((((((((((((δ (P h i))*(((((δ (P h i))*((((3:ℕ):K)*(Z₂ h i))-(((3:ℕ):K)*(ShearGd.Z h i))))+((Z₂ h i)*(((((-((12:ℕ):K))*(realInclusion m.a))*(realInclusion m.b))+((Z₂ h i)*(((-((20:ℕ):K))*(Z₂ h i))+(((10:ℕ):K)*(ShearGd.Z h i)))))+(((4:ℕ):K)*((ShearGd.Z h i)^2)))))+((ShearGd.Z h i)*(((((12:ℕ):K)*(realInclusion m.a))*(realInclusion m.b))+(((6:ℕ):K)*((ShearGd.Z h i)^2)))))+((P h i)*((((Z₂ h i)*(((-((25:ℕ):K))*(Z₂ h i))+(((26:ℕ):K)*(ShearGd.Z h i))))-((ShearGd.Z h i)^2))+((P h i)*(((-((6:ℕ):K))*(Z₂ h i))+(((6:ℕ):K)*(ShearGd.Z h i))))))))/((2:ℕ):K))+(((δ (δ (P h i)))*((((Z₂ h i)*((((5:ℕ):K)*(Z₂ h i))-(((2:ℕ):K)*(ShearGd.Z h i))))-(((3:ℕ):K)*((ShearGd.Z h i)^2)))+((P h i)*((((4:ℕ):K)*(Z₂ h i))-(((4:ℕ):K)*(ShearGd.Z h i))))))/((2:ℕ):K)))+(((δ (N h i))*((((((δ (N h i))*(((-((3:ℕ):K))*(Z₂ h i))+(((3:ℕ):K)*(ShearGd.Z h i))))+((Z₂ h i)*((((((12:ℕ):K)*(realInclusion m.a))*(realInclusion m.b))+((Z₂ h i)*((((6:ℕ):K)*(Z₂ h i))+(((4:ℕ):K)*(ShearGd.Z h i)))))+(((10:ℕ):K)*((ShearGd.Z h i)^2)))))+((N h i)*(((((Z₂ h i)*((-(Z₂ h i))+(((26:ℕ):K)*(ShearGd.Z h i))))+((N h i)*((((6:ℕ):K)*(Z₂ h i))-(((6:ℕ):K)*(ShearGd.Z h i)))))-(((25:ℕ):K)*((ShearGd.Z h i)^2)))+((P h i)*((((6:ℕ):K)*(Z₂ h i))-(((6:ℕ):K)*(ShearGd.Z h i)))))))+((ShearGd.Z h i)*((((-((12:ℕ):K))*(realInclusion m.a))*(realInclusion m.b))-(((20:ℕ):K)*((ShearGd.Z h i)^2)))))+((P h i)*(((Z₂ h i)*((((5:ℕ):K)*(Z₂ h i))-(((2:ℕ):K)*(ShearGd.Z h i))))-(((3:ℕ):K)*((ShearGd.Z h i)^2))))))/((2:ℕ):K)))+(((δ (δ (δ (P h i))))*((-(Z₂ h i))+(ShearGd.Z h i)))/((2:ℕ):K)))+((δ (δ (δ (δ (P h i)))))/((2:ℕ):K)))+(((δ (δ (N h i)))*(((((Z₂ h i)*(((-((3:ℕ):K))*(Z₂ h i))-(((2:ℕ):K)*(ShearGd.Z h i))))+((N h i)*(((-((4:ℕ):K))*(Z₂ h i))+(((4:ℕ):K)*(ShearGd.Z h i)))))+(((5:ℕ):K)*((ShearGd.Z h i)^2)))+((P h i)*(((-((2:ℕ):K))*(Z₂ h i))+(((2:ℕ):K)*(ShearGd.Z h i))))))/((2:ℕ):K)))+(((Z₂ h i)*(((((16:ℕ):K)*((realInclusion m.a)^2))*((realInclusion m.b)^2))+(((Z₂ h i)^2)*(((((40:ℕ):K)*(realInclusion m.a))*(realInclusion m.b))+(((24:ℕ):K)*((Z₂ h i)^2))))))/((2:ℕ):K)))+(((δ (δ (δ (N h i))))*((Z₂ h i)-(ShearGd.Z h i)))/((2:ℕ):K)))+(((N h i)*(((((((δ (P h i))*((((Z₂ h i)*(((-((3:ℕ):K))*(Z₂ h i))-(((2:ℕ):K)*(ShearGd.Z h i))))+(((5:ℕ):K)*((ShearGd.Z h i)^2)))+((P h i)*(((-((6:ℕ):K))*(Z₂ h i))+(((6:ℕ):K)*(ShearGd.Z h i))))))+((δ (δ (P h i)))*((((2:ℕ):K)*(Z₂ h i))-(((2:ℕ):K)*(ShearGd.Z h i)))))+((Z₂ h i)*(((Z₂ h i)*(((((-((14:ℕ):K))*(realInclusion m.a))*(realInclusion m.b))+((Z₂ h i)*(((-((6:ℕ):K))*(Z₂ h i))-(((4:ℕ):K)*(ShearGd.Z h i)))))-(((10:ℕ):K)*((ShearGd.Z h i)^2))))+((ShearGd.Z h i)*((((-((36:ℕ):K))*(realInclusion m.a))*(realInclusion m.b))-(((40:ℕ):K)*((ShearGd.Z h i)^2)))))))+((N h i)*(((((Z₂ h i)*(((((-((12:ℕ):K))*(realInclusion m.a))*(realInclusion m.b))+((Z₂ h i)*((((4:ℕ):K)*(Z₂ h i))+(((6:ℕ):K)*(ShearGd.Z h i)))))-(((60:ℕ):K)*((ShearGd.Z h i)^2))))+((N h i)*(((((Z₂ h i)*((((7:ℕ):K)*(Z₂ h i))-(((22:ℕ):K)*(ShearGd.Z h i))))+((N h i)*((-(Z₂ h i))+(ShearGd.Z h i))))+(((15:ℕ):K)*((ShearGd.Z h i)^2)))+((P h i)*(((-((2:ℕ):K))*(Z₂ h i))+(((2:ℕ):K)*(ShearGd.Z h i)))))))+((ShearGd.Z h i)*(((((12:ℕ):K)*(realInclusion m.a))*(realInclusion m.b))+(((50:ℕ):K)*((ShearGd.Z h i)^2)))))+((P h i)*(((Z₂ h i)*((Z₂ h i)-(((10:ℕ):K)*(ShearGd.Z h i))))+(((9:ℕ):K)*((ShearGd.Z h i)^2)))))))+(((ShearGd.Z h i)^2)*(((((50:ℕ):K)*(realInclusion m.a))*(realInclusion m.b))+(((60:ℕ):K)*((ShearGd.Z h i)^2)))))+((P h i)*((((Z₂ h i)*(((Z₂ h i)*((((2:ℕ):K)*(Z₂ h i))-(((2:ℕ):K)*(ShearGd.Z h i))))-(((2:ℕ):K)*((ShearGd.Z h i)^2))))+(((2:ℕ):K)*((ShearGd.Z h i)^3)))+((P h i)*((((Z₂ h i)*((((9:ℕ):K)*(Z₂ h i))-(((10:ℕ):K)*(ShearGd.Z h i))))+((ShearGd.Z h i)^2))+((P h i)*((((2:ℕ):K)*(Z₂ h i))-(((2:ℕ):K)*(ShearGd.Z h i))))))))))/((2:ℕ):K)))+(((ShearGd.Z h i)*(((((16:ℕ):K)*((realInclusion m.a)^2))*((realInclusion m.b)^2))+(((ShearGd.Z h i)^2)*(((((40:ℕ):K)*(realInclusion m.a))*(realInclusion m.b))+(((24:ℕ):K)*((ShearGd.Z h i)^2))))))/((2:ℕ):K)))+(((P h i)*((((Z₂ h i)*(((Z₂ h i)*((((((50:ℕ):K)*(realInclusion m.a))*(realInclusion m.b))+((Z₂ h i)*((((60:ℕ):K)*(Z₂ h i))-(((40:ℕ):K)*(ShearGd.Z h i)))))-(((10:ℕ):K)*((ShearGd.Z h i)^2))))+((ShearGd.Z h i)*((((-((36:ℕ):K))*(realInclusion m.a))*(realInclusion m.b))-(((4:ℕ):K)*((ShearGd.Z h i)^2))))))+(((ShearGd.Z h i)^2)*((((-((14:ℕ):K))*(realInclusion m.a))*(realInclusion m.b))-(((6:ℕ):K)*((ShearGd.Z h i)^2)))))+((P h i)*((((Z₂ h i)*((((((12:ℕ):K)*(realInclusion m.a))*(realInclusion m.b))+((Z₂ h i)*((((50:ℕ):K)*(Z₂ h i))-(((60:ℕ):K)*(ShearGd.Z h i)))))+(((6:ℕ):K)*((ShearGd.Z h i)^2))))+((ShearGd.Z h i)*((((-((12:ℕ):K))*(realInclusion m.a))*(realInclusion m.b))+(((4:ℕ):K)*((ShearGd.Z h i)^2)))))+((P h i)*((((Z₂ h i)*((((15:ℕ):K)*(Z₂ h i))-(((22:ℕ):K)*(ShearGd.Z h i))))+(((7:ℕ):K)*((ShearGd.Z h i)^2)))+((P h i)*((Z₂ h i)-(ShearGd.Z h i)))))))))/((2:ℕ):K)))+((δ (δ (δ (δ (N h i)))))/((2:ℕ):K))) := by
  rw [show δ^[4] (X h)=δ (δ^[3] (X h)) from rfl,rate3 rot]
  simp only [div_eq_mul_inv,map_add,map_sub,map_neg,Derivation.map_natCast,Derivation.leibniz,
    Derivation.leibniz_pow,Derivation.leibniz_inv,smul_eq_mul,nsmul_eq_mul,lawW rot,lawZ rot,
    show δ (realInclusion m.a)=0 from Derivation.map_algebraMap _ _,
    show δ (realInclusion m.b)=0 from Derivation.map_algebraMap _ _]
  rw [show q68 h=realInclusion m.a*realInclusion m.b from rfl]
  push_cast
  ring

noncomputable def translate (j : ℕ) : ShearGd.Dual :=
  if j=42 then via site A0 else if j=43 then via site A1 else
  if j=44 then via site A2 else if j=45 then via site A3 else if j=46 then via site A4 else
  if 52≤j ∧ j<57 then (Dual.lift (.atom j)).rotate else Dual.lift (.atom j)

theorem translate_valid (rot : Rotation h i) (r : Remaining) (j : ℕ) (hj : admitted j=true) :
    Dual.Valid (aux h r i) i (shifted h r i j) (translate j) := by
  have z := of_decide_eq_true hj
  rcases z with rfl|c|rfl|d|f
  · exact Dual.real i (Correct.atom (aux h r i) 0)
  · obtain ⟨l,u⟩ := c
    interval_cases j
    · exact Dual.real i (Correct.atom (aux h r i) 2)
    · exact Dual.real i (Correct.atom (aux h r i) 3)
    · exact Dual.real i (Correct.atom (aux h r i) 4)
    · exact Dual.real i (Correct.atom (aux h r i) 5)
    · exact Dual.real i (Correct.atom (aux h r i) 6)
    · exact Dual.real i (Correct.atom (aux h r i) 7)
    · exact Dual.real i (Correct.atom (aux h r i) 8)
    · exact Dual.real i (Correct.atom (aux h r i) 9)
    · exact Dual.real i (Correct.atom (aux h r i) 10)
    · exact Dual.real i (Correct.atom (aux h r i) 11)
    · exact Dual.real i (Correct.atom (aux h r i) 12)
    · exact Dual.real i (Correct.atom (aux h r i) 13)
    · exact Dual.real i (Correct.atom (aux h r i) 14)
    · exact Dual.real i (Correct.atom (aux h r i) 15)
    · exact Dual.real i (Correct.atom (aux h r i) 16)
  · exact Dual.real i (Correct.atom (aux h r i) 41)
  · obtain ⟨l,u⟩ := d
    interval_cases j
    · change Dual.Valid _ i (δ^[0] (X h)) (via site A0)
      rw [rate0 rot]
      exact legal_eval (aux_ne h r i) rot.sq (site_valid h r i) A0 adm0
    · change Dual.Valid _ i (δ^[1] (X h)) (via site A1)
      rw [rate1 rot]
      exact legal_eval (aux_ne h r i) rot.sq (site_valid h r i) A1 adm1
    · change Dual.Valid _ i (δ^[2] (X h)) (via site A2)
      rw [rate2 rot]
      exact legal_eval (aux_ne h r i) rot.sq (site_valid h r i) A2 adm2
    · change Dual.Valid _ i (δ^[3] (X h)) (via site A3)
      rw [rate3 rot]
      exact legal_eval (aux_ne h r i) rot.sq (site_valid h r i) A3 adm3
    · change Dual.Valid _ i (δ^[4] (X h)) (via site A4)
      rw [rate4 rot]
      exact legal_eval (aux_ne h r i) rot.sq (site_valid h r i) A4 adm4

  have low : 52≤j := f.1
  have high : j<57 := f.2
  have z := (Dual.real i (Correct.atom (aux h r i) j)).rot rot.sq
  have ev : aux h r i j=δ^[j-52] (N h i) := by interval_cases j <;> rfl
  rw [ev,←Njets rot] at z
  exact (show ∀ j, 52≤j → j<57 → Dual.Valid (aux h r i) i (δ^[j-52] (Vt h i)) (Dual.lift (.atom j)).rotate →
      Dual.Valid (aux h r i) i (shifted h r i j) (translate j) from by
    intro j a b h0
    interval_cases j <;> exact h0) j low high z

end QSR.Integration.Ord.AxisField.Lower.Double0aj
