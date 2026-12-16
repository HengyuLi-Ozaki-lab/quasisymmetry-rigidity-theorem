import DriftGd
import PairGd
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ShearGd
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ ShearGc
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 280000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {e i s t : K} {κ ι : ResidueField O}

noncomputable def corrW : Dual :=
  ⟨.atom 41,runCode (.neg (.div (.atom 2) (.pow (.atom 0) 2)))⟩

noncomputable def corr0 : Dual :=
  ⟨runCode (.add (.atom 52) (.div (.atom 4) (.lit 2))),runCode (.sub (.atom 41) (.atom 42))⟩

noncomputable def corr1 : Dual :=
  ⟨.atom 53,runCode (.sub (.sub (.sub (.mul (.mul (.neg (.lit 2)) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 52)) (.mul (.atom 2) (.atom 3))) (.atom 43)) (.pow (.atom 41) 2))⟩

noncomputable def corr2 : Dual :=
  ⟨.atom 54,runCode (.add (.sub (.add (.add (.add (.mul (.mul (.neg (.lit 2)) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 53)) (.mul (.mul (.mul (.lit 4) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 52)) (.atom 41))) (.mul (.mul (.mul (.lit 4) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 52)) (.atom 42))) (.mul (.mul (.lit 2) (.mul (.atom 2) (.atom 3))) (.atom 41))) (.atom 44)) (.mul (.lit 2) (.pow (.atom 41) 3)))⟩

noncomputable def corr3 : Dual :=
  ⟨.atom 55,runCode (.sub (.sub (.sub (.sub (.sub (.sub (.sub (.sub (.add (.add (.add (.sub (.mul (.mul (.neg (.lit 8)) (.pow (.div (.atom 2) (.pow (.atom 0) 2)) 2)) (.pow (.atom 52) 2)) (.mul (.mul (.mul (.lit 8) (.div (.atom 2) (.pow (.atom 0) 2))) (.mul (.atom 2) (.atom 3))) (.atom 52))) (.mul (.mul (.mul (.lit 4) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 43)) (.atom 52))) (.mul (.mul (.mul (.lit 4) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 53)) (.atom 41))) (.mul (.mul (.mul (.lit 8) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 53)) (.atom 42))) (.mul (.mul (.lit 2) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 54))) (.mul (.mul (.mul (.lit 16) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 52)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.mul (.lit 8) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 52)) (.atom 41)) (.atom 42))) (.mul (.mul (.mul (.lit 8) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 52)) (.pow (.atom 42) 2))) (.mul (.lit 2) (.pow (.mul (.atom 2) (.atom 3)) 2))) (.mul (.mul (.lit 8) (.mul (.atom 2) (.atom 3))) (.pow (.atom 41) 2))) (.atom 45)) (.mul (.lit 6) (.pow (.atom 41) 4)))⟩

noncomputable def corr4 : Dual :=
  ⟨.atom 56,runCode (.add (.sub (.add (.add (.add (.add (.add (.add (.sub (.add (.add (.sub (.sub (.sub (.add (.sub (.sub (.add (.add (.add (.sub (.add (.add (.mul (.mul (.mul (.neg (.lit 24)) (.pow (.div (.atom 2) (.pow (.atom 0) 2)) 2)) (.atom 53)) (.atom 52)) (.mul (.mul (.mul (.lit 64) (.pow (.div (.atom 2) (.pow (.atom 0) 2)) 2)) (.pow (.atom 52) 2)) (.atom 41))) (.mul (.mul (.mul (.lit 48) (.pow (.div (.atom 2) (.pow (.atom 0) 2)) 2)) (.pow (.atom 52) 2)) (.atom 42))) (.mul (.mul (.mul (.lit 12) (.div (.atom 2) (.pow (.atom 0) 2))) (.mul (.atom 2) (.atom 3))) (.atom 53))) (.mul (.mul (.mul (.mul (.lit 64) (.div (.atom 2) (.pow (.atom 0) 2))) (.mul (.atom 2) (.atom 3))) (.atom 52)) (.atom 41))) (.mul (.mul (.mul (.mul (.lit 24) (.div (.atom 2) (.pow (.atom 0) 2))) (.mul (.atom 2) (.atom 3))) (.atom 52)) (.atom 42))) (.mul (.mul (.mul (.lit 12) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 43)) (.atom 53))) (.mul (.mul (.mul (.mul (.lit 8) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 43)) (.atom 52)) (.atom 41))) (.mul (.mul (.mul (.mul (.lit 24) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 43)) (.atom 52)) (.atom 42))) (.mul (.mul (.mul (.lit 4) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 44)) (.atom 52))) (.mul (.mul (.mul (.lit 20) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 53)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.mul (.lit 16) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 53)) (.atom 41)) (.atom 42))) (.mul (.mul (.mul (.lit 24) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 53)) (.pow (.atom 42) 2))) (.mul (.mul (.mul (.lit 4) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 54)) (.atom 41))) (.mul (.mul (.mul (.lit 12) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 54)) (.atom 42))) (.mul (.mul (.lit 2) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 55))) (.mul (.mul (.mul (.lit 80) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 52)) (.pow (.atom 41) 3))) (.mul (.mul (.mul (.mul (.lit 40) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 52)) (.pow (.atom 41) 2)) (.atom 42))) (.mul (.mul (.mul (.mul (.lit 16) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 52)) (.atom 41)) (.pow (.atom 42) 2))) (.mul (.mul (.mul (.lit 16) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 52)) (.pow (.atom 42) 3))) (.mul (.mul (.lit 16) (.pow (.mul (.atom 2) (.atom 3)) 2)) (.atom 41))) (.mul (.mul (.lit 40) (.mul (.atom 2) (.atom 3))) (.pow (.atom 41) 3))) (.atom 46)) (.mul (.lit 24) (.pow (.atom 41) 5)))⟩

noncomputable def pull (n : ℕ) : Dual :=
  if n=41 then corrW else if n=52 then corr0 else if n=53 then corr1 else
  if n=54 then corr2 else if n=55 then corr3 else if n=56 then corr4 else Dual.lift (.atom n)

theorem Origin.vjets (f : Origin h O e i κ ι) (j : ℕ) :
    δ^[j+1] (torque h) =
      δ^[j+1] (Vt h i) + i*(δ^[j+1] (Z h i)-δ^[j+1] (X h)) := by
  induction j with
  | zero =>
    change δ (torque h) = δ (Vt h i) + i*(δ (Z h i)-δ (X h))
    have z : δ (realInclusion m.lam/2)=0 := by
      rw [show realInclusion m.lam/2=algebraMap ℂ K ((m.lam:ℂ)/2) from
        by rw [map_div₀,map_ofNat]; rfl, Derivation.map_algebraMap]
    unfold Vt
    rw [map_sub,map_sub,z,Derivation.leibniz,smul_eq_mul,smul_eq_mul,f.di,map_sub]
    ring
  | succ j ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' _ (j+1),Function.iterate_succ_apply' _ (j+1),Function.iterate_succ_apply' _ (j+1)]
    rw [ih,map_add,Derivation.leibniz,f.di,smul_eq_mul,smul_eq_mul,map_sub]
    ring

theorem Origin.valid (f : Origin h O e i κ ι) (r : Remaining) (n : ℕ) (hn : n<57) :
    Dual.Valid (shifted h r i) i (symbolW0q h r n) (pull n) := by
  have c := pval_spec (shifted h r i) (basis_ne h r)
  by_cases p : n=41
  · subst n
    refine ⟨Z h i, -A h, Correct.atom _ 41,c (.neg (.div (.atom 2) (.pow (.atom 0) 2))),?_⟩
    change W h = Z h i+i*(-A h)
    unfold Z
    ring
  by_cases b : n<52
  · rw [pull,if_neg p,if_neg (by omega),if_neg (by omega),if_neg (by omega),
      if_neg (by omega),if_neg (by omega)]
    have a := Dual.real i (Correct.atom (shifted h r i) n)
    rw [show shifted h r i n=symbolW0q h r n by simp [shifted,p,show ¬52≤n by omega]] at a
    exact a
  interval_cases n
  · refine ⟨Vt h i+realInclusion m.lam/((2:ℕ):K),Z h i-X h,c (.add (.atom 52) (.div (.atom 4) (.lit 2))),c (.sub (.atom 41) (.atom 42)),?_⟩
    change torque h = _ 
    rw [Nat.cast_ofNat,Vt]
    ring
  · refine ⟨δ^[1] (Vt h i),((((((-((2:ℕ):K))*(A h))*(Vt h i))-(q68 h))-(δ (X h)))-((Z h i)^2)),Correct.atom _ 53,c (.sub (.sub (.sub (.mul (.mul (.neg (.lit 2)) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 52)) (.mul (.atom 2) (.atom 3))) (.atom 43)) (.pow (.atom 41) 2)),?_⟩
    change δ^[1] (torque h) = _
    rw [f.vjets 0,f.z1]
    change δ^[1] (Vt h i) + i*(_-(δ (X h))) = _
    ring
  · refine ⟨δ^[2] (Vt h i),((((((((-((2:ℕ):K))*(A h))*(δ (Vt h i)))+(((((4:ℕ):K)*(A h))*(Vt h i))*(Z h i)))+(((((4:ℕ):K)*(A h))*(Vt h i))*(X h)))+((((2:ℕ):K)*(q68 h))*(Z h i)))-(δ (δ (X h))))+(((2:ℕ):K)*((Z h i)^3))),Correct.atom _ 54,c (.add (.sub (.add (.add (.add (.mul (.mul (.neg (.lit 2)) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 53)) (.mul (.mul (.mul (.lit 4) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 52)) (.atom 41))) (.mul (.mul (.mul (.lit 4) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 52)) (.atom 42))) (.mul (.mul (.lit 2) (.mul (.atom 2) (.atom 3))) (.atom 41))) (.atom 44)) (.mul (.lit 2) (.pow (.atom 41) 3))),?_⟩
    change δ^[2] (torque h) = _
    rw [f.vjets 1,f.z2]
    change δ^[2] (Vt h i) + i*(_-(δ (δ (X h)))) = _
    ring
  · refine ⟨δ^[3] (Vt h i),(((((((((((((((-((8:ℕ):K))*((A h)^2))*((Vt h i)^2))-(((((8:ℕ):K)*(A h))*(q68 h))*(Vt h i)))+(((((4:ℕ):K)*(A h))*(δ (X h)))*(Vt h i)))+(((((4:ℕ):K)*(A h))*(δ (Vt h i)))*(Z h i)))+(((((8:ℕ):K)*(A h))*(δ (Vt h i)))*(X h)))-((((2:ℕ):K)*(A h))*(δ (δ (Vt h i)))))-(((((16:ℕ):K)*(A h))*(Vt h i))*((Z h i)^2)))-((((((8:ℕ):K)*(A h))*(Vt h i))*(Z h i))*(X h)))-(((((8:ℕ):K)*(A h))*(Vt h i))*((X h)^2)))-(((2:ℕ):K)*((q68 h)^2)))-((((8:ℕ):K)*(q68 h))*((Z h i)^2)))-(δ (δ (δ (X h)))))-(((6:ℕ):K)*((Z h i)^4))),Correct.atom _ 55,c (.sub (.sub (.sub (.sub (.sub (.sub (.sub (.sub (.add (.add (.add (.sub (.mul (.mul (.neg (.lit 8)) (.pow (.div (.atom 2) (.pow (.atom 0) 2)) 2)) (.pow (.atom 52) 2)) (.mul (.mul (.mul (.lit 8) (.div (.atom 2) (.pow (.atom 0) 2))) (.mul (.atom 2) (.atom 3))) (.atom 52))) (.mul (.mul (.mul (.lit 4) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 43)) (.atom 52))) (.mul (.mul (.mul (.lit 4) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 53)) (.atom 41))) (.mul (.mul (.mul (.lit 8) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 53)) (.atom 42))) (.mul (.mul (.lit 2) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 54))) (.mul (.mul (.mul (.lit 16) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 52)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.mul (.lit 8) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 52)) (.atom 41)) (.atom 42))) (.mul (.mul (.mul (.lit 8) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 52)) (.pow (.atom 42) 2))) (.mul (.lit 2) (.pow (.mul (.atom 2) (.atom 3)) 2))) (.mul (.mul (.lit 8) (.mul (.atom 2) (.atom 3))) (.pow (.atom 41) 2))) (.atom 45)) (.mul (.lit 6) (.pow (.atom 41) 4))),?_⟩
    change δ^[3] (torque h) = _
    rw [f.vjets 2,f.z3]
    change δ^[3] (Vt h i) + i*(_-(δ (δ (δ (X h))))) = _
    ring
  · refine ⟨δ^[4] (Vt h i),(((((((((((((((((((((((((((-((24:ℕ):K))*((A h)^2))*(δ (Vt h i)))*(Vt h i))+(((((64:ℕ):K)*((A h)^2))*((Vt h i)^2))*(Z h i)))+(((((48:ℕ):K)*((A h)^2))*((Vt h i)^2))*(X h)))-(((((12:ℕ):K)*(A h))*(q68 h))*(δ (Vt h i))))+((((((64:ℕ):K)*(A h))*(q68 h))*(Vt h i))*(Z h i)))+((((((24:ℕ):K)*(A h))*(q68 h))*(Vt h i))*(X h)))+(((((12:ℕ):K)*(A h))*(δ (X h)))*(δ (Vt h i))))-((((((8:ℕ):K)*(A h))*(δ (X h)))*(Vt h i))*(Z h i)))-((((((24:ℕ):K)*(A h))*(δ (X h)))*(Vt h i))*(X h)))+(((((4:ℕ):K)*(A h))*(δ (δ (X h))))*(Vt h i)))-(((((20:ℕ):K)*(A h))*(δ (Vt h i)))*((Z h i)^2)))-((((((16:ℕ):K)*(A h))*(δ (Vt h i)))*(Z h i))*(X h)))-(((((24:ℕ):K)*(A h))*(δ (Vt h i)))*((X h)^2)))+(((((4:ℕ):K)*(A h))*(δ (δ (Vt h i))))*(Z h i)))+(((((12:ℕ):K)*(A h))*(δ (δ (Vt h i))))*(X h)))-((((2:ℕ):K)*(A h))*(δ (δ (δ (Vt h i))))))+(((((80:ℕ):K)*(A h))*(Vt h i))*((Z h i)^3)))+((((((40:ℕ):K)*(A h))*(Vt h i))*((Z h i)^2))*(X h)))+((((((16:ℕ):K)*(A h))*(Vt h i))*(Z h i))*((X h)^2)))+(((((16:ℕ):K)*(A h))*(Vt h i))*((X h)^3)))+((((16:ℕ):K)*((q68 h)^2))*(Z h i)))+((((40:ℕ):K)*(q68 h))*((Z h i)^3)))-(δ (δ (δ (δ (X h))))))+(((24:ℕ):K)*((Z h i)^5))),Correct.atom _ 56,c (.add (.sub (.add (.add (.add (.add (.add (.add (.sub (.add (.add (.sub (.sub (.sub (.add (.sub (.sub (.add (.add (.add (.sub (.add (.add (.mul (.mul (.mul (.neg (.lit 24)) (.pow (.div (.atom 2) (.pow (.atom 0) 2)) 2)) (.atom 53)) (.atom 52)) (.mul (.mul (.mul (.lit 64) (.pow (.div (.atom 2) (.pow (.atom 0) 2)) 2)) (.pow (.atom 52) 2)) (.atom 41))) (.mul (.mul (.mul (.lit 48) (.pow (.div (.atom 2) (.pow (.atom 0) 2)) 2)) (.pow (.atom 52) 2)) (.atom 42))) (.mul (.mul (.mul (.lit 12) (.div (.atom 2) (.pow (.atom 0) 2))) (.mul (.atom 2) (.atom 3))) (.atom 53))) (.mul (.mul (.mul (.mul (.lit 64) (.div (.atom 2) (.pow (.atom 0) 2))) (.mul (.atom 2) (.atom 3))) (.atom 52)) (.atom 41))) (.mul (.mul (.mul (.mul (.lit 24) (.div (.atom 2) (.pow (.atom 0) 2))) (.mul (.atom 2) (.atom 3))) (.atom 52)) (.atom 42))) (.mul (.mul (.mul (.lit 12) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 43)) (.atom 53))) (.mul (.mul (.mul (.mul (.lit 8) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 43)) (.atom 52)) (.atom 41))) (.mul (.mul (.mul (.mul (.lit 24) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 43)) (.atom 52)) (.atom 42))) (.mul (.mul (.mul (.lit 4) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 44)) (.atom 52))) (.mul (.mul (.mul (.lit 20) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 53)) (.pow (.atom 41) 2))) (.mul (.mul (.mul (.mul (.lit 16) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 53)) (.atom 41)) (.atom 42))) (.mul (.mul (.mul (.lit 24) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 53)) (.pow (.atom 42) 2))) (.mul (.mul (.mul (.lit 4) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 54)) (.atom 41))) (.mul (.mul (.mul (.lit 12) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 54)) (.atom 42))) (.mul (.mul (.lit 2) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 55))) (.mul (.mul (.mul (.lit 80) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 52)) (.pow (.atom 41) 3))) (.mul (.mul (.mul (.mul (.lit 40) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 52)) (.pow (.atom 41) 2)) (.atom 42))) (.mul (.mul (.mul (.mul (.lit 16) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 52)) (.atom 41)) (.pow (.atom 42) 2))) (.mul (.mul (.mul (.lit 16) (.div (.atom 2) (.pow (.atom 0) 2))) (.atom 52)) (.pow (.atom 42) 3))) (.mul (.mul (.lit 16) (.pow (.mul (.atom 2) (.atom 3)) 2)) (.atom 41))) (.mul (.mul (.lit 40) (.mul (.atom 2) (.atom 3))) (.pow (.atom 41) 3))) (.atom 46)) (.mul (.lit 24) (.pow (.atom 41) 5))),?_⟩
    change δ^[4] (torque h) = _
    rw [f.vjets 3,f.z4]
    change δ^[4] (Vt h i) + i*(_-(δ (δ (δ (δ (X h)))))) = _
    ring

end QSR.Integration.Ord.AxisField.Lower.ShearGd
