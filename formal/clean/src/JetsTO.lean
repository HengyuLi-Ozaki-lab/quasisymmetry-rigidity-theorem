import SheetTO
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
namespace CommonTO
open FaceZ





open CommonTL Time0s Time0t CommonTN

open EndW0r
variable {t c z : ℝ} {r : Remaining}

theorem dn (n : ℕ) [n.AtLeastTwo] : δ (OfNat.ofNat n : K)=0 := by
  simpa only [map_natCast] using Derivation.map_algebraMap δ (n:ℂ)

theorem jet (p : Sheet h t c z) {u v : K} (i : ℕ)
    (eq : (U₀ h)^(i+1)*u=v) :
    (U₀ h)^(i+2)*δ u=U₀ h*δ v-((i+1:ℕ):K)*(2*(-mass h))*v := by
  rw [←eq,Derivation.leibniz,Derivation.leibniz_pow,p.du]
  simp only [Nat.add_sub_cancel,smul_eq_mul,nsmul_eq_mul]
  ring

theorem jet17 (p : Sheet h t c z) :
    (U₀ h)^1*X h=(-mass h) := by
  rw [pow_one]
  exact p.xs

theorem jet18 (p : Sheet h t c z) :
    (U₀ h)^2*δ (X h)=(U₀ h)^3*(realInclusion c) - (U₀ h)*(realInclusion z)*(realInclusion m.a) + 2*(realInclusion m.a)^2 := by
  rw [jet p 0 (jet17 p)]
  simp only [map_add,map_sub,dn 2,dn 4,dn 6,dn 8,show δ (-2:K)=0 from by rw [map_neg,dn 2,neg_zero],Derivation.leibniz,Derivation.leibniz_pow,realD,
    nsmul_eq_mul,smul_eq_mul,p.du,p.dy,Nat.cast_ofNat,Nat.cast_add,Nat.cast_zero,Nat.cast_one]
  linear_combination (-2)*p.norm

theorem jet19 (p : Sheet h t c z) :
    (U₀ h)^3*δ (δ (X h))=2*(U₀ h)^3*(-mass h)*(realInclusion c) + 2*(U₀ h)*(-mass h)*(realInclusion z)*(realInclusion m.a) - 8*(-mass h)*(realInclusion m.a)^2 := by
  rw [jet p 1 (jet18 p)]
  simp only [map_add,map_sub,dn 2,dn 4,dn 6,dn 8,show δ (-2:K)=0 from by rw [map_neg,dn 2,neg_zero],Derivation.leibniz,Derivation.leibniz_pow,realD,
    nsmul_eq_mul,smul_eq_mul,p.du,p.dy,Nat.cast_ofNat,Nat.cast_add,Nat.cast_zero,Nat.cast_one]
  ring

theorem jet20 (p : Sheet h t c z) :
    (U₀ h)^4*δ (δ (δ (X h)))=6*(U₀ h)^6*(realInclusion c)^2 - 4*(U₀ h)^5*(realInclusion m.a)*(realInclusion m.b)*(realInclusion c) + 4*(U₀ h)^3*(realInclusion z)*(realInclusion m.a)^2*(realInclusion m.b) + 24*(U₀ h)^3*(realInclusion m.a)^2*(realInclusion c) - 6*(U₀ h)^2*(realInclusion z)^2*(realInclusion m.a)^2 - 32*(U₀ h)^2*(realInclusion m.a)^3*(realInclusion m.b) + 48*(U₀ h)*(realInclusion z)*(realInclusion m.a)^3 - 48*(realInclusion m.a)^4 := by
  rw [jet p 2 (jet19 p)]
  simp only [map_add,map_sub,dn 2,dn 4,dn 6,dn 8,show δ (-2:K)=0 from by rw [map_neg,dn 2,neg_zero],Derivation.leibniz,Derivation.leibniz_pow,realD,
    nsmul_eq_mul,smul_eq_mul,p.du,p.dy,Nat.cast_ofNat,Nat.cast_add,Nat.cast_zero,Nat.cast_one]
  linear_combination (-8*(U₀ h)*(realInclusion z)*(realInclusion m.a) + 48*(realInclusion m.a)^2)*p.norm

theorem jet21 (p : Sheet h t c z) :
    (U₀ h)^1*torque h=(U₀ h)*(realInclusion t) + (realInclusion m.a) := by
  rw [pow_one]
  rw [p.ts]

theorem jet22 (p : Sheet h t c z) :
    (U₀ h)^2*δ (torque h)=-2*(-mass h)*(realInclusion m.a) := by
  rw [jet p 0 (jet21 p)]
  simp only [map_add,map_sub,dn 2,dn 4,dn 6,dn 8,show δ (-2:K)=0 from by rw [map_neg,dn 2,neg_zero],Derivation.leibniz,Derivation.leibniz_pow,realD,
    nsmul_eq_mul,smul_eq_mul,p.du,p.dy,Nat.cast_ofNat,Nat.cast_add,Nat.cast_zero,Nat.cast_one]
  ring

theorem jet23 (p : Sheet h t c z) :
    (U₀ h)^3*δ (δ (torque h))=2*(U₀ h)^3*(realInclusion m.a)*(realInclusion c) - 4*(U₀ h)^2*(realInclusion m.a)^2*(realInclusion m.b) + 6*(U₀ h)*(realInclusion z)*(realInclusion m.a)^2 - 8*(realInclusion m.a)^3 := by
  rw [jet p 1 (jet22 p)]
  simp only [map_add,map_sub,dn 2,dn 4,dn 6,dn 8,show δ (-2:K)=0 from by rw [map_neg,dn 2,neg_zero],Derivation.leibniz,Derivation.leibniz_pow,realD,
    nsmul_eq_mul,smul_eq_mul,p.du,p.dy,Nat.cast_ofNat,Nat.cast_add,Nat.cast_zero,Nat.cast_one]
  linear_combination (8*(realInclusion m.a))*p.norm

theorem jet24 (p : Sheet h t c z) :
    (U₀ h)^4*δ (δ (δ (torque h)))=8*(U₀ h)^2*(-mass h)*(realInclusion m.a)^2*(realInclusion m.b) - 24*(U₀ h)*(-mass h)*(realInclusion z)*(realInclusion m.a)^2 + 48*(-mass h)*(realInclusion m.a)^3 := by
  rw [jet p 2 (jet23 p)]
  simp only [map_add,map_sub,dn 2,dn 4,dn 6,dn 8,show δ (-2:K)=0 from by rw [map_neg,dn 2,neg_zero],Derivation.leibniz,Derivation.leibniz_pow,realD,
    nsmul_eq_mul,smul_eq_mul,p.du,p.dy,Nat.cast_ofNat,Nat.cast_add,Nat.cast_zero,Nat.cast_one]
  ring

theorem change_chart (s : Sheet h t c z) (q : r.p₂ 1=0) :
    (fun i=>readW0q h r (coord i))=(fun i=>(plug i).read (stage h r t c z)) := by
  funext i
  by_cases l : i≤24
  · interval_cases i
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · change realInclusion (r.p₂ 1)=((0:ℕ):K)
      rw [q,map_zero,Nat.cast_zero]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · change U₀ h^1*W h= -((1:ℕ):K)*(-mass h)
      rw [pow_one,Nat.cast_one,neg_mul_neg,one_mul]
      rfl
    · change (U₀ h)^1*X h=(-mass h)
      rw [jet17 s] <;> push_cast <;> ring
    · change (U₀ h)^2*δ (X h)=((((2:ℕ):K)*((realInclusion m.a)^2))+(((realInclusion c)*((U₀ h)^3))+(((-((1:ℕ):K))*(U₀ h))*((realInclusion z)*(realInclusion m.a)))))
      rw [jet18 s] <;> push_cast <;> ring
    · change (U₀ h)^3*δ (δ (X h))=(((-((8:ℕ):K))*((-mass h)*((realInclusion m.a)^2)))+(((((2:ℕ):K)*(-mass h))*((realInclusion c)*((U₀ h)^3)))+((((2:ℕ):K)*(U₀ h))*((-mass h)*((realInclusion z)*(realInclusion m.a))))))
      rw [jet19 s] <;> push_cast <;> ring
    · change (U₀ h)^4*δ (δ (δ (X h)))=(((((-((48:ℕ):K))*((realInclusion m.a)^4))+(((6:ℕ):K)*(((U₀ h)^6)*((realInclusion c)^2))))+((((-((32:ℕ):K))*(realInclusion m.b))*(((U₀ h)^2)*((realInclusion m.a)^3)))+(((-((6:ℕ):K))*((U₀ h)^2))*(((realInclusion z)^2)*((realInclusion m.a)^2)))))+((((((24:ℕ):K)*(realInclusion c))*(((U₀ h)^3)*((realInclusion m.a)^2)))+((((48:ℕ):K)*(U₀ h))*((realInclusion z)*((realInclusion m.a)^3))))+((((-((4:ℕ):K))*(realInclusion m.a))*((realInclusion m.b)*((realInclusion c)*((U₀ h)^5))))+((((4:ℕ):K)*(realInclusion z))*((realInclusion m.b)*(((U₀ h)^3)*((realInclusion m.a)^2)))))))
      rw [jet20 s] <;> push_cast <;> ring
    · change (U₀ h)^1*torque h=((realInclusion m.a)+((U₀ h)*(realInclusion t)))
      rw [jet21 s] <;> push_cast <;> ring
    · change (U₀ h)^2*δ (torque h)=((-((2:ℕ):K))*((-mass h)*(realInclusion m.a)))
      rw [jet22 s] <;> push_cast <;> ring
    · change (U₀ h)^3*δ (δ (torque h))=((((-((8:ℕ):K))*((realInclusion m.a)^3))+(((-((4:ℕ):K))*(realInclusion m.b))*(((U₀ h)^2)*((realInclusion m.a)^2))))+(((((2:ℕ):K)*(realInclusion m.a))*((realInclusion c)*((U₀ h)^3)))+((((6:ℕ):K)*(U₀ h))*((realInclusion z)*((realInclusion m.a)^2)))))
      rw [jet23 s] <;> push_cast <;> ring
    · change (U₀ h)^4*δ (δ (δ (torque h)))=((((48:ℕ):K)*((-mass h)*((realInclusion m.a)^3)))+((((-((24:ℕ):K))*(U₀ h))*((-mass h)*((realInclusion z)*((realInclusion m.a)^2))))+((((8:ℕ):K)*(-mass h))*((realInclusion m.b)*(((U₀ h)^2)*((realInclusion m.a)^2))))))
      rw [jet24 s] <;> push_cast <;> ring
  have a : coord i=(.lit 0) := by
    unfold coord
    rw [if_neg (show i≠0 by omega),
      if_neg (show i≠1 by omega),
      if_neg (show i≠2 by omega),
      if_neg (show i≠3 by omega),
      if_neg (show i≠4 by omega),
      if_neg (show i≠5 by omega),
      if_neg (show i≠6 by omega),
      if_neg (show i≠7 by omega),
      if_neg (show i≠8 by omega),
      if_neg (show i≠9 by omega),
      if_neg (show i≠10 by omega),
      if_neg (show i≠11 by omega),
      if_neg (show i≠12 by omega),
      if_neg (show i≠13 by omega),
      if_neg (show i≠14 by omega),
      if_neg (show i≠15 by omega),
      if_neg (show i≠16 by omega),
      if_neg (show i≠17 by omega),
      if_neg (show i≠18 by omega),
      if_neg (show i≠19 by omega),
      if_neg (show i≠20 by omega),
      if_neg (show i≠21 by omega),
      if_neg (show i≠22 by omega),
      if_neg (show i≠23 by omega),
      if_neg (show i≠24 by omega)]
  have b : plug i=(.lit 0) := by
    unfold plug
    rw [if_neg (show i≠0 by omega),
      if_neg (show i≠1 by omega),
      if_neg (show i≠2 by omega),
      if_neg (show i≠3 by omega),
      if_neg (show i≠4 by omega),
      if_neg (show i≠5 by omega),
      if_neg (show i≠6 by omega),
      if_neg (show i≠7 by omega),
      if_neg (show i≠8 by omega),
      if_neg (show i≠9 by omega),
      if_neg (show i≠10 by omega),
      if_neg (show i≠11 by omega),
      if_neg (show i≠12 by omega),
      if_neg (show i≠13 by omega),
      if_neg (show i≠14 by omega),
      if_neg (show i≠15 by omega),
      if_neg (show i≠16 by omega),
      if_neg (show i≠17 by omega),
      if_neg (show i≠18 by omega),
      if_neg (show i≠19 by omega),
      if_neg (show i≠20 by omega),
      if_neg (show i≠21 by omega),
      if_neg (show i≠22 by omega),
      if_neg (show i≠23 by omega),
      if_neg (show i≠24 by omega)]
  rw [a,b]
  rfl

theorem transferred (s : Sheet h t c z) (r : Remaining) :
    transfer.read (stage h r t c z)=0 := by
  change ((((-mass h)^2)+((realInclusion m.a)^2))+(((-((1:ℕ):K))*((realInclusion c)*((U₀ h)^3)))+(((realInclusion m.a)*((realInclusion m.b)*((U₀ h)^2)))+(((-((1:ℕ):K))*(U₀ h))*((realInclusion z)*(realInclusion m.a))))))=0
  push_cast
  linear_combination s.norm

theorem unskew (t c z : ℝ)
    (q : m.a*r.f₃ 1-3*m.a*r.m₂ 1-m.b*r.f₃ 3=0) (h : Ready u m) :
    skew.read (stage h r t c z)=0 := by
  change ((((36:ℕ):K)*(-mass h))*((realInclusion m.a)*(((U₀ h)^5)*(((realInclusion m.a)*(realInclusion (r.f₃ 1)))+(((-((1:ℕ):K))*((realInclusion m.b)*(realInclusion (r.f₃ 3))))+((-((3:ℕ):K))*((realInclusion m.a)*(realInclusion (r.m₂ 1)))))))))=0
  push_cast
  have v := congrArg realInclusion q
  simp only [map_mul,map_sub,map_zero,map_ofNat] at v
  linear_combination (36*(U₀ h)^5*realInclusion m.a*(-mass h))*v

end CommonTO
end QSR.Integration.Ord.AxisField.Lower
