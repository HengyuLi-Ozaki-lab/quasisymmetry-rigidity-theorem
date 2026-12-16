import JointCases143
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 440000000
set_option maxRecDepth 180000
local instance czW1f : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective

def Df (s x : K) : K := s * δ x

theorem dadd1f (s x y : K) : Df s (x+y)=Df s x+Df s y := by
  simp only [Df,map_add,mul_add]
theorem dsub1f (s x y : K) : Df s (x-y)=Df s x-Df s y := by
  simp only [Df,map_sub,mul_sub]
theorem dmul1f (s x y : K) : Df s (x*y)=Df s x*y+x*Df s y := by
  simp only [Df,Derivation.leibniz,smul_eq_mul];ring
theorem dpow1f (s x : K) (n : ℕ) : Df s (x^n)=n*x^(n-1)*Df s x := by
  simp only [Df,Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul];ring
theorem dnum1f (s : K) (n : ℕ) : Df s (n:K)=0 := by
  rw [Df,nat_d67, mul_zero]
theorem done1f (s : K) : Df s 1=0 := by rw [Df,Derivation.map_one_eq_zero,mul_zero]
theorem dneg1f (s x : K) : Df s (-x)= -Df s x := by simp only [Df,map_neg,mul_neg]
theorem ddiv1f (s x : K) (n : ℕ) : Df s (x/(n:K))=Df s x/(n:K) := by
  by_cases hn : (n:K)=0
  · simp [hn,Df]
  rw [Df,deriv_div δ x _ hn,nat_d67, mul_zero,sub_zero,Df]
  field_simp
  ring

theorem dconst1f (s : K) (x : ℝ) : Df s (realInclusion x) = 0 := by
  have w : δ (realInclusion x) = 0 := Derivation.map_algebraMap _ (x:ℂ)
  rw [Df,w,mul_zero]
theorem dnum18f (s : K) : Df s 18=0 := by simpa only [Nat.cast_ofNat] using dnum1f s 18
theorem dnum21f (s : K) : Df s 21=0 := by simpa only [Nat.cast_ofNat] using dnum1f s 21
theorem dnum2f (s : K) : Df s 2=0 := by simpa only [Nat.cast_ofNat] using dnum1f s 2
theorem dnum3f (s : K) : Df s 3=0 := by simpa only [Nat.cast_ofNat] using dnum1f s 3
theorem dnum4f (s : K) : Df s 4=0 := by simpa only [Nat.cast_ofNat] using dnum1f s 4
theorem dnum5f (s : K) : Df s 5=0 := by simpa only [Nat.cast_ofNat] using dnum1f s 5
theorem dnum6f (s : K) : Df s 6=0 := by simpa only [Nat.cast_ofNat] using dnum1f s 6
theorem dnum8f (s : K) : Df s 8=0 := by simpa only [Nat.cast_ofNat] using dnum1f s 8
theorem dnum9f (s : K) : Df s 9=0 := by simpa only [Nat.cast_ofNat] using dnum1f s 9
theorem dnum12f (s : K) : Df s 12=0 := by simpa only [Nat.cast_ofNat] using dnum1f s 12
theorem dnum16f (s : K) : Df s 16=0 := by simpa only [Nat.cast_ofNat] using dnum1f s 16
theorem dnum20f (s : K) : Df s 20=0 := by simpa only [Nat.cast_ofNat] using dnum1f s 20
theorem dnum24f (s : K) : Df s 24=0 := by simpa only [Nat.cast_ofNat] using dnum1f s 24
theorem dnum26f (s : K) : Df s 26=0 := by simpa only [Nat.cast_ofNat] using dnum1f s 26
theorem dnum40f (s : K) : Df s 40=0 := by simpa only [Nat.cast_ofNat] using dnum1f s 40
theorem dnum48f (s : K) : Df s 48=0 := by simpa only [Nat.cast_ofNat] using dnum1f s 48
theorem dnum52f (s : K) : Df s 52=0 := by simpa only [Nat.cast_ofNat] using dnum1f s 52
theorem dnum59f (s : K) : Df s 59=0 := by simpa only [Nat.cast_ofNat] using dnum1f s 59
theorem dnum72f (s : K) : Df s 72=0 := by simpa only [Nat.cast_ofNat] using dnum1f s 72
theorem dnum88f (s : K) : Df s 88=0 := by simpa only [Nat.cast_ofNat] using dnum1f s 88
theorem ddiv2f (s x : K) : Df s (x/2)=Df s x/2 := by simpa only [Nat.cast_ofNat] using ddiv1f s x 2
theorem ddiv4f (s x : K) : Df s (x/4)=Df s x/4 := by simpa only [Nat.cast_ofNat] using ddiv1f s x 4
theorem ddiv8f (s x : K) : Df s (x/8)=Df s x/8 := by simpa only [Nat.cast_ofNat] using ddiv1f s x 8
theorem ddiv16f (s x : K) : Df s (x/16)=Df s x/16 := by simpa only [Nat.cast_ofNat] using ddiv1f s x 16

end QSR.Integration.Ord.AxisField.Lower
