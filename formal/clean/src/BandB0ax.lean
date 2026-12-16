import Bridge0ax
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Series0ax
open PackT Taylor0av First0aw Labels0au
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 320000000
set_option maxRecDepth 240000
variable {E : Type} [_root_.Field E]


noncomputable def rawB0 : Term55 := (.add (.mul (.neg (.lit 16)) (.pow (.atom 0) 2)) (.mul (.lit 16) (.atom 31)))
theorem checkB0 : Series0ax.compare (useB PackT.Data.atom 0) rawB0=true := by decide +kernel
theorem eqB0 [CharZero E] {σ : ℕ→E} (f : Fact σ) : ev σ rawB0=0 :=
  snapshot f (f.ok.B 0) checkB0

noncomputable def rawB1 : Term55 := (.add (.mul (.lit 32) (.mul (.atom 0) (.atom 31))) (.mul (.lit 32) (.atom 32)))
theorem checkB1 : Series0ax.compare (useB PackT.Data.atom 1) rawB1=true := by decide +kernel
theorem eqB1 [CharZero E] {σ : ℕ→E} (f : Fact σ) : ev σ rawB1=0 :=
  snapshot f (f.ok.B 1) checkB1

noncomputable def rawB2 : Term55 := (.add (.add (.mul (.lit 32) (.mul (.atom 0) (.atom 32))) (.add (.mul (.lit 16) (.pow (.atom 31) 2)) (.mul (.lit 4) (.mul (.atom 2) (.atom 3))))) (.add (.mul (.neg (.lit 8)) (.mul (.atom 2) (.atom 13))) (.add (.mul (.lit 48) (.atom 33)) (.mul (.neg (.lit 24)) (.mul (.atom 1) (.atom 31))))))
theorem checkB2 : Series0ax.compare (useB PackT.Data.atom 2) rawB2=true := by decide +kernel
theorem eqB2 [CharZero E] {σ : ℕ→E} (f : Fact σ) : ev σ rawB2=0 :=
  snapshot f (f.ok.B 2) checkB2

noncomputable def rawB3 : Term55 := (.add (.add (.mul (.lit 32) (.mul (.atom 0) (.atom 33))) (.mul (.lit 32) (.mul (.atom 31) (.atom 32)))) (.add (.mul (.lit 64) (.atom 34)) (.add (.mul (.neg (.lit 48)) (.mul (.atom 1) (.atom 32))) (.mul (.lit 16) (.mul (.atom 16) (.atom 31))))))
theorem checkB3 : Series0ax.compare (useB PackT.Data.atom 3) rawB3=true := by decide +kernel
theorem eqB3 [CharZero E] {σ : ℕ→E} (f : Fact σ) : ev σ rawB3=0 :=
  snapshot f (f.ok.B 3) checkB3

noncomputable def rawB4 : Term55 := (.add (.add (.add (.mul (.lit 32) (.mul (.atom 0) (.atom 34))) (.mul (.lit 32) (.mul (.atom 31) (.atom 33)))) (.add (.mul (.lit 16) (.pow (.atom 32) 2)) (.pow (.atom 2) 2))) (.add (.add (.mul (.neg (.lit 8)) (.mul (.atom 2) (.atom 14))) (.mul (.lit 80) (.atom 35))) (.add (.mul (.neg (.lit 72)) (.mul (.atom 1) (.atom 33))) (.add (.mul (.lit 32) (.mul (.atom 16) (.atom 32))) (.mul (.lit 16) (.mul (.atom 17) (.atom 31)))))))
theorem checkB4 : Series0ax.compare (useB PackT.Data.atom 4) rawB4=true := by decide +kernel
theorem eqB4 [CharZero E] {σ : ℕ→E} (f : Fact σ) : ev σ rawB4=0 :=
  snapshot f (f.ok.B 4) checkB4

noncomputable def rawB5 : Term55 := (.add (.add (.add (.mul (.lit 32) (.mul (.atom 0) (.atom 35))) (.mul (.lit 32) (.mul (.atom 31) (.atom 34)))) (.add (.mul (.lit 32) (.mul (.atom 32) (.atom 33))) (.mul (.neg (.lit 8)) (.mul (.atom 2) (.atom 15))))) (.add (.add (.mul (.lit 96) (.atom 36)) (.mul (.neg (.lit 96)) (.mul (.atom 1) (.atom 34)))) (.add (.mul (.lit 48) (.mul (.atom 16) (.atom 33))) (.add (.mul (.lit 32) (.mul (.atom 17) (.atom 32))) (.mul (.lit 16) (.mul (.atom 18) (.atom 31)))))))
theorem checkB5 : Series0ax.compare (useB PackT.Data.atom 5) rawB5=true := by decide +kernel
theorem eqB5 [CharZero E] {σ : ℕ→E} (f : Fact σ) : ev σ rawB5=0 :=
  snapshot f (f.ok.B 5) checkB5

noncomputable def rawB6 : Term55 := (.add (.add (.add (.mul (.lit 32) (.mul (.atom 0) (.atom 36))) (.mul (.lit 32) (.mul (.atom 31) (.atom 35)))) (.add (.mul (.lit 32) (.mul (.atom 32) (.atom 34))) (.add (.mul (.lit 16) (.pow (.atom 33) 2)) (.mul (.neg (.lit 8)) (.mul (.atom 2) (.atom 24)))))) (.add (.add (.mul (.lit 112) (.atom 37)) (.add (.mul (.neg (.lit 120)) (.mul (.atom 1) (.atom 35))) (.mul (.lit 64) (.mul (.atom 16) (.atom 34))))) (.add (.mul (.lit 48) (.mul (.atom 17) (.atom 33))) (.add (.mul (.lit 32) (.mul (.atom 18) (.atom 32))) (.mul (.lit 16) (.mul (.atom 19) (.atom 31)))))))
theorem checkB6 : Series0ax.compare (useB PackT.Data.atom 6) rawB6=true := by decide +kernel
theorem eqB6 [CharZero E] {σ : ℕ→E} (f : Fact σ) : ev σ rawB6=0 :=
  snapshot f (f.ok.B 6) checkB6

noncomputable def rawB7 : Term55 := (.add (.add (.add (.mul (.lit 32) (.mul (.atom 0) (.atom 37))) (.add (.mul (.lit 32) (.mul (.atom 31) (.atom 36))) (.mul (.lit 32) (.mul (.atom 32) (.atom 35))))) (.add (.mul (.lit 32) (.mul (.atom 33) (.atom 34))) (.add (.mul (.neg (.lit 8)) (.mul (.atom 2) (.atom 25))) (.mul (.lit 128) (.atom 38))))) (.add (.add (.mul (.neg (.lit 144)) (.mul (.atom 1) (.atom 36))) (.add (.mul (.lit 80) (.mul (.atom 16) (.atom 35))) (.mul (.lit 64) (.mul (.atom 17) (.atom 34))))) (.add (.mul (.lit 48) (.mul (.atom 18) (.atom 33))) (.add (.mul (.lit 32) (.mul (.atom 19) (.atom 32))) (.mul (.lit 16) (.mul (.atom 20) (.atom 31)))))))
theorem checkB7 : Series0ax.compare (useB PackT.Data.atom 7) rawB7=true := by decide +kernel
theorem eqB7 [CharZero E] {σ : ℕ→E} (f : Fact σ) : ev σ rawB7=0 :=
  snapshot f (f.ok.B 7) checkB7

noncomputable def rawB8 : Term55 := (.add (.add (.add (.mul (.lit 32) (.mul (.atom 0) (.atom 38))) (.add (.mul (.lit 32) (.mul (.atom 31) (.atom 37))) (.mul (.lit 32) (.mul (.atom 32) (.atom 36))))) (.add (.add (.mul (.lit 32) (.mul (.atom 33) (.atom 35))) (.mul (.lit 16) (.pow (.atom 34) 2))) (.add (.mul (.neg (.lit 8)) (.mul (.atom 2) (.atom 26))) (.mul (.lit 144) (.atom 39))))) (.add (.add (.mul (.neg (.lit 168)) (.mul (.atom 1) (.atom 37))) (.add (.mul (.lit 96) (.mul (.atom 16) (.atom 36))) (.mul (.lit 80) (.mul (.atom 17) (.atom 35))))) (.add (.add (.mul (.lit 64) (.mul (.atom 18) (.atom 34))) (.mul (.lit 48) (.mul (.atom 19) (.atom 33)))) (.add (.mul (.lit 32) (.mul (.atom 20) (.atom 32))) (.mul (.lit 16) (.mul (.atom 21) (.atom 31)))))))
theorem checkB8 : Series0ax.compare (useB PackT.Data.atom 8) rawB8=true := by decide +kernel
theorem eqB8 [CharZero E] {σ : ℕ→E} (f : Fact σ) : ev σ rawB8=0 :=
  snapshot f (f.ok.B 8) checkB8

noncomputable def rawB9 : Term55 := (.add (.add (.add (.mul (.lit 32) (.mul (.atom 0) (.atom 39))) (.add (.mul (.lit 32) (.mul (.atom 31) (.atom 38))) (.mul (.lit 32) (.mul (.atom 32) (.atom 37))))) (.add (.add (.mul (.lit 32) (.mul (.atom 33) (.atom 36))) (.mul (.lit 32) (.mul (.atom 34) (.atom 35)))) (.add (.mul (.neg (.lit 8)) (.mul (.atom 2) (.atom 27))) (.mul (.lit 160) (.atom 40))))) (.add (.add (.add (.mul (.neg (.lit 192)) (.mul (.atom 1) (.atom 38))) (.mul (.lit 112) (.mul (.atom 16) (.atom 37)))) (.add (.mul (.lit 96) (.mul (.atom 17) (.atom 36))) (.mul (.lit 80) (.mul (.atom 18) (.atom 35))))) (.add (.add (.mul (.lit 64) (.mul (.atom 19) (.atom 34))) (.mul (.lit 48) (.mul (.atom 20) (.atom 33)))) (.add (.mul (.lit 32) (.mul (.atom 21) (.atom 32))) (.mul (.lit 16) (.mul (.atom 22) (.atom 31)))))))
theorem checkB9 : Series0ax.compare (useB PackT.Data.atom 9) rawB9=true := by decide +kernel
theorem eqB9 [CharZero E] {σ : ℕ→E} (f : Fact σ) : ev σ rawB9=0 :=
  snapshot f (f.ok.B 9) checkB9

end QSR.Integration.Ord.AxisField.Lower.Series0ax
