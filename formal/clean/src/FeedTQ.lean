import RunTQ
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
namespace CommonTQ
open FaceZ





open Time0s Time0t EndW0r CommonTB CommonTL Normal0as
open Scale0at (deriv)
variable {r : Remaining}
variable {s z : K} {j : ℕ} {d A B₀ C V₀ : ResidueField O}

open CommonTF (coeff frame_x)
open FastGe
variable {χ t v y : ResidueField O} {E x : K}
variable {p : Issue h O E j z d}
theorem Run.transfer (z : Run p χ t A B₀ C) (r : Remaining) (i : ℕ) :
    Witness p (CommonTL.symbols (panel p) r 0 χ t A B₀ C) (inputs h r E i) (feed i) := by
  let σ := CommonTL.symbols (panel p) r 0 χ t A B₀ C
  have n : basis σ≠0 := CommonTL.symbols_ne (panel p) r 0 χ t A B₀ C
  have param (k : ℕ) (l : 2≤k) (u : k≤16) :
      Witness p σ (inputs h r E k) (feed k) := by
    have v : σ k=putConstant p.co (coeff m r k) := by
      unfold σ CommonTL.symbols
      rw [if_neg (by omega), if_pos u]
    have eq : inputs h r E k=turn (coeff m r k) := by
      have t : (ord k).x=0 := by interval_cases k <;> rfl
      unfold inputs pt
      rw [t,pow_zero,one_mul]
      interval_cases k <;> rfl
    rw [eq]
    unfold feed
    rw [if_neg (by omega),if_neg (by omega),if_pos u]
    apply Witness.terms n
    change AtomAt p _ (σ k) (↑(0:ℕ))
    rw [Nat.cast_zero,v]
    exact p.val _
  obtain ⟨x1,x2,x3,x4,x5⟩ := climb z.de (frame_x h) z.ux
  obtain ⟨v1,v2,v3,v4,v5⟩ := climb z.de (torsion_mem h) z.ut
  by_cases l : 2 ≤ i ∧ i≤16
  · exact param i l.1 l.2
  by_cases q : i≤29
  · interval_cases i <;> try omega
    · apply Witness.terms n (.lit 0) (.atom 23)
      change AtomAt p (E^1*↑(1:ℕ)) ((0:ℕ):ResidueField O) 0
      simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,pow_one,mul_one,neg_neg,mul_neg,neg_mul] using p.param
    · apply Witness.terms n (.atom 17) (.atom 21)
      change AtomAt p (E^2*k h^2) χ B₀
      simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,pow_one,mul_one,neg_neg,mul_neg,neg_mul] using z.uu
    · apply Witness.terms n (.lit 1) (.lit 0)
      change AtomAt p (E^1*W h) ((1:ℕ):ResidueField O) ((0:ℕ):ResidueField O)
      simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,pow_one,mul_one,neg_neg,mul_neg,neg_mul] using z.w
    · apply Witness.terms n (.neg (.lit 1)) (.atom 20)
      change AtomAt p (E^1*X h) (-((1:ℕ):ResidueField O)) A
      simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,pow_one,mul_one,neg_neg,mul_neg,neg_mul] using z.ux
    · apply Witness.terms n (.lit 1) (.mul (.sub (.atom 19) (.lit 1)) (.atom 20))
      change AtomAt p (E^2*δ (X h)) ((1:ℕ):ResidueField O) ((d - ((1:ℕ):ResidueField O)) * A)
      simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,pow_one,mul_one,neg_neg,mul_neg,neg_mul] using x1
    · apply Witness.terms n (.neg (.lit 2)) (.mul (.sub (.atom 19) (.lit 2)) (.mul (.sub (.atom 19) (.lit 1)) (.atom 20)))
      change AtomAt p (E^3*δ (δ (X h))) (-((2:ℕ):ResidueField O)) ((d - ((2:ℕ):ResidueField O)) * ((d - ((1:ℕ):ResidueField O)) * A))
      simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,pow_one,mul_one,neg_neg,mul_neg,neg_mul] using x2
    · apply Witness.terms n (.lit 6) (.mul (.sub (.atom 19) (.lit 3)) (.mul (.sub (.atom 19) (.lit 2)) (.mul (.sub (.atom 19) (.lit 1)) (.atom 20))))
      change AtomAt p (E^4*δ (δ (δ (X h)))) ((6:ℕ):ResidueField O) ((d - ((3:ℕ):ResidueField O)) * ((d - ((2:ℕ):ResidueField O)) * ((d - ((1:ℕ):ResidueField O)) * A)))
      simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,pow_one,mul_one,neg_neg,mul_neg,neg_mul] using x3
    · apply Witness.terms n (.neg (.lit 24)) (.mul (.sub (.atom 19) (.lit 4)) (.mul (.sub (.atom 19) (.lit 3)) (.mul (.sub (.atom 19) (.lit 2)) (.mul (.sub (.atom 19) (.lit 1)) (.atom 20)))))
      change AtomAt p (E^5*δ (δ (δ (δ (X h))))) (-((24:ℕ):ResidueField O)) ((d - ((4:ℕ):ResidueField O)) * ((d - ((3:ℕ):ResidueField O)) * ((d - ((2:ℕ):ResidueField O)) * ((d - ((1:ℕ):ResidueField O)) * A))))
      simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,pow_one,mul_one,neg_neg,mul_neg,neg_mul] using x4
    · apply Witness.terms n (.lit 120) (.mul (.sub (.atom 19) (.lit 5)) (.mul (.sub (.atom 19) (.lit 4)) (.mul (.sub (.atom 19) (.lit 3)) (.mul (.sub (.atom 19) (.lit 2)) (.mul (.sub (.atom 19) (.lit 1)) (.atom 20))))))
      change AtomAt p (E^6*δ (δ (δ (δ (δ (X h)))))) ((120:ℕ):ResidueField O) ((d - ((5:ℕ):ResidueField O)) * ((d - ((4:ℕ):ResidueField O)) * ((d - ((3:ℕ):ResidueField O)) * ((d - ((2:ℕ):ResidueField O)) * ((d - ((1:ℕ):ResidueField O)) * A)))))
      simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,pow_one,mul_one,neg_neg,mul_neg,neg_mul] using x5
    · apply Witness.terms n (.atom 18) (.atom 22)
      change AtomAt p (E^1*torque h) t C
      simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,pow_one,mul_one,neg_neg,mul_neg,neg_mul] using z.ut
    · apply Witness.terms n (.neg (.atom 18)) (.mul (.sub (.atom 19) (.lit 1)) (.atom 22))
      change AtomAt p (E^2*δ (torque h)) (-t) ((d - ((1:ℕ):ResidueField O)) * C)
      simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,pow_one,mul_one,neg_neg,mul_neg,neg_mul] using v1
    · apply Witness.terms n (.mul (.lit 2) (.atom 18)) (.mul (.sub (.atom 19) (.lit 2)) (.mul (.sub (.atom 19) (.lit 1)) (.atom 22)))
      change AtomAt p (E^3*δ (δ (torque h))) (((2:ℕ):ResidueField O) * t) ((d - ((2:ℕ):ResidueField O)) * ((d - ((1:ℕ):ResidueField O)) * C))
      simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,pow_one,mul_one,neg_neg,mul_neg,neg_mul] using v2
    · apply Witness.terms n (.mul (.neg (.lit 6)) (.atom 18)) (.mul (.sub (.atom 19) (.lit 3)) (.mul (.sub (.atom 19) (.lit 2)) (.mul (.sub (.atom 19) (.lit 1)) (.atom 22))))
      change AtomAt p (E^4*δ (δ (δ (torque h)))) ((-((6:ℕ):ResidueField O)) * t) ((d - ((3:ℕ):ResidueField O)) * ((d - ((2:ℕ):ResidueField O)) * ((d - ((1:ℕ):ResidueField O)) * C)))
      simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,pow_one,mul_one,neg_neg,mul_neg,neg_mul] using v3
    · apply Witness.terms n (.mul (.lit 24) (.atom 18)) (.mul (.sub (.atom 19) (.lit 4)) (.mul (.sub (.atom 19) (.lit 3)) (.mul (.sub (.atom 19) (.lit 2)) (.mul (.sub (.atom 19) (.lit 1)) (.atom 22)))))
      change AtomAt p (E^5*δ (δ (δ (δ (torque h))))) (((24:ℕ):ResidueField O) * t) ((d - ((4:ℕ):ResidueField O)) * ((d - ((3:ℕ):ResidueField O)) * ((d - ((2:ℕ):ResidueField O)) * ((d - ((1:ℕ):ResidueField O)) * C))))
      simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,pow_one,mul_one,neg_neg,mul_neg,neg_mul] using v4
    · apply Witness.terms n (.mul (.neg (.lit 120)) (.atom 18)) (.mul (.sub (.atom 19) (.lit 5)) (.mul (.sub (.atom 19) (.lit 4)) (.mul (.sub (.atom 19) (.lit 3)) (.mul (.sub (.atom 19) (.lit 2)) (.mul (.sub (.atom 19) (.lit 1)) (.atom 22))))))
      change AtomAt p (E^6*δ (δ (δ (δ (δ (torque h)))))) ((-((120:ℕ):ResidueField O)) * t) ((d - ((5:ℕ):ResidueField O)) * ((d - ((4:ℕ):ResidueField O)) * ((d - ((3:ℕ):ResidueField O)) * ((d - ((2:ℕ):ResidueField O)) * ((d - ((1:ℕ):ResidueField O)) * C)))))
      simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,pow_one,mul_one,neg_neg,mul_neg,neg_mul] using v5

  have eq : feed i=feed 29 := by
    unfold feed
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    rfl
  have ev : inputs h r E i=inputs h r E 29 := by
    have s : src i=src 29 := by unfold src;rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)];rfl
    have w : ord i=ord 29 := by unfold ord;rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)];rfl
    unfold inputs pt
    rw [w,s]
  rw [eq,ev]
  apply Witness.terms n (.mul (.neg (.lit 120)) (.atom 18)) (.mul (.sub (.atom 19) (.lit 5)) (.mul (.sub (.atom 19) (.lit 4)) (.mul (.sub (.atom 19) (.lit 3)) (.mul (.sub (.atom 19) (.lit 2)) (.mul (.sub (.atom 19) (.lit 1)) (.atom 22))))))
  change AtomAt p (E^6*δ (δ (δ (δ (δ (torque h)))))) ((-((120:ℕ):ResidueField O)) * t) ((d - ((5:ℕ):ResidueField O)) * ((d - ((4:ℕ):ResidueField O)) * ((d - ((3:ℕ):ResidueField O)) * ((d - ((2:ℕ):ResidueField O)) * ((d - ((1:ℕ):ResidueField O)) * C)))))
  simpa only [Nat.cast_ofNat,Nat.cast_one] using v5


end CommonTQ
end QSR.Integration.Ord.AxisField.Lower
