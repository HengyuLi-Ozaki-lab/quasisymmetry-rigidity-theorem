import FeedTL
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
namespace CommonTL
open FaceZ





open CommonTF (coeff frame_x)
open Time0s Time0t CommonTB EndW0r FastGe
variable {E ρ : K} {χ t A C : ResidueField O} {p : Panel h O ρ 1}
noncomputable def feedOne (i : ℕ) : FastGe.Dual :=
  if i=0 then .ofTerms (.lit 0) (.lit 1) else if i=1 then .ofTerms (.atom 17) (.mul (.mul (.lit 2) (.atom 17)) (.atom 20)) else
  if i≤16 then .ofTerms (.atom i) (.lit 0) else
  if i=17 then .ofTerms (.lit 1) (.lit 0) else
  if i=18 then .ofTerms (.neg (.lit 1)) (.atom 20) else
  if i=19 then .ofTerms (.lit 1) (.mul (.sub (.lit 1) (.lit 1)) (.atom 20)) else
  if i=20 then .ofTerms (.neg (.lit 2)) (.mul (.sub (.lit 1) (.lit 2)) (.mul (.sub (.lit 1) (.lit 1)) (.atom 20))) else
  if i=21 then .ofTerms (.lit 6) (.mul (.sub (.lit 1) (.lit 3)) (.mul (.sub (.lit 1) (.lit 2)) (.mul (.sub (.lit 1) (.lit 1)) (.atom 20)))) else
  if i=22 then .ofTerms (.neg (.lit 24)) (.mul (.sub (.lit 1) (.lit 4)) (.mul (.sub (.lit 1) (.lit 3)) (.mul (.sub (.lit 1) (.lit 2)) (.mul (.sub (.lit 1) (.lit 1)) (.atom 20))))) else
  if i=23 then .ofTerms (.lit 120) (.mul (.sub (.lit 1) (.lit 5)) (.mul (.sub (.lit 1) (.lit 4)) (.mul (.sub (.lit 1) (.lit 3)) (.mul (.sub (.lit 1) (.lit 2)) (.mul (.sub (.lit 1) (.lit 1)) (.atom 20)))))) else
  if i=24 then .ofTerms (.atom 18) (.atom 22) else
  if i=25 then .ofTerms (.neg (.atom 18)) (.mul (.sub (.lit 1) (.lit 1)) (.atom 22)) else
  if i=26 then .ofTerms (.mul (.lit 2) (.atom 18)) (.mul (.sub (.lit 1) (.lit 2)) (.mul (.sub (.lit 1) (.lit 1)) (.atom 22))) else
  if i=27 then .ofTerms (.mul (.neg (.lit 6)) (.atom 18)) (.mul (.sub (.lit 1) (.lit 3)) (.mul (.sub (.lit 1) (.lit 2)) (.mul (.sub (.lit 1) (.lit 1)) (.atom 22)))) else
  if i=28 then .ofTerms (.mul (.lit 24) (.atom 18)) (.mul (.sub (.lit 1) (.lit 4)) (.mul (.sub (.lit 1) (.lit 3)) (.mul (.sub (.lit 1) (.lit 2)) (.mul (.sub (.lit 1) (.lit 1)) (.atom 22))))) else
  .ofTerms (.mul (.neg (.lit 120)) (.atom 18)) (.mul (.sub (.lit 1) (.lit 5)) (.mul (.sub (.lit 1) (.lit 4)) (.mul (.sub (.lit 1) (.lit 3)) (.mul (.sub (.lit 1) (.lit 2)) (.mul (.sub (.lit 1) (.lit 1)) (.atom 22))))))

theorem Flight.transferOne (z : Flight p E 1 χ t A (2*χ*A) C) (r : Remaining) (i : ℕ) :
    Tracks p (symbols p r 1 χ t A (2*χ*A) C) (inputs h r E i) (feedOne i) := by
  let σ := symbols p r 1 χ t A (2*χ*A) C
  have n : basis σ≠0 := symbols_ne p r 1 χ t A (2*χ*A) C
  have param (k : ℕ) (l : 2≤k) (u : k≤16) :
      Tracks p σ (inputs h r E k) (feedOne k) := by
    have v : σ k=putConstant p.co (coeff m r k) := by
      unfold σ symbols
      rw [if_neg (by omega), if_pos u]
    have eq : inputs h r E k=turn (coeff m r k) := by
      have t : (ord k).x=0 := by interval_cases k <;> rfl
      unfold inputs pt
      rw [t,pow_zero,one_mul]
      interval_cases k <;> rfl
    rw [eq]
    unfold feedOne
    rw [if_neg (by omega),if_neg (by omega),if_pos u]
    apply Tracks.terms n
    change Jet p _ (σ k) (↑(0:ℕ))
    rw [Nat.cast_zero,v]
    exact p.const _
  obtain ⟨x1,x2,x3,x4,x5⟩ := ladder z.toReader (frame_x h) z.ux
  obtain ⟨v1,v2,v3,v4,v5⟩ := ladder z.toReader (torsion_mem h) z.ut
  by_cases l : 2 ≤ i ∧ i≤16
  · exact param i l.1 l.2
  by_cases q : i≤29
  · interval_cases i <;> try omega
    · apply Tracks.terms n (.lit 0) (.lit 1)
      change Jet p (E^1*↑(1:ℕ)) ((0:ℕ):ResidueField O) ((1:ℕ):ResidueField O)
      simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,pow_one,mul_one,neg_neg,mul_neg,neg_mul] using z.base
    · apply Tracks.terms n (.atom 17) (.mul (.mul (.lit 2) (.atom 17)) (.atom 20))
      change Jet p (E^2*k h^2) χ ((((2:ℕ):ResidueField O) * χ) * A)
      simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,pow_one,mul_one,neg_neg,mul_neg,neg_mul] using z.uu
    · apply Tracks.terms n (.lit 1) (.lit 0)
      change Jet p (E^1*W h) ((1:ℕ):ResidueField O) ((0:ℕ):ResidueField O)
      simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,pow_one,mul_one,neg_neg,mul_neg,neg_mul] using z.w
    · apply Tracks.terms n (.neg (.lit 1)) (.atom 20)
      change Jet p (E^1*X h) (-((1:ℕ):ResidueField O)) A
      simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,pow_one,mul_one,neg_neg,mul_neg,neg_mul] using z.ux
    · apply Tracks.terms n (.lit 1) (.mul (.sub (.lit 1) (.lit 1)) (.atom 20))
      change Jet p (E^2*δ (X h)) ((1:ℕ):ResidueField O) ((((1:ℕ):ResidueField O) - ((1:ℕ):ResidueField O)) * A)
      simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,pow_one,mul_one,neg_neg,mul_neg,neg_mul] using x1
    · apply Tracks.terms n (.neg (.lit 2)) (.mul (.sub (.lit 1) (.lit 2)) (.mul (.sub (.lit 1) (.lit 1)) (.atom 20)))
      change Jet p (E^3*δ (δ (X h))) (-((2:ℕ):ResidueField O)) ((((1:ℕ):ResidueField O) - ((2:ℕ):ResidueField O)) * ((((1:ℕ):ResidueField O) - ((1:ℕ):ResidueField O)) * A))
      simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,pow_one,mul_one,neg_neg,mul_neg,neg_mul] using x2
    · apply Tracks.terms n (.lit 6) (.mul (.sub (.lit 1) (.lit 3)) (.mul (.sub (.lit 1) (.lit 2)) (.mul (.sub (.lit 1) (.lit 1)) (.atom 20))))
      change Jet p (E^4*δ (δ (δ (X h)))) ((6:ℕ):ResidueField O) ((((1:ℕ):ResidueField O) - ((3:ℕ):ResidueField O)) * ((((1:ℕ):ResidueField O) - ((2:ℕ):ResidueField O)) * ((((1:ℕ):ResidueField O) - ((1:ℕ):ResidueField O)) * A)))
      simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,pow_one,mul_one,neg_neg,mul_neg,neg_mul] using x3
    · apply Tracks.terms n (.neg (.lit 24)) (.mul (.sub (.lit 1) (.lit 4)) (.mul (.sub (.lit 1) (.lit 3)) (.mul (.sub (.lit 1) (.lit 2)) (.mul (.sub (.lit 1) (.lit 1)) (.atom 20)))))
      change Jet p (E^5*δ (δ (δ (δ (X h))))) (-((24:ℕ):ResidueField O)) ((((1:ℕ):ResidueField O) - ((4:ℕ):ResidueField O)) * ((((1:ℕ):ResidueField O) - ((3:ℕ):ResidueField O)) * ((((1:ℕ):ResidueField O) - ((2:ℕ):ResidueField O)) * ((((1:ℕ):ResidueField O) - ((1:ℕ):ResidueField O)) * A))))
      simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,pow_one,mul_one,neg_neg,mul_neg,neg_mul] using x4
    · apply Tracks.terms n (.lit 120) (.mul (.sub (.lit 1) (.lit 5)) (.mul (.sub (.lit 1) (.lit 4)) (.mul (.sub (.lit 1) (.lit 3)) (.mul (.sub (.lit 1) (.lit 2)) (.mul (.sub (.lit 1) (.lit 1)) (.atom 20))))))
      change Jet p (E^6*δ (δ (δ (δ (δ (X h)))))) ((120:ℕ):ResidueField O) ((((1:ℕ):ResidueField O) - ((5:ℕ):ResidueField O)) * ((((1:ℕ):ResidueField O) - ((4:ℕ):ResidueField O)) * ((((1:ℕ):ResidueField O) - ((3:ℕ):ResidueField O)) * ((((1:ℕ):ResidueField O) - ((2:ℕ):ResidueField O)) * ((((1:ℕ):ResidueField O) - ((1:ℕ):ResidueField O)) * A)))))
      simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,pow_one,mul_one,neg_neg,mul_neg,neg_mul] using x5
    · apply Tracks.terms n (.atom 18) (.atom 22)
      change Jet p (E^1*torque h) t C
      simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,pow_one,mul_one,neg_neg,mul_neg,neg_mul] using z.ut
    · apply Tracks.terms n (.neg (.atom 18)) (.mul (.sub (.lit 1) (.lit 1)) (.atom 22))
      change Jet p (E^2*δ (torque h)) (-t) ((((1:ℕ):ResidueField O) - ((1:ℕ):ResidueField O)) * C)
      simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,pow_one,mul_one,neg_neg,mul_neg,neg_mul] using v1
    · apply Tracks.terms n (.mul (.lit 2) (.atom 18)) (.mul (.sub (.lit 1) (.lit 2)) (.mul (.sub (.lit 1) (.lit 1)) (.atom 22)))
      change Jet p (E^3*δ (δ (torque h))) (((2:ℕ):ResidueField O) * t) ((((1:ℕ):ResidueField O) - ((2:ℕ):ResidueField O)) * ((((1:ℕ):ResidueField O) - ((1:ℕ):ResidueField O)) * C))
      simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,pow_one,mul_one,neg_neg,mul_neg,neg_mul] using v2
    · apply Tracks.terms n (.mul (.neg (.lit 6)) (.atom 18)) (.mul (.sub (.lit 1) (.lit 3)) (.mul (.sub (.lit 1) (.lit 2)) (.mul (.sub (.lit 1) (.lit 1)) (.atom 22))))
      change Jet p (E^4*δ (δ (δ (torque h)))) ((-((6:ℕ):ResidueField O)) * t) ((((1:ℕ):ResidueField O) - ((3:ℕ):ResidueField O)) * ((((1:ℕ):ResidueField O) - ((2:ℕ):ResidueField O)) * ((((1:ℕ):ResidueField O) - ((1:ℕ):ResidueField O)) * C)))
      simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,pow_one,mul_one,neg_neg,mul_neg,neg_mul] using v3
    · apply Tracks.terms n (.mul (.lit 24) (.atom 18)) (.mul (.sub (.lit 1) (.lit 4)) (.mul (.sub (.lit 1) (.lit 3)) (.mul (.sub (.lit 1) (.lit 2)) (.mul (.sub (.lit 1) (.lit 1)) (.atom 22)))))
      change Jet p (E^5*δ (δ (δ (δ (torque h))))) (((24:ℕ):ResidueField O) * t) ((((1:ℕ):ResidueField O) - ((4:ℕ):ResidueField O)) * ((((1:ℕ):ResidueField O) - ((3:ℕ):ResidueField O)) * ((((1:ℕ):ResidueField O) - ((2:ℕ):ResidueField O)) * ((((1:ℕ):ResidueField O) - ((1:ℕ):ResidueField O)) * C))))
      simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,pow_one,mul_one,neg_neg,mul_neg,neg_mul] using v4
    · apply Tracks.terms n (.mul (.neg (.lit 120)) (.atom 18)) (.mul (.sub (.lit 1) (.lit 5)) (.mul (.sub (.lit 1) (.lit 4)) (.mul (.sub (.lit 1) (.lit 3)) (.mul (.sub (.lit 1) (.lit 2)) (.mul (.sub (.lit 1) (.lit 1)) (.atom 22))))))
      change Jet p (E^6*δ (δ (δ (δ (δ (torque h)))))) ((-((120:ℕ):ResidueField O)) * t) ((((1:ℕ):ResidueField O) - ((5:ℕ):ResidueField O)) * ((((1:ℕ):ResidueField O) - ((4:ℕ):ResidueField O)) * ((((1:ℕ):ResidueField O) - ((3:ℕ):ResidueField O)) * ((((1:ℕ):ResidueField O) - ((2:ℕ):ResidueField O)) * ((((1:ℕ):ResidueField O) - ((1:ℕ):ResidueField O)) * C)))))
      simpa only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,pow_one,mul_one,neg_neg,mul_neg,neg_mul] using v5

  have eq : feedOne i=feedOne 29 := by
    unfold feedOne
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    rfl
  have ev : inputs h r E i=inputs h r E 29 := by
    have s : src i=src 29 := by unfold src;rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)];rfl
    have w : ord i=ord 29 := by unfold ord;rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)];rfl
    unfold inputs pt
    rw [w,s]
  rw [eq,ev]
  apply Tracks.terms n (.mul (.neg (.lit 120)) (.atom 18)) (.mul (.sub (.lit 1) (.lit 5)) (.mul (.sub (.lit 1) (.lit 4)) (.mul (.sub (.lit 1) (.lit 3)) (.mul (.sub (.lit 1) (.lit 2)) (.mul (.sub (.lit 1) (.lit 1)) (.atom 22))))))
  change Jet p (E^6*δ (δ (δ (δ (δ (torque h)))))) ((-((120:ℕ):ResidueField O)) * t) ((((1:ℕ):ResidueField O) - ((5:ℕ):ResidueField O)) * ((((1:ℕ):ResidueField O) - ((4:ℕ):ResidueField O)) * ((((1:ℕ):ResidueField O) - ((3:ℕ):ResidueField O)) * ((((1:ℕ):ResidueField O) - ((2:ℕ):ResidueField O)) * ((((1:ℕ):ResidueField O) - ((1:ℕ):ResidueField O)) * C)))))
  simpa only [Nat.cast_ofNat,Nat.cast_one] using v5

end CommonTL
end QSR.Integration.Ord.AxisField.Lower
