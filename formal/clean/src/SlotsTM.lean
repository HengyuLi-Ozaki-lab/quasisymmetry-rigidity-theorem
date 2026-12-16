import MoveTM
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
namespace CommonTM
open FaceZ





open Time0s Time0t EndW0r CommonTB CommonTL
open CommonTF (Clock frame_x act)
variable {r : Remaining} {E ρ x : K} {χ : ℂ}
variable {d v y : ResidueField O} {p : Panel h O ρ d}

noncomputable def slots (h : Ready u m) (r : Remaining) (χ : ℂ) (U : K) (x : ℕ → K)
    (i : ℕ) : K :=
  if i=0 then eps h else if i=1 then U else if i≤16 then turn (CommonTF.coeff m r i) else
  if i=17 then turn χ else if i≤23 then x (i-18) else rawT h (i-24)

theorem slotbound (s : Site h r O χ) {U : K} {x : ℕ → K}
    (u : U∈O) (v : ∀ i, x i∈O) (i : ℕ) : slots h r χ U x i∈O := by
  unfold slots
  split_ifs
  · exact as_member s.clock.se
  · exact u
  · exact s.co _
  · exact s.co _
  · exact v _
  exact (s.t_mem _).2

theorem member {σ : ℕ → K} (ok : ∀ i, σ i∈O) (z : Expr68) :
    z.read σ∈O := by
  induction z with
  | atom i => exact ok i
  | lit n => exact natCast_mem O.toSubring _
  | neg _ ih => exact O.toSubring.neg_mem ih
  | add _ _ a b => exact O.toSubring.add_mem a b
  | mul _ _ a b => exact O.toSubring.mul_mem a b
  | pow _ n a => exact O.pow_mem a n

noncomputable def firstSrc (i : ℕ) : Expr68 :=
    if i=0 then (.atom 0) else
    if i=1 then (.atom 1) else
    if i=2 then (.atom 2) else
    if i=3 then (.atom 3) else
    if i=4 then (.atom 4) else
    if i=5 then (.atom 5) else
    if i=6 then (.atom 6) else
    if i=7 then (.lit 0) else
    if i=8 then (.atom 8) else
    if i=9 then (.atom 9) else
    if i=10 then (.atom 10) else
    if i=11 then (.atom 11) else
    if i=12 then (.atom 12) else
    if i=13 then (.atom 13) else
    if i=14 then (.atom 14) else
    if i=15 then (.atom 15) else
    if i=16 then (.atom 16) else
    if i=17 then (.lit 1) else
    if i=18 then (.atom 18) else
    if i=19 then (.atom 19) else
    if i=20 then (.atom 20) else
    if i=21 then (.atom 21) else
    if i=22 then (.atom 22) else
    if i=23 then (.atom 23) else
    if i=24 then (.mul (.atom 0) (.atom 24)) else
    if i=25 then (.mul (.atom 0) (.atom 25)) else
    if i=26 then (.mul (.atom 0) (.atom 26)) else
    if i=27 then (.mul (.atom 0) (.atom 27)) else
    if i=28 then (.mul (.atom 0) (.atom 28)) else (.mul (.atom 0) (.atom 29))

noncomputable def firstSlots (h : Ready u m) (r : Remaining) (χ : ℂ) :=
  slots h r χ (rawU h) (rawX h)

theorem firstMatch (s : Site h r O χ) :
    inputs h r (eps h) = fun i => (firstSrc i).read (firstSlots h r χ) := by
  funext i
  let E₁ := eps h
  
  by_cases q : i≤29
  · interval_cases i
    · change E₁^1*↑(1:ℕ)=E₁
      rw [pow_one,Nat.cast_one,mul_one]
    · rfl
    · change E₁^0*turn (CommonTF.coeff m r 2)=turn (CommonTF.coeff m r 2)
      rw [pow_zero,one_mul]
    · change E₁^0*turn (CommonTF.coeff m r 3)=turn (CommonTF.coeff m r 3)
      rw [pow_zero,one_mul]
    · change E₁^0*turn (CommonTF.coeff m r 4)=turn (CommonTF.coeff m r 4)
      rw [pow_zero,one_mul]
    · change E₁^0*turn (CommonTF.coeff m r 5)=turn (CommonTF.coeff m r 5)
      rw [pow_zero,one_mul]
    · change E₁^0*turn (CommonTF.coeff m r 6)=turn (CommonTF.coeff m r 6)
      rw [pow_zero,one_mul]
    · change E₁^0*realInclusion (r.p₂ 1)=((0:ℕ):K)
      rw [pow_zero,one_mul,s.q,map_zero,Nat.cast_zero]
    · change E₁^0*turn (CommonTF.coeff m r 8)=turn (CommonTF.coeff m r 8)
      rw [pow_zero,one_mul]
    · change E₁^0*turn (CommonTF.coeff m r 9)=turn (CommonTF.coeff m r 9)
      rw [pow_zero,one_mul]
    · change E₁^0*turn (CommonTF.coeff m r 10)=turn (CommonTF.coeff m r 10)
      rw [pow_zero,one_mul]
    · change E₁^0*turn (CommonTF.coeff m r 11)=turn (CommonTF.coeff m r 11)
      rw [pow_zero,one_mul]
    · change E₁^0*turn (CommonTF.coeff m r 12)=turn (CommonTF.coeff m r 12)
      rw [pow_zero,one_mul]
    · change E₁^0*turn (CommonTF.coeff m r 13)=turn (CommonTF.coeff m r 13)
      rw [pow_zero,one_mul]
    · change E₁^0*turn (CommonTF.coeff m r 14)=turn (CommonTF.coeff m r 14)
      rw [pow_zero,one_mul]
    · change E₁^0*turn (CommonTF.coeff m r 15)=turn (CommonTF.coeff m r 15)
      rw [pow_zero,one_mul]
    · change E₁^0*turn (CommonTF.coeff m r 16)=turn (CommonTF.coeff m r 16)
      rw [pow_zero,one_mul]
    · change E₁^1*W h=↑(1:ℕ)
      rw [pow_one,Nat.cast_one]
      exact s.part
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · change E₁^(0+1)*δ^[0] (torque h)=E₁*(E₁^0*δ^[0] (torque h))
      rw [pow_succ',mul_assoc]
    · change E₁^(1+1)*δ^[1] (torque h)=E₁*(E₁^1*δ^[1] (torque h))
      rw [pow_succ',mul_assoc]
    · change E₁^(2+1)*δ^[2] (torque h)=E₁*(E₁^2*δ^[2] (torque h))
      rw [pow_succ',mul_assoc]
    · change E₁^(3+1)*δ^[3] (torque h)=E₁*(E₁^3*δ^[3] (torque h))
      rw [pow_succ',mul_assoc]
    · change E₁^(4+1)*δ^[4] (torque h)=E₁*(E₁^4*δ^[4] (torque h))
      rw [pow_succ',mul_assoc]
    · change E₁^(5+1)*δ^[5] (torque h)=E₁*(E₁^5*δ^[5] (torque h))
      rw [pow_succ',mul_assoc]
  have e : firstSrc i=firstSrc 29 := by unfold firstSrc;rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)];rfl
  have v : inputs h r (eps h) i=inputs h r (eps h) 29 := by
    have a : src i=src 29 := by unfold src;rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)];rfl
    have b : ord i=ord 29 := by unfold ord;rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)];rfl
    unfold inputs pt
    rw [a,b]
  rw [e,v]
  change E₁^(5+1)*δ^[5] (torque h)=E₁*(E₁^5*δ^[5] (torque h))
  rw [pow_succ',mul_assoc]
noncomputable def secondSrc (i : ℕ) : Expr68 :=
    if i=0 then (.atom 0) else
    if i=1 then (.add (.atom 17) (.mul (.pow (.atom 0) 2) (.atom 1))) else
    if i=2 then (.atom 2) else
    if i=3 then (.atom 3) else
    if i=4 then (.atom 4) else
    if i=5 then (.atom 5) else
    if i=6 then (.atom 6) else
    if i=7 then (.lit 0) else
    if i=8 then (.atom 8) else
    if i=9 then (.atom 9) else
    if i=10 then (.atom 10) else
    if i=11 then (.atom 11) else
    if i=12 then (.atom 12) else
    if i=13 then (.atom 13) else
    if i=14 then (.atom 14) else
    if i=15 then (.atom 15) else
    if i=16 then (.atom 16) else
    if i=17 then (.lit 1) else
    if i=18 then (.add (.neg (.lit 1)) (.mul (.pow (.atom 0) 2) (.atom 18))) else
    if i=19 then (.add (.lit 1) (.mul (.pow (.atom 0) 2) (.atom 19))) else
    if i=20 then (.add (.neg (.lit 2)) (.mul (.pow (.atom 0) 2) (.atom 20))) else
    if i=21 then (.add (.lit 6) (.mul (.pow (.atom 0) 2) (.atom 21))) else
    if i=22 then (.add (.neg (.lit 24)) (.mul (.pow (.atom 0) 2) (.atom 22))) else
    if i=23 then (.add (.lit 120) (.mul (.pow (.atom 0) 2) (.atom 23))) else
    if i=24 then (.mul (.atom 0) (.atom 24)) else
    if i=25 then (.mul (.atom 0) (.atom 25)) else
    if i=26 then (.mul (.atom 0) (.atom 26)) else
    if i=27 then (.mul (.atom 0) (.atom 27)) else
    if i=28 then (.mul (.atom 0) (.atom 28)) else (.mul (.atom 0) (.atom 29))

noncomputable def secondSlots (h : Ready u m) (r : Remaining) (χ : ℂ) :=
  slots h r χ (corrU h χ) (corrX h)

theorem secondMatch (s : Site h r O χ) :
    inputs h r (eps h) = fun i => (secondSrc i).read (secondSlots h r χ) := by
  funext i
  let E₁ := eps h
  have ne := s.clock.ne
  by_cases q : i≤29
  · interval_cases i
    · change E₁^1*↑(1:ℕ)=E₁
      rw [pow_one,Nat.cast_one,mul_one]
    · change rawU h=turn χ+E₁^2*corrU h χ
      dsimp only [E₁,corrU]
      rw [mul_div_cancel₀ _ (pow_ne_zero 2 ne)]
      ring
    · change E₁^0*turn (CommonTF.coeff m r 2)=turn (CommonTF.coeff m r 2)
      rw [pow_zero,one_mul]
    · change E₁^0*turn (CommonTF.coeff m r 3)=turn (CommonTF.coeff m r 3)
      rw [pow_zero,one_mul]
    · change E₁^0*turn (CommonTF.coeff m r 4)=turn (CommonTF.coeff m r 4)
      rw [pow_zero,one_mul]
    · change E₁^0*turn (CommonTF.coeff m r 5)=turn (CommonTF.coeff m r 5)
      rw [pow_zero,one_mul]
    · change E₁^0*turn (CommonTF.coeff m r 6)=turn (CommonTF.coeff m r 6)
      rw [pow_zero,one_mul]
    · change E₁^0*realInclusion (r.p₂ 1)=((0:ℕ):K)
      rw [pow_zero,one_mul,s.q,map_zero,Nat.cast_zero]
    · change E₁^0*turn (CommonTF.coeff m r 8)=turn (CommonTF.coeff m r 8)
      rw [pow_zero,one_mul]
    · change E₁^0*turn (CommonTF.coeff m r 9)=turn (CommonTF.coeff m r 9)
      rw [pow_zero,one_mul]
    · change E₁^0*turn (CommonTF.coeff m r 10)=turn (CommonTF.coeff m r 10)
      rw [pow_zero,one_mul]
    · change E₁^0*turn (CommonTF.coeff m r 11)=turn (CommonTF.coeff m r 11)
      rw [pow_zero,one_mul]
    · change E₁^0*turn (CommonTF.coeff m r 12)=turn (CommonTF.coeff m r 12)
      rw [pow_zero,one_mul]
    · change E₁^0*turn (CommonTF.coeff m r 13)=turn (CommonTF.coeff m r 13)
      rw [pow_zero,one_mul]
    · change E₁^0*turn (CommonTF.coeff m r 14)=turn (CommonTF.coeff m r 14)
      rw [pow_zero,one_mul]
    · change E₁^0*turn (CommonTF.coeff m r 15)=turn (CommonTF.coeff m r 15)
      rw [pow_zero,one_mul]
    · change E₁^0*turn (CommonTF.coeff m r 16)=turn (CommonTF.coeff m r 16)
      rw [pow_zero,one_mul]
    · change E₁^1*W h=↑(1:ℕ)
      rw [pow_one,Nat.cast_one]
      exact s.part
    · change rawX h 0=(-↑(1:ℕ):K)+E₁^2*corrX h 0
      dsimp only [E₁,corrX]
      rw [mul_div_cancel₀ _ (pow_ne_zero 2 ne)]
      have c : seed K 0=(-↑(1:ℕ):K) := by
        change (-1)=(-↑(1:ℕ):K)
        norm_num
      rw [c]
      ring
    · change rawX h 1=(↑(1:ℕ):K)+E₁^2*corrX h 1
      dsimp only [E₁,corrX]
      rw [mul_div_cancel₀ _ (pow_ne_zero 2 ne)]
      have c : seed K 1=(↑(1:ℕ):K) := by
        change (-↑(1:ℕ)*(-1))=(↑(1:ℕ):K)
        norm_num
      rw [c]
      ring
    · change rawX h 2=(-↑(2:ℕ):K)+E₁^2*corrX h 2
      dsimp only [E₁,corrX]
      rw [mul_div_cancel₀ _ (pow_ne_zero 2 ne)]
      have c : seed K 2=(-↑(2:ℕ):K) := by
        change (-↑(2:ℕ)*(-↑(1:ℕ)*(-1)))=(-↑(2:ℕ):K)
        norm_num
      rw [c]
      ring
    · change rawX h 3=(↑(6:ℕ):K)+E₁^2*corrX h 3
      dsimp only [E₁,corrX]
      rw [mul_div_cancel₀ _ (pow_ne_zero 2 ne)]
      have c : seed K 3=(↑(6:ℕ):K) := by
        change (-↑(3:ℕ)*(-↑(2:ℕ)*(-↑(1:ℕ)*(-1))))=(↑(6:ℕ):K)
        norm_num
      rw [c]
      ring
    · change rawX h 4=(-↑(24:ℕ):K)+E₁^2*corrX h 4
      dsimp only [E₁,corrX]
      rw [mul_div_cancel₀ _ (pow_ne_zero 2 ne)]
      have c : seed K 4=(-↑(24:ℕ):K) := by
        change (-↑(4:ℕ)*(-↑(3:ℕ)*(-↑(2:ℕ)*(-↑(1:ℕ)*(-1)))))=(-↑(24:ℕ):K)
        norm_num
      rw [c]
      ring
    · change rawX h 5=(↑(120:ℕ):K)+E₁^2*corrX h 5
      dsimp only [E₁,corrX]
      rw [mul_div_cancel₀ _ (pow_ne_zero 2 ne)]
      have c : seed K 5=(↑(120:ℕ):K) := by
        change (-↑(5:ℕ)*(-↑(4:ℕ)*(-↑(3:ℕ)*(-↑(2:ℕ)*(-↑(1:ℕ)*(-1))))))=(↑(120:ℕ):K)
        norm_num
      rw [c]
      ring
    · change E₁^(0+1)*δ^[0] (torque h)=E₁*(E₁^0*δ^[0] (torque h))
      rw [pow_succ',mul_assoc]
    · change E₁^(1+1)*δ^[1] (torque h)=E₁*(E₁^1*δ^[1] (torque h))
      rw [pow_succ',mul_assoc]
    · change E₁^(2+1)*δ^[2] (torque h)=E₁*(E₁^2*δ^[2] (torque h))
      rw [pow_succ',mul_assoc]
    · change E₁^(3+1)*δ^[3] (torque h)=E₁*(E₁^3*δ^[3] (torque h))
      rw [pow_succ',mul_assoc]
    · change E₁^(4+1)*δ^[4] (torque h)=E₁*(E₁^4*δ^[4] (torque h))
      rw [pow_succ',mul_assoc]
    · change E₁^(5+1)*δ^[5] (torque h)=E₁*(E₁^5*δ^[5] (torque h))
      rw [pow_succ',mul_assoc]
  have e : secondSrc i=secondSrc 29 := by unfold secondSrc;rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)];rfl
  have v : inputs h r (eps h) i=inputs h r (eps h) 29 := by
    have a : src i=src 29 := by unfold src;rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)];rfl
    have b : ord i=ord 29 := by unfold ord;rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)];rfl
    unfold inputs pt
    rw [a,b]
  rw [e,v]
  change E₁^(5+1)*δ^[5] (torque h)=E₁*(E₁^5*δ^[5] (torque h))
  rw [pow_succ',mul_assoc]
end CommonTM
end QSR.Integration.Ord.AxisField.Lower
