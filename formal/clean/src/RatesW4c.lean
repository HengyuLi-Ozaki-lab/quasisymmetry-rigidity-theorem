import JointCases148
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 140000000
set_option maxRecDepth 74000

namespace Transport4c

noncomputable def base (σ : ℕ → K) : K := σ 13*(σ 1)^2
noncomputable def calm (σ : ℕ → K) : K :=
  1 + 4*σ 9*σ 2*σ 10*σ 11 + σ 13*(σ 9*(σ 2)^2*(σ 10)^2*σ 1)
noncomputable def drift (σ : ℕ → K) : K :=
  (-1)*σ 0*σ 9*σ 2 + 2*(σ 9)^3*σ 10*(σ 2)^3 +
  (-2)*σ 9*σ 10*σ 2*(σ 11)^2 + (-2)*σ 9*σ 10*(σ 2)^2*σ 3 +
  σ 13*(σ 0*(σ 9)^2*(σ 10)^2*(σ 2)^3*σ 1)

structure Rates (σ : ℕ → K) (r : K) : Prop where
  a : r*δ (σ 9) = base σ*((-1)*σ 9*calm σ)
  d : r*δ (σ 10)+σ 10 = base σ*(σ 10*calm σ)
  w : r*δ (σ 11) = base σ*drift σ
  e : r*δ (base σ) = base σ*(1+base σ-coreP140.eval σ)
  g : r*δ (σ 1) = σ 1*(1+σ 1) +
    σ 1*(base σ*(1+calm σ)-σ 1*(coreX140.eval σ+coreV140.eval σ))

theorem rates {σ : ℕ → K} {r : K}
    (law : ∀ i : ℕ, i < 16 → r*δ (σ i) = (drive131 i).eval σ) :
    Rates σ r := by
  constructor
  · rw [law 9 (by decide)]
    norm_num [drive131,Form65.eval,base,calm]
    ring
  · rw [law 10 (by decide)]
    norm_num [drive131,Form65.eval,base,calm]
    ring
  · rw [law 11 (by decide)]
    norm_num [drive131,Form65.eval,base,drift]
    ring
  · have l : r*δ (base σ) = (r*δ (σ 13))*(σ 1)^2 + 2*σ 13*σ 1*(r*δ (σ 1)) := by
      unfold base
      rw [Derivation.leibniz,Derivation.leibniz_pow]
      simp only [smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,show 2-1=1 from rfl,pow_one]
      ring
    rw [l,law 13 (by decide),law 1 (by decide)]
    norm_num [drive131,Form65.eval,base,coreP140]
    ring
  · rw [law 1 (by decide),flowG_specW4b]
    unfold flowGW4b pulseW4b base calm
    ring

variable {σ : ℕ → K} {O : ValuationSubring K} {x y : K}

theorem jet_small (c : Base139 O σ) (m : y ∈ O)
    (p : Tiny134 O (σ 9*σ 13) (x-σ 9*σ 13*y)) : x/base σ ∈ O := by
  have g := c.gv.inv (neg_ne_zero.mpr one_ne_zero)
  have q := as_member p
  rw [sub_div,mul_div_cancel_left₀ _ (mul_ne_zero c.ng c.nz)] at q
  have t := O.add_mem _ _ q m
  rw [sub_add_cancel] at t
  have u := O.mul_mem _ _ (O.mul_mem _ _ t (c.mem 9)) (O.pow_mem (as_member g) 2)
  unfold base
  convert u using 1
  rw [div_mul_eq_div_div,inv_pow,← div_eq_mul_inv,mul_comm (σ 9) (σ 13),
    div_mul_eq_div_div,div_mul_cancel₀ _ c.ng]

theorem edge_small (c : Base139 O σ) (a : GraphZeroW4a O σ) : coreP140.eval σ/base σ ∈ O := by
  have j : rhoW4a σ ∈ O := O.mul_mem _ _ (c.mem 2) (c.mem 10)
  exact jet_small c (O.mul_mem _ _ j (O.add_mem _ _ j (c.mem 11))) a.1

theorem other_small (co : ConstantsIn O) (c : Base139 O σ) (a : GraphOneW4a O σ) :
    coreX140.eval σ/base σ ∈ O ∧ coreV140.eval σ/base σ ∈ O := by
  letI : CharZero (ResidueField O) := co.characteristic
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have j : rhoW4a σ ∈ O := O.mul_mem _ _ (c.mem 2) (c.mem 10)
  have b := jet_small c (y:=jetXW4a σ)
    (O.neg_mem _ (O.add_mem _ _ (force_mem140 c)
      (O.mul_mem _ _ (O.mul_mem _ _ (natCast_mem O.toSubring 6) j) (c.mem 11)))) a.1.1
  have t : Reduces O 2 2 := by simpa using coef136 co 2
  have z := O.mul_mem _ _ (as_member (t.inv two_ne_zero)) b
  rw [← mul_div_assoc,inv_mul_cancel_left₀ two_ne_zero] at z
  exact ⟨z,jet_small c (O.add_mem _ _ (force_mem140 c) (O.mul_mem _ _ j (c.mem 11))) a.1.2⟩

end Transport4c
end QSR.Integration.Ord.AxisField.Lower

