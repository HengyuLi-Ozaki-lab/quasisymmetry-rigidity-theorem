import Close134
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 68000000
set_option maxRecDepth 64000


variable {Ω : Set V} {B₀ u : Target.Field} {Ψ : Scalar} {m : Mark Ω B₀ Ψ}
variable (h : Ready u m) {O : ValuationSubring K} {η ρ s : K}
    {σ : ℕ → K} {aa d : ResidueField O}

theorem ratios134 {x z : K} (nz : z ≠ 0) :
    ∃ (s : K) (α β : ResidueField O),
    Reduces O (x/s) α ∧ Reduces O (z/s) β ∧ (α=1 ∨ β=1) := by
  by_cases m : x/z ∈ O
  · exact ⟨z,_,1,Reduces.self (⟨_,m⟩:O),by rw [div_self nz]; exact Reduces.one O,.inr rfl⟩
  have n : x ≠ 0 := by
    intro e
    apply m
    rw [e,zero_div]
    exact O.zero_mem
  have mg := (O.mem_or_inv_mem _).resolve_left m
  rw [inv_div] at mg
  exact ⟨x,1,_,by rw [div_self n]; exact Reduces.one O,Reduces.self (⟨_,mg⟩:O),.inl rfl⟩

theorem transverse134 (co : ConstantsIn O) {α β : ResidueField O}
    (rx : Reduces O (σ 12/s) α) (rz : Reduces O (σ 13/s) β)
    (sx : Reduces O (σ 12) 0) (rv : Reduces O (σ 14) (-1)) (unit : α=1 ∨ β=1)
    (cc : Tiny134 O s (c134.eval σ)) (sc : Tiny134 O s (scalar134.eval σ)) : False := by
  letI : CharZero (ResidueField O) := co.characteristic
  have r2 : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have r11 : Reduces O 11 11 := by simpa only [map_ofNat] using co.specialize (11:ℂ)
  have r22 : Reduces O 22 22 := by simpa only [map_ofNat] using co.specialize (22:ℂ)
  have r32 : Reduces O 32 32 := by simpa only [map_ofNat] using co.specialize (32:ℂ)
  change Reduces O ((σ 13*(((11:ℤ):K)+((32:ℤ):K)*σ 12) +
    σ 12*(((1:ℤ):K)+((2:ℤ):K)*σ 12))/s) 0 at cc
  rw [Int.cast_ofNat,Int.cast_ofNat,Int.cast_one,Int.cast_ofNat,
    add_div,← div_mul_eq_mul_div,← div_mul_eq_mul_div] at cc
  have e := ((rz.mul (r11.add (r32.mul sx))).add
    (rx.mul ((Reduces.one O).add (r2.mul sx)))).unique cc
  change Reduces O ((σ 12+(((22:ℤ):K)*σ 14+((1:ℤ):K))*σ 13)/s) 0 at sc
  rw [Int.cast_ofNat,Int.cast_one,add_div,mul_div_assoc] at sc
  have f := (rx.add (((r22.mul rv).add (Reduces.one O)).mul rz)).unique sc
  have ez : β=0 := by linear_combination (1/32)*e - (1/32)*f
  have ex : α=0 := by rw [ez,mul_zero,add_zero] at f; exact f
  rcases unit with y|y
  · exact one_ne_zero (y.symm.trans ex)
  · exact one_ne_zero (y.symm.trans ez)

end QSR.Integration.Ord.AxisField.Lower
