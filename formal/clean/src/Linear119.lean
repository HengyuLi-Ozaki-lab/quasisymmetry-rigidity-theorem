import Small119
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 36000000
set_option maxRecDepth 16000

variable {Ω : Set V} {B₀ u : Target.Field} {Ψ : Scalar} {m : Mark Ω B₀ Ψ}
variable (h : Ready u m) {O : ValuationSubring K} {η : K}

variable {h} {Z ρ E G X : K}
theorem Slow114.spin119 {j : ℕ} {d : ResidueField O} (p : Slow114 h O X)
    (nz : Z ≠ 0) (clock : ρ*δ Z=Z) (mz : Z ∈ intrinsic h)
    (iz : Reduces O (1/Z) 0) (sr : Reduces O (ρ/E) 0)
    (ng : G ≠ 0) (rg : Reduces O G 0)
    (mg : G ∈ intrinsic h) (dg : Reduces O ((ρ*δ G-G)/E) d) :
    Shift114 h O ρ E G (j:K) (X/Z^(j+1)*G) := by
  have mode := p.mode nz clock mz iz sr rg (Nat.succ_ne_zero j)
  exact mode.mul ng mg (by rw [div_self ng];exact Reduces.one O) dg (by push_cast <;> rfl)

variable (h)
theorem linear119 (co : ConstantsIn O)
    {ρ E G Z J I T U V P H F X Y q R S M N : K} {v d μ : ResidueField O}
    (nz : Z ≠ 0) (clock : ρ*δ Z=Z) (mz : Z ∈ intrinsic h)
    (iz : Reduces O (1/Z) 0) (sr : Reduces O (ρ/E) 0)
    (ng : G ≠ 0) (rg : Reduces O G 0)
    (mg : G ∈ intrinsic h) (dg : Reduces O ((ρ*δ G-G)/E) d)
    (jy : Reduces O (J/Z*G/E) 0) (tiny : Reduces O (G^2/E) μ)
    (rt : Reduces O T 0) (ru : Reduces O U 0) (sv : Reduces O (V/G) v)
    (si : Slow114 h O I)
    (sx : Slow114 h O X) (sy : Slow114 h O Y) (sq : Slow114 h O q)
    (sr0 : Slow114 h O R) (ss : Slow114 h O S) (sm : Slow114 h O M) (sn : Slow114 h O N)
    (ep : P=2*(X-I*Y)/Z*G+2*(X+I*Y)/Z*(J/Z)*G+4*q/Z^2*G)
    (eh : H=2*(-I)*(R-I*S)/Z*G+2*(-I)*(R+I*S)/Z*(J/Z)*G*T)
    (eg : F=2*(M-I*N)/Z*G*V+2*(M+I*N)/Z*(J/Z)*G*U) :
    ∃ p₀ p₁ h₀, Shift114 h O ρ E G 0 p₀ ∧ Shift114 h O ρ E G 1 p₁ ∧
      Shift114 h O ρ E G 0 h₀ ∧ Reduces O ((P+(p₀+p₁))/E) 0 ∧
      Reduces O ((H+h₀)/E) 0 ∧ Reduces O (F/E) 0 := by
  have two : Slow114 h O 2 := slow_nat114 h co 2
  have four : Slow114 h O 4 := slow_nat114 h co 4
  have s0 : Slow114 h O (-(2*(X-I*Y))) := by
    rw [sub_eq_add_neg]
    exact (two.mul (sx.add (si.mul sy).neg)).neg
  have s1 := (four.mul sq).neg
  have sh : Slow114 h O (-(2*(-I)*(R-I*S))) := by
    rw [sub_eq_add_neg]
    exact ((two.mul si.neg).mul (sr0.add (si.mul ss).neg)).neg
  have p₀ := s0.spin119 (j:=0) nz clock mz iz sr ng rg mg dg
  have p₁ := s1.spin119 (j:=1) nz clock mz iz sr ng rg mg dg
  have h₀ := sh.spin119 (j:=0) nz clock mz iz sr ng rg mg dg
  have low {z : K} (sz : Slow114 h O z) : Reduces O (z/Z) 0 := by
    have x := (Reduces.self (⟨_,sz.ring⟩:O)).mul iz
    rw [mul_zero,mul_one_div] at x
    exact x
  have pp := (low (two.mul (sx.add (si.mul sy)))).mul jy
  have hh := ((low ((two.mul si.neg).mul (sr0.add (si.mul ss)))).mul jy).mul rt
  have gg := ((low (two.mul (sm.add (si.mul sn)))).mul jy).mul ru
  have xg : Slow114 h O (2*(M-I*N)) := by
    rw [sub_eq_add_neg]
    exact two.mul (sm.add (si.mul sn).neg)
  have vg := prod119 ng tiny (show Reduces O (G/G) 1 by
    rw [div_self ng]; exact Reduces.one O) sv
  simp only [Nat.cast_one, Nat.cast_zero, Nat.zero_add, one_add_one_eq_two] at p₀ p₁ h₀
  refine ⟨_,_,_,p₀,p₁,h₀,?_,?_,?_⟩
  · rw [ep]
    convert pp using 1 <;> ring
  · rw [eh]
    convert hh using 1 <;> ring
  · rw [eg]
    convert ((low xg).mul vg).add gg using 1 <;> ring


end QSR.Integration.Ord.AxisField.Lower


