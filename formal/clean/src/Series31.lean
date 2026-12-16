import SeriesSolve31

/-! Rationality of the actual contracted third-order rows. With the
fourth derivative fixed, all variable divisors in the contractions are
powers of the nonzero curvature. The stronger lemmas allow any fixed z. -/
noncomputable section
namespace QSR.Integration.Ord.JetWeight
open Lead

theorem rat_dwCoeff {t₁ t₂ t₃ : Jet → ℝ} (h₁ : Rat 2 t₁) (h₂ : Rat 2 t₂) (h₃ : Rat 2 t₃) :
    Rat 2 (fun s => dwCoeff (k s.1) (j s.1) (d s.1) (e s.1) (t₁ s) (t₂ s) (t₃ s)) := by
  have first := (((Rat.const (-2)).mul Rat.k).mul Rat.d).mul h₁
  have second := ((((Rat.const 4).mul Rat.k).mul Rat.d).mul Rat.j).add
    (((Rat.const 2).mul (Rat.k.pow 2)).mul Rat.e)
  have quotient := ((Rat.const 6).mul Rat.d).div (Rat.k.pow 3) (fun _ hk => pow_ne_zero 3 hk)
  have third := (quotient.sub ((((Rat.const 6).mul Rat.k).mul Rat.d).mul (Rat.j.pow 2))).sub
    ((((Rat.const 6).mul (Rat.k.pow 2)).mul Rat.j).mul Rat.e)
  exact (first.add (second.mul h₂)).add (third.mul h₃)

theorem rat_dwPos {v₁ u₃ v₂ : Jet → ℝ} (h₁ : Rat 3 v₁) (h₂ : Rat 3 u₃) (h₃ : Rat 3 v₂) :
    Rat 3 (fun s => dwPos (k s.1) (j s.1) (d s.1) (e s.1) (v₁ s) (u₃ s) (v₂ s)) := by
  have quotient := ((Rat.const 3).mul Rat.d).div (Rat.k.pow 2) (fun _ hk => pow_ne_zero 2 hk)
  exact ((Rat.d.mul h₁).add (quotient.mul h₂)).sub
    (((Rat.const 3).mul ((Rat.d.mul Rat.j).add (Rat.k.mul Rat.e))).mul h₃)

theorem rat_cg_all (c : Coeff) (r : Remaining) (z : Pair) : Rat 2 (cg c r z) :=
  (rat_algebraic c r z).sub
    (rat_dwCoeff (rat_cp_t c r z 1) (rat_cp_t c r z 2) (rat_cp_t c r z 3))

theorem rat_cy_all (c : Coeff) (r : Remaining) (z : Pair) : Rat 3 (cy c r z) :=
  (rat_endRow c r z).sub
    (rat_dwPos (rat_cp_v c r z 1) (rat_cp_u c r z 3) (rat_cp_v c r z 2))

theorem rat_cg {c : Coeff} {r : Remaining} (_ha : c.a ≠ 0) : Rat 2 (cg c r 0) :=
  rat_cg_all c r 0

theorem rat_cy {c : Coeff} {r : Remaining} (_ha : c.a ≠ 0) : Rat 3 (cy c r 0) :=
  rat_cy_all c r 0

end QSR.Integration.Ord.JetWeight
