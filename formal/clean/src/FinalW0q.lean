import CorrectW0q
import GeneratedW0q
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 18000000
set_option maxRecDepth 16000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

open RewriteW0q

private theorem rate_eqW0q {a b : Term55} {z : K}
    (rate : RewriteW0q.rate a = b) (eq : readW0q h r a = z) : readW0q h r b = δ z :=
  (congrArg (readW0q h r) rate.symm).trans ((rate_spec h r a).trans (congrArg δ eq))

private theorem der_zeroW0q {z : K} (eq : z=0) (n : ℕ) : δ^[n] z=0 := by
  induction n with
  | zero => exact eq
  | succ n ih => rw [Function.iterate_succ_apply',ih,map_zero]

theorem equalF2W0q : readW0q h r outF2W0q =
    FourN.readW0n h r rawF2W0n :=
  (congrArg (readW0q h r) generatedF2.symm).trans
    ((clean_spec h r rawF2W0n))

theorem vanishF2W0q (rows : FieldRows h r) :
    readW0q h r outF2W0q = 0 :=
  (equalF2W0q h r).trans (vanishF2W0n h r rows)

theorem equalR0W0q : readW0q h r outR0W0q =
    read55 h r Left.L376 :=
  (congrArg (readW0q h r) generatedR0.symm).trans
    ((clean_spec h r Left.L376).trans (FourN.conserve h r Left.L376 (by decide +kernel)))

theorem vanishR0W0q (rows : FieldRows h r) :
    readW0q h r outR0W0q = 0 :=
  (equalR0W0q h r).trans (rowP_zero h r rows)

theorem equalR1W0q : readW0q h r outR1W0q =
    δ^[1] (read55 h r Left.L376) :=
  rate_eqW0q h r generatedR1 (equalR0W0q h r)

theorem vanishR1W0q (rows : FieldRows h r) :
    readW0q h r outR1W0q = 0 :=
  (equalR1W0q h r).trans (der_zeroW0q (z:=read55 h r Left.L376) (rowP_zero h r rows) 1)

theorem equalR2W0q : readW0q h r outR2W0q =
    δ^[2] (read55 h r Left.L376) :=
  rate_eqW0q h r generatedR2 (equalR1W0q h r)

theorem vanishR2W0q (rows : FieldRows h r) :
    readW0q h r outR2W0q = 0 :=
  (equalR2W0q h r).trans (der_zeroW0q (z:=read55 h r Left.L376) (rowP_zero h r rows) 2)

theorem equalR3W0q : readW0q h r outR3W0q =
    δ^[3] (read55 h r Left.L376) :=
  rate_eqW0q h r generatedR3 (equalR2W0q h r)

theorem vanishR3W0q (rows : FieldRows h r) :
    readW0q h r outR3W0q = 0 :=
  (equalR3W0q h r).trans (der_zeroW0q (z:=read55 h r Left.L376) (rowP_zero h r rows) 3)

theorem equalY0W0q : readW0q h r outY0W0q =
    read55 h r Left.L1227 :=
  (congrArg (readW0q h r) generatedY0.symm).trans
    ((clean_spec h r Left.L1227).trans (FourN.conserve h r Left.L1227 (by decide +kernel)))

theorem vanishY0W0q (rows : FieldRows h r) :
    readW0q h r outY0W0q = 0 :=
  (equalY0W0q h r).trans ((Left.row3_2 h r).value.symm.trans (rows.2.1 ()))

theorem equalY1W0q : readW0q h r outY1W0q =
    δ^[1] (read55 h r Left.L1227) :=
  rate_eqW0q h r generatedY1 (equalY0W0q h r)

theorem vanishY1W0q (rows : FieldRows h r) :
    readW0q h r outY1W0q = 0 :=
  (equalY1W0q h r).trans (der_zeroW0q (z:=read55 h r Left.L1227) ((Left.row3_2 h r).value.symm.trans (rows.2.1 ())) 1)

theorem equalY2W0q : readW0q h r outY2W0q =
    δ^[2] (read55 h r Left.L1227) :=
  rate_eqW0q h r generatedY2 (equalY1W0q h r)

theorem vanishY2W0q (rows : FieldRows h r) :
    readW0q h r outY2W0q = 0 :=
  (equalY2W0q h r).trans (der_zeroW0q (z:=read55 h r Left.L1227) ((Left.row3_2 h r).value.symm.trans (rows.2.1 ())) 2)

theorem equalX0W0q : readW0q h r outX0W0q =
    read55 h r Left.L1117 :=
  (congrArg (readW0q h r) generatedX0.symm).trans
    ((clean_spec h r Left.L1117).trans (FourN.conserve h r Left.L1117 (by decide +kernel)))

theorem vanishX0W0q (rows : FieldRows h r) :
    readW0q h r outX0W0q = 0 :=
  (equalX0W0q h r).trans ((Left.row3_0 h r).value.symm.trans (rows.2.2.1 ()))

theorem equalX1W0q : readW0q h r outX1W0q =
    δ^[1] (read55 h r Left.L1117) :=
  rate_eqW0q h r generatedX1 (equalX0W0q h r)

theorem vanishX1W0q (rows : FieldRows h r) :
    readW0q h r outX1W0q = 0 :=
  (equalX1W0q h r).trans (der_zeroW0q (z:=read55 h r Left.L1117) ((Left.row3_0 h r).value.symm.trans (rows.2.2.1 ())) 1)

theorem vanishW0q (rows : FieldRows h r) :
    readW0q h r outF2W0q = 0 ∧
    readW0q h r outR0W0q = 0 ∧
    readW0q h r outR1W0q = 0 ∧
    readW0q h r outR2W0q = 0 ∧
    readW0q h r outR3W0q = 0 ∧
    readW0q h r outY0W0q = 0 ∧
    readW0q h r outY1W0q = 0 ∧
    readW0q h r outY2W0q = 0 ∧
    readW0q h r outX0W0q = 0 ∧
    readW0q h r outX1W0q = 0 :=
  ⟨vanishF2W0q h r rows,
   vanishR0W0q h r rows,
   vanishR1W0q h r rows,
   vanishR2W0q h r rows,
   vanishR3W0q h r rows,
   vanishY0W0q h r rows,
   vanishY1W0q h r rows,
   vanishY2W0q h r rows,
   vanishX0W0q h r rows,
   vanishX1W0q h r rows⟩

end QSR.Integration.Ord.AxisField.Lower
