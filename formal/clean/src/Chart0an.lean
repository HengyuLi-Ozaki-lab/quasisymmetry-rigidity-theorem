import Chart0aj
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Finite0an
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Triple0ac ShearGd Cone0ag Fiber0ah
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 280000000
set_option maxRecDepth 170000
attribute [local instance] czW1f

open Double0aj
noncomputable def column (j : ℕ) : PackT.Data :=
  if j=0 ∨ j=1 then .lit 1 else if 2≤j ∧ j≤8 then .atom j else if j<42 then .bad
  else if j<52 then falling 9 (.atom 11) (j-42)
  else falling 10 (.lit 1) (j-52)

noncomputable def grade (j : ℕ) : ℤ :=
  if j=1 then 1 else if j<42 then 0
  else if j<52 then ↑(j-41) else ↑(j-52)

noncomputable def wn (j : ℕ) : ℤ := if 52≤j then -1 else 0

abbrev Table (O : ValuationSubring K) (s m n : K) (σ : ℕ → K)
    (ρ : ℕ → ResidueField O) :=
  Scope O s m n grade wp wn σ ρ column (.atom 12) 1

noncomputable def fitsAt (n : ℤ) (u : PackT.Data) : Bool :=
  allows 1 grade wp wn n (-1) (-1) u

noncomputable def atCode (n : ℤ) (u : PackT.Data) :=
  capture 1 column (.atom 12) grade wp wn n (-1) (-1) u

noncomputable def atRow (n : ℤ) (u : ShearGd.Dual) :=
  (atCode n u.re).plus ((PackT.Data.atom 13).mul (atCode n u.im))

theorem readRow {O : ValuationSubring K} {s m z i : K}
    {σ : ℕ → K} {ρ : ℕ → ResidueField O} {d : ShearGd.Dual} {n : ℤ}
    (g : Table O s m z σ ρ) (ri : Reduces O i (ρ 13)) (val : Dual.Valid σ i 0 d)
    (re : fitsAt n d.re=true) (im : fitsAt n d.im=true)
    (p : Term55) (test : zeroCheck ((runCode p).plus (atRow n d).neg)=true) :
    Cone0ag.eval ρ p=0 := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  obtain ⟨u,v,hu,hv,eq⟩ := val
  have z1 := g.run hu re
  have z2 := g.run hv im
  have si : Image O ρ i (.atom 13) := ⟨_,ri,Correct.atom _ _⟩
  have total : Image O ρ 0 (atRow n d) := by
    convert z1.add (si.mul z2) using 1
    calc
      (0:K) = (s^n*m^(-1:ℤ)*z^(-1:ℤ))*0 := (mul_zero _).symm
      _ = _ := by rw [eq];ring
  exact total.zeroTest g.nzρ (eval_spec _ g.nzρ p) test

end QSR.Integration.Ord.AxisField.Lower.Finite0an
