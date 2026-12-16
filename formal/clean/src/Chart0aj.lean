import Capture0aj
import Law0aj
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Double0aj
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Triple0ac ShearGd Cone0ag Fiber0ah
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 280000000
set_option maxRecDepth 170000
attribute [local instance] czW1f

noncomputable def falling (d : ℕ) (c : PackT.Data) : ℕ → PackT.Data :=
  @Nat.rec (fun _ => PackT.Data) c
    (fun j a => ((PackT.Data.atom d).plus (PackT.Data.lit (j+1)).neg).mul a)

noncomputable def column (j : ℕ) : PackT.Data :=
  if j=0 ∨ j=1 ∨ j=41 then .lit 1 else if 2≤j ∧ j≤8 then .atom j else if j<42 then .bad
  else if j<52 then falling 9 (.atom 11) (j-42)
  else falling 10 ((PackT.Data.atom 10).plus (PackT.Data.lit 1).neg) (j-52)

noncomputable def grade (l : ℕ) (j : ℕ) : ℤ :=
  if j=1 ∨ j=41 then 1 else if j<42 then
    (if l=3 ∧ (j=4 ∨ j=7) then -8 else 0)
  else if j<52 then ↑(j-41) else ↑(j-51)

noncomputable def wp (j : ℕ) : ℤ := if 42≤j ∧ j<52 then -1 else 0
noncomputable def wn (j : ℕ) : ℤ := if j=41 ∨ 52≤j then -1 else 0

abbrev Table (O : ValuationSubring K) (s m n : K) (l : ℕ) (σ : ℕ → K)
    (ρ : ℕ → ResidueField O) :=
  Scope O s m n (grade l) wp wn σ ρ column (.atom 12) l

noncomputable def fitsAt (l : ℕ) (n : ℤ) (u : PackT.Data) : Bool :=
  allows l (grade l) wp wn n (-1) (-1) u

noncomputable def atCode (l : ℕ) (n : ℤ) (u : PackT.Data) :=
  capture l column (.atom 12) (grade l) wp wn n (-1) (-1) u

noncomputable def atRow (l : ℕ) (n : ℤ) (u : ShearGd.Dual) :=
  (atCode l n u.re).plus ((PackT.Data.atom 13).mul (atCode l n u.im))

theorem readRow {O : ValuationSubring K} {s m z i : K} {l : ℕ}
    {σ : ℕ → K} {ρ : ℕ → ResidueField O} {d : ShearGd.Dual} {n : ℤ}
    (g : Table O s m z l σ ρ) (ri : Reduces O i (ρ 13)) (val : Dual.Valid σ i 0 d)
    (re : fitsAt l n d.re=true) (im : fitsAt l n d.im=true)
    (p : Term55) (test : zeroCheck ((runCode p).plus (atRow l n d).neg)=true) :
    Cone0ag.eval ρ p=0 := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  obtain ⟨u,v,hu,hv,eq⟩ := val
  have z1 := g.run hu re
  have z2 := g.run hv im
  have si : Image O ρ i (.atom 13) := ⟨_,ri,Correct.atom _ _⟩
  have total : Image O ρ 0 (atRow l n d) := by
    convert z1.add (si.mul z2) using 1
    calc
      (0:K) = (s^n*m^(-1:ℤ)*z^(-1:ℤ))*0 := (mul_zero _).symm
      _ = _ := by rw [eq];ring
  exact total.zeroTest g.nzρ (eval_spec _ g.nzρ p) test

end QSR.Integration.Ord.AxisField.Lower.Double0aj
