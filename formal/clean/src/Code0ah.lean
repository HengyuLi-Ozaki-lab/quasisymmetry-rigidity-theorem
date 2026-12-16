import Project0ah
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Fiber0ah
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Triple0ac ShearGd Cone0ag
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 320000000
set_option maxRecDepth 180000
attribute [local instance] czW1f

noncomputable def sweep (d c : PackT.Data) : ℕ → PackT.Data :=
  @Nat.rec (fun _ => PackT.Data) c
    (fun j v => (d.plus ((PackT.Data.lit j).mul (.atom 12))).mul v)

noncomputable def deck (j : ℕ) : PackT.Data :=
  if j=0 then .lit 1 else if j=41 then (PackT.Data.atom 14).neg else
    if j<42 then (if 2≤j ∧ j≤8 then .atom j else .bad) else if j<52 then
      sweep (.atom 12) (runCode (.neg (.div (.atom 13) (.lit 2)))) (j-42)
    else sweep ((PackT.Data.atom 16).plus (PackT.Data.atom 13).neg) (.atom 15) (j-52)

noncomputable def kp (n : ℕ) : Weight := bias n (wt (-1) 0 (-2))
noncomputable def ep : Weight := wt 0 1 2
noncomputable def zp : Weight := wt 0 0 (-1)

noncomputable def mark (n : ℕ) (a b : ℤ) (m : PackT.Data) : Bool :=
  check (2+n) (kp n) ep zp a b (-1) m

noncomputable def project (n : ℕ) (a b : ℤ) (m : PackT.Data) : PackT.Data :=
  projection (2+n) (.atom 11) deck (.atom 10) (kp n) ep zp a b (-1) m

noncomputable def traced (n : ℕ) (a b : ℤ) (m : ShearGd.Dual) : PackT.Data :=
  (project n a b m.re).plus ((PackT.Data.atom 17).mul (project n a b m.im))

abbrev Pull (O : ValuationSubring K) (k e z : K) (n : ℕ) (σ : ℕ → K)
    (ρ : ℕ → ResidueField O) :=
  Fiber O k e z (kp n) ep zp σ ρ deck (.atom 10) (2+n) (.atom 11)

theorem route {O : ValuationSubring K} {k e z i : K} {n : ℕ}
    {σ : ℕ → K} {ρ : ℕ → ResidueField O} {m : ShearGd.Dual} {a b : ℤ}
    (g : Pull O k e z n σ ρ) (ri : Reduces O i (ρ 17)) (val : Dual.Valid σ i 0 m)
    (re : mark n a b m.re=true) (im : mark n a b m.im=true)
    (p : Term55) (test : zeroCheck ((runCode p).plus (traced n a b m).neg)=true) :
    Cone0ag.eval ρ p=0 := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  obtain ⟨u,v,hu,hv,eq⟩ := val
  have z1 := g.run hu re
  have z2 := g.run hv im
  have si : Image O ρ i (.atom 17) := ⟨_,ri,Correct.atom _ _⟩
  have total : Image O ρ 0 (traced n a b m) := by
    convert z1.add (si.mul z2) using 1
    calc
      (0:K) = (k^a*e^b*z^(-1:ℤ))*0 := (mul_zero _).symm
      _ = _ := by rw [eq];ring
  exact total.zeroTest g.nzρ (eval_spec _ g.nzρ p) test

end QSR.Integration.Ord.AxisField.Lower.Fiber0ah
