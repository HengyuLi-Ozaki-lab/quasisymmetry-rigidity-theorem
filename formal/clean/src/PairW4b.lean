import ModelsW4b
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000


variable {O : ValuationSubring K} {σ : ℕ → K} {s x y : K}

noncomputable def detW4b (σ : ℕ → K) : K :=
  QxW4b.eval σ * RvW4b.eval σ - RxW4b.eval σ * QvW4b.eval σ

theorem det_factW4b (σ : ℕ → K) :
    detW4b σ = -(σ 1)^6*(2*σ 1-1)*(4*σ 1+3) := by
  simp only [detW4b,QxW4b,QvW4b,RxW4b,RvW4b,Form65.eval]
  push_cast
  ring

theorem det_resW4b (co : ConstantsIn O) (c : Base139 O σ) :
    Reduces O (detW4b σ) (-3) := by
  rw [det_factW4b]
  have e := ((c.gv.pow 6).neg.mul (((coef136 co 2).mul c.gv).sub (Reduces.one O))).mul
    (((coef136 co 4).mul c.gv).add (coef136 co 3))
  norm_num at e
  simpa only [neg_mul] using e

noncomputable def solveXW4b (σ : ℕ → K) (q r : Form65) : K :=
  (QvW4b.eval σ * r.eval σ - RvW4b.eval σ * q.eval σ) / detW4b σ

noncomputable def solveVW4b (σ : ℕ → K) (q r : Form65) : K :=
  (RxW4b.eval σ * q.eval σ - QxW4b.eval σ * r.eval σ) / detW4b σ

theorem solvePairW4b (co : ConstantsIn O) (c : Base139 O σ) {q r : Form65}
    (hQ : Tiny134 O s ((pairW4b QxW4b QvW4b q).eval σ))
    (hR : Tiny134 O s ((pairW4b RxW4b RvW4b r).eval σ)) :
    Tiny134 O s (coreX140.eval σ - solveXW4b σ q r) ∧
    Tiny134 O s (coreV140.eval σ - solveVW4b σ q r) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have rd := det_resW4b co c
  have nd : (-3:ResidueField O) ≠ 0 := by norm_num
  have nn := rd.nonzero nd
  change Tiny134 O s (QxW4b.eval σ * coreX140.eval σ +
    (QvW4b.eval σ * coreV140.eval σ + q.eval σ)) at hQ
  change Tiny134 O s (RxW4b.eval σ * coreX140.eval σ +
    (RvW4b.eval σ * coreV140.eval σ + r.eval σ)) at hR
  constructor
  · apply Tiny134.cancel (y:=detW4b σ) _ rd nd
    unfold solveXW4b
    rw [mul_sub,mul_div_cancel₀ _ nn]
    convert (hQ.mul (member131 c.mem RvW4b)).sub (hR.mul (member131 c.mem QvW4b)) using 1
    unfold detW4b
    ring
  · apply Tiny134.cancel (y:=detW4b σ) _ rd nd
    unfold solveVW4b
    rw [mul_sub,mul_div_cancel₀ _ nn]
    convert (hR.mul (member131 c.mem QxW4b)).sub (hQ.mul (member131 c.mem RxW4b)) using 1
    unfold detW4b
    ring

end QSR.Integration.Ord.AxisField.Lower
