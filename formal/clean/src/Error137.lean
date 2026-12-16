import Forms137
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 105000000
set_option maxRecDepth 54000


theorem err_small137 {O : ValuationSubring K} {σ : ℕ → K} {r : ResidueField O}
    (co : ConstantsIn O) (c : Side137 O σ) (rg : Reduces O (σ 1) r)
    (hx : Reduces O (X136.eval σ / σ 13) (-(r^2+8*r+20)/2))
    (hv : Reduces O (σ 14/σ 13) (2*r+10))
    (hu : Reduces O (σ 15/σ 13) (3*r)) (a p q R i j k : Form65) :
    Tiny134 O (σ 13^2) ((err137 a p q R i j k).eval σ) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have small (x : K) (y : ResidueField O) (h : Reduces O (x/σ 13) y) : Reduces O x 0 := by
    simpa only [div_mul_cancel₀ _ c.nz,mul_zero] using h.mul c.sz
  have corr (x w : K) (y v : ResidueField O) (h : Reduces O (x/σ 13) y)
      (t : Reduces O w v) (val : (2:ResidueField O)*y+v=0) :
      Tiny134 O (σ 13) (((2:ℤ):K)*x+σ 13*w) := by
    unfold Tiny134
    rw [add_div,mul_div_assoc,mul_div_cancel_left₀ _ c.nz]
    have lhs := ((coef136 co 2).mul h).add t
    simpa only [Int.cast_ofNat,val] using lhs
  have cx : Tiny134 O (σ 13) (((2:ℤ):K)*X136.eval σ+σ 13*cx137.eval σ) :=
    corr _ _ _ _ hx ((coef136 co 20).add ((rg.mul rg).add ((coef136 co 8).mul rg)))
      (by push_cast;ring)
  have cv : Tiny134 O (σ 13) (((2:ℤ):K)*σ 14+σ 13*cv137.eval σ) :=
    corr _ _ _ _ hv ((coef136 co (-20)).add ((coef136 co (-4)).mul rg)) (by push_cast;ring)
  have cu : Tiny134 O (σ 13) (((2:ℤ):K)*σ 15+σ 13*cu137.eval σ) :=
    corr _ _ _ _ hu ((coef136 co (-6)).mul rg) (by push_cast;ring)
  have mem := member131 c.mem
  have left : Tiny134 O (σ 13) ((eps137 p q R).eval σ) :=
    (cx.mul (mem p)).add ((cv.mul (mem q)).add (cu.mul (mem R)))
  have lift (w : Form65) (x : K) (h : Reduces O x 0) :
      Tiny134 O (σ 13) (w.eval σ*(σ 13*x)) := by
    apply Tiny134.mul _ (mem w)
    unfold Tiny134
    rwa [mul_div_cancel_left₀ _ c.nz]
  have right : Tiny134 O (σ 13) (σ 13*(combination136 i j k).eval σ) := by
    change Tiny134 O (σ 13) (σ 13*(i.eval σ*X136.eval σ+(j.eval σ*σ 14+k.eval σ*σ 15)))
    rw [mul_add,mul_add,mul_left_comm (σ 13) (i.eval σ),mul_left_comm (σ 13) (j.eval σ),
      mul_left_comm (σ 13) (k.eval σ)]
    exact (lift i _ (small _ _ hx)).add ((lift j _ (small _ _ hv)).add (lift k _ (small _ _ hu)))
  change Tiny134 O (σ 13^2) (σ 13*(a.eval σ*(eps137 p q R).eval σ+σ 13*(combination136 i j k).eval σ))
  unfold Tiny134
  rw [pow_two,mul_div_mul_left _ _ c.nz]
  exact (left.mul (mem a)).add right

end QSR.Integration.Ord.AxisField.Lower

