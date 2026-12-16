import Elim2k
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 170000
attribute [local instance] czW1f

variable {Ω : Set V} {B₁ u : Target.Field} {Ψ : Scalar} {m : Mark Ω B₁ Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η M x y v d : K}
structure Tick2k (h : Ready u m) (η x v : K) : Prop where
  mem : x∈intrinsic h
  d : η*δ x=v

theorem Tick2k.plus (a : Tick2k h η x v) (b : Tick2k h η y d) : Tick2k h η (x+y) (v+d) :=
  ⟨add_mem a.mem b.mem, by rw [map_add,mul_add,a.d,b.d]⟩
theorem Tick2k.neg (a : Tick2k h η x v) : Tick2k h η (-x) (-v) :=
  ⟨neg_mem a.mem, by rw [map_neg,mul_neg,a.d]⟩
theorem Tick2k.times (a : Tick2k h η x v) (b : Tick2k h η y d) : Tick2k h η (x*y) (x*d+y*v) :=
  ⟨mul_mem a.mem b.mem, by
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_add,mul_left_comm η x,mul_left_comm η y,a.d,b.d]⟩
theorem Tick2k.num (a : Tick2k h η x v) (n : ℕ) : Tick2k h η (n*x) (n*v) :=
  ⟨mul_mem (natCast_mem _ _) a.mem, by
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,δ.map_natCast,mul_zero,add_zero,mul_left_comm,a.d]⟩

theorem Tick2k.lift {r s : ResidueField O} (a : Tick2k h η x v) (g : Tangent69 h O η)
    (f : Reduces O (M*x) r) (p : Pair74 h O η M r s) : Reduces O (M*v) s := by
  have q := replace2g g p a.mem f
  rwa [mul_assoc,a.d] at q

structure Dynamics2k (h : Ready u m) (O : ValuationSubring K)
    (η R p t w A J X Y B Dx Dy DDy W1 : K) (p₀ t₀ w₀ A₀ J₀ X₀ Y₀ B₀ : ResidueField O) : Prop where
  co : ConstantsIn O
  g : Tangent69 h O η
  dp : Tick2k h η p (-p*(p+2)+X)
  dt : Tick2k h η t ((2-p)*t)
  dw : Tick2k h η w (η*W1)
  dA : Tick2k h η A (2*(p-2)*A)
  dJ : Tick2k h η J 0
  dX : Tick2k h η X Dx
  dY : Tick2k h η Y Dy
  dB : Tick2k h η B (-4*X-4*(p+2)*Y-p*B-B*Y)
  dE : Tick2k h η η (-p*η)
  db : Tick2k h η Dy DDy
  rp : Reduces O p p₀
  rt : Reduces O t t₀
  rw : Reduces O w w₀
  rA : Reduces O A A₀
  rJ : Reduces O J J₀
  rX : Reduces O (R*X) X₀
  rY : Reduces O (R*Y) Y₀
  rB : Reduces O (R*B) B₀
  rE : Reduces O (R*η) 0
  iw : W1∈O
  fp : Pair74 h O η 1 p₀ (-p₀*(p₀+2))
  good : Correct2k h O η R p₀ t₀ w₀ A₀ J₀ X₀ Y₀ B₀ 0

end QSR.Integration.Ord.AxisField.Lower
