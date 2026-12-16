import Shapes35

/-! The alternating quadratic products use one differentiated and
one undifferentiated position. Only the latter contains the radial term. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
open QSR.Target QSR.LocalJet
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 2300000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

def alt2 (a b c d : K) := δ a*c+δ b*d-(δ c*a+δ d*b)
def qa := alt2 ((q h r).u 0 ()) ((q h r).h ()) ((q h r).u 2 ()) ((q h r).v 1 ())
def qb := alt2 ((q h r).u 1 ()) ((q h r).v 0 ()) ((q h r).u 2 ()) ((q h r).v 1 ())

private def altTop (A B C D : ℕ → K) := A 1*C 0+B 1*D 0-(C 1*A 0+D 1*B 0)

private theorem alt_symbol {a b c d : K} {A B C D : ℕ → K}
    (ha : f.Seq 0 a A) (hb : f.Seq 0 b B) (hc : f.Seq 0 c C) (hd : f.Seq 0 d D) :
    f.Sym 2 (alt2 a b c d) (altTop A B C D) :=
  (((ha 1).mul (hc 0)).add ((hb 1).mul (hd 0))).sub
    (((hc 1).mul (ha 0)).add ((hd 1).mul (hb 0)))

private theorem scale_eq :
    areaScale h r = 8*(amp h r)^2*(k h)^6 ∧
    dotScale h r = 4*(amp h r)^2*(k h)^4 := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have hk := (coeff h r).hk
  unfold areaScale dotScale amp
  constructor <;> field_simp (config := { maxDischargeDepth := 30 }) [hk] <;> ring

private theorem rot_principal :
    let a := altTop (QU0 h r) (QH h r f) (QU2 h r) (QV1 h r)
    let b := altTop (QU1 h r) (QV0 h r) (QU2 h r) (QV1 h r)
    let X := Xlead h r
    let Z := Ylead h r
    2*b = areaScale h r*(X 1*Z 2 - Z 1*X 2) ∧
    4*a - 2*j h*(2*b) = -(dotScale h r*f.s*Z 2) := by
  dsimp only
  rw [(scale_eq h r).1,(scale_eq h r).2]
  simp only [altTop,QU0,QH,QU1,QU2,QV0,QV1,tilt,
    if_neg (show (1:ℕ) ≠ 0 by decide),ite_true,add_zero,
    show (0:ℕ)+1=1 from rfl,show (1:ℕ)+1=2 from rfl]
  constructor <;> ring

theorem quadratic_rot (rows : FieldRows h r) (mf : MeasuredFiber h f) :
    let X := Xlead h r
    let Z := Ylead h r
    f.W 2 (2*qb h r - areaScale h r*(X 1*Z 2 - Z 1*X 2)) ∧
    f.W 2 (4*qa h r - 2*j h*(2*qb h r) + dotScale h r*f.s*Z 2) := by
  have two : (2:K) ∈ L h 1 := by simpa using (L h 1).natCast_mem 2
  have four : (4:K) ∈ L h 1 := by simpa using (L h 1).natCast_mem 4
  have c := quad_seq h r f rows mf
  have a := Fiber.Sym.left four (alt_symbol h f c.u0 c.pure c.u2 c.v1)
  have b := Fiber.Sym.left two (alt_symbol h f c.u1 c.v0 c.u2 c.v1)
  have j2 := mul_mem two (coeff h r).jm
  have e := rot_principal h r f
  have v := ((a.sub (Fiber.Sym.left j2 b)).congr e.2).error
  rw [sub_neg_eq_add] at v
  exact ⟨(b.congr e.1).error,v⟩

end QSR.Integration.Ord.AxisField.Third
