import Shapes35

/-! Extract the middle convolution in the degree-two curl. This identity
includes the cubic coefficient of the divided magnetic field. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third.LowerWeight
open QSR.Target QSR.LocalJet QSR.Projection QSR.Projection.Gauged
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2500000

theorem curl_middle {F : Type} [Field F] [CharZero F] (M R : Series (Vec F)) (z : M 2 3 = 0) :
    let V := restrict 3 R
    let w := fun i => conv dot (dX M) (dY V) 2 i - conv dot (dY M) (dX V) 2 i
    w 1 = 4*(dot (M 2 0) (R 2 2)-dot (M 2 2) (R 2 0)) +
      2*(dot (M 3 1) (R 1 1) - dot (M 3 2) (R 1 0)) ∧
    w 2 = 2*(dot (M 2 1) (R 2 2)-dot (M 2 2) (R 2 1)) +
      (dot (M 3 2) (R 1 1) - 3*dot (M 3 3) (R 1 0)) := by
  dsimp only
  constructor <;> norm_num [conv,Finset.sum_range_succ,dX,dY,scale,restrict,dot,z] <;> ring

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) (f : Fiber δ (k h) (j h))

def DField := divided (domainParams h r) 3 (P h r) ()
def alt (n : ℕ) := dot (DField h r 2 n) (P h r () 2 2) - dot (DField h r 2 2) (P h r () 2 n)

theorem middle_only (rows : FieldRows h r) (mf : MeasuredFiber h f) :
    f.W 2 ((g h r).rot 1 () - 4*alt h r 0) ∧
    f.W 2 ((g h r).rot 2 () - 2*alt h r 1) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  let c := domainParams h r
  have cf := coeff h r
  have a := quadratic h r f
  have ds := measured_weight h (Lead.identify h r)
    (fun s => (Lead.necessary h ((rows_iff_field h r).mpr rows) s).1) mf
  have w : ∀ i, VecW f 2 (DField h r 3 i) := field h r f cf a ds 3
  have tar := base_mem h (domain_data h r).target 2
  have z : DField h r 2 3 = 0 := by simp [DField,divided,restrict]
  obtain ⟨x,y⟩ := curl_middle (DField h r) (P h r ()) z
  let V := restrict 3 (P h r ())
  let A := DField h r
  let w0 := fun i => conv dot (dX A) (dY V) 2 i - conv dot (dY A) (dX V) 2 i
  change f.W 2 (w0 1 - curlTarget c 2 1 - 4*alt h r 0) ∧
    f.W 2 (w0 2 - curlTarget c 2 2 - 2*alt h r 1)
  have two : (2:K) ∈ L h 1 := by simpa using (L h 1).natCast_mem 2
  have three : (3:K) ∈ L h 1 := by simpa using (L h 1).natCast_mem 3
  unfold w0 A V alt
  dsimp only at x y
  rw [x,y,sub_right_comm,add_sub_cancel_left,sub_right_comm _ (curlTarget c 2 2),
    add_sub_cancel_left]
  exact ⟨(Fiber.W.left two (((w 1).inner (one h r f cf 1)).sub
    ((w 2).inner (one h r f cf 0)))).sub (.of_mem (tar 1)),
    (((w 2).inner (one h r f cf 1)).sub (Fiber.W.left three
      ((w 3).inner (one h r f cf 0)))).sub (.of_mem (tar 2))⟩

end QSR.Integration.Ord.AxisField.Third.LowerWeight
