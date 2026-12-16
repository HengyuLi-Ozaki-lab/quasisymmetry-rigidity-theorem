import Terms30

/-! The lower pieces are kept as independent coefficients. The derivative
combinations at the right are the two quadratic curls and the two volume
identities with their coefficients held fixed. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
set_option maxHeartbeats 2400000
variable {F : Type} [Field F] [CharZero F] [Algebra ℂ F]
    {d : Derivation ℂ F F} {k j : F} (f : Fiber d k j)

theorem compress (hk : k ≠ 0) (U W R H A B n0 n1 n2 n3 : F)
    (e0 : f.W 1 (2*k*H-W/k-k*j*A))
    (e1 : f.W 1 (k*A-2/k*R-2*k*j*B))
    (e2 : f.W 1 (A+k^2*(2*U-j*W)))
    (e3 : f.W 1 (B+k^2*(W-j*2*R)/2))
    (hn0 : f.W 1 n0) (hn1 : f.W 1 n1) (hn2 : f.W 1 n2) (hn3 : f.W 1 n3) :
    let t0 := -(n0+(U/k+k*j*H))/3
    let t1 := -(n1+(W/k+k*j*A+k*H))/3
    let t2 := -(n2+(R/k+k*j*B+k*A))/3
    let t3 := -(n3+k*B)/3
    f.W 1 (-3*k^2*t0+2*k^2*j*t1-(1/k^2+k^2*j^2)*t2) ∧
    f.W 1 (-k^2*t1+2*k^2*j*t2-3*(1/k^2+k^2*j^2)*t3) := by
  intro t0 t1 t2 t3
  let E := layer d k j 1
  obtain ⟨a,b⟩ : k ∈ E ∧ j ∈ E := pair_mem d k j (show 0 ≤ 1 by decide)
  have two : (2:F) ∈ E := by simpa using E.natCast_mem 2
  have three : (3:F) ∈ E := by simpa using E.natCast_mem 3
  have six : (6:F) ∈ E := by simpa using E.natCast_mem 6
  have x := pow_mem a 2
  have y := mul_mem (mul_mem two x) b
  have z := add_mem (div_mem (one_mem E) x) (mul_mem x (pow_mem b 2))
  have m0 := ((Fiber.W.left (mul_mem (neg_mem three) x) (hn0.neg.div three)).add
    (Fiber.W.left y (hn1.neg.div three))).sub (Fiber.W.left z (hn2.neg.div three))
  have y0 := ((Fiber.W.left (neg_mem x) (hn1.neg.div three)).add
    (Fiber.W.left y (hn2.neg.div three))).sub
    (Fiber.W.left (mul_mem three z) (hn3.neg.div three))
  have m := ((m0.add (Fiber.W.left (div_mem (mul_mem b x) six) e0)).sub
    (Fiber.W.left (div_mem z six) e1)).add (e2.div (mul_mem two a))
  have w := ((y0.add (Fiber.W.left (div_mem x six) e0)).sub
    (Fiber.W.left (div_mem (mul_mem b x) six) e1)).add (e3.div a)
  constructor
  · convert m using 1
    dsimp only [t0,t1,t2]
    rw [← sub_eq_zero]
    field_simp (config := { maxDischargeDepth := 40 })
    ring
  · convert w using 1
    dsimp only [t1,t2,t3]
    rw [← sub_eq_zero]
    field_simp (config := { maxDischargeDepth := 40 })
    ring

end QSR.Integration.Ord.AxisField.Third
