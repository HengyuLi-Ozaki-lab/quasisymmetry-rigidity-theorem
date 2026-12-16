import Base37

/-! The lower-weight version of the two exact identities in A30. Keep
all eight errors free, independently of the value of either trace. -/
noncomputable section
namespace QSR.Integration.Ord.AxisField.Third
set_option maxHeartbeats 2700000

theorem compress_errors {F : Type} [Field F] [CharZero F] [Algebra ℂ F]
    {d : Derivation ℂ F F} {k j : F} (f : Fiber d k j) (hk : k ≠ 0)
    (U W R H A B n0 n1 n2 n3 p0 p1 p2 p3 b0 b1 b2 b3 : F)
    (e0 : f.W 0 (2*k*H-W/k-k*j*A-b0))
    (e1 : f.W 0 (k*A-2/k*R-2*k*j*B-b1))
    (e2 : f.W 0 (A+k^2*(2*U-j*W)-b2))
    (e3 : f.W 0 (B+k^2*(W-j*2*R)/2-b3))
    (hn0 : f.W 0 (n0-p0)) (hn1 : f.W 0 (n1-p1))
    (hn2 : f.W 0 (n2-p2)) (hn3 : f.W 0 (n3-p3)) :
    let t0 := -(n0+(U/k+k*j*H))/3
    let t1 := -(n1+(W/k+k*j*A+k*H))/3
    let t2 := -(n2+(R/k+k*j*B+k*A))/3
    let t3 := -(n3+k*B)/3
    let L := 1/k^2+k^2*j^2
    let m := (-3*k^2*(-p0/3)+2*k^2*j*(-p1/3)-L*(-p2/3))+
      j*k^2/6*b0 - L/6*b1 + b2/(2*k)
    let y := (-k^2*(-p1/3)+2*k^2*j*(-p2/3)-3*L*(-p3/3))+
      k^2/6*b0 - j*k^2/6*b1 + b3/k
    f.W 0 ((-3*k^2*t0+2*k^2*j*t1-L*t2)-m) ∧
    f.W 0 ((-k^2*t1+2*k^2*j*t2-3*L*t3)-y) := by
  intro t0 t1 t2 t3 L m y
  let E := layer d k j 1
  obtain ⟨a,b⟩ : k ∈ E ∧ j ∈ E := pair_mem d k j (show 0 ≤ 1 by decide)
  have two : (2:F) ∈ E := by simpa using E.natCast_mem 2
  have three : (3:F) ∈ E := by simpa using E.natCast_mem 3
  have six : (6:F) ∈ E := by simpa using E.natCast_mem 6
  have x := pow_mem a 2
  have yz := mul_mem (mul_mem two x) b
  have z := add_mem (div_mem (one_mem E) x) (mul_mem x (pow_mem b 2))
  have m0 := ((Fiber.W.left (mul_mem (neg_mem three) x) (hn0.neg.div three)).add
    (Fiber.W.left yz (hn1.neg.div three))).sub (Fiber.W.left z (hn2.neg.div three))
  have y0 := ((Fiber.W.left (neg_mem x) (hn1.neg.div three)).add
    (Fiber.W.left yz (hn2.neg.div three))).sub (Fiber.W.left (mul_mem three z) (hn3.neg.div three))
  have wm := (((m0.add (Fiber.W.left (div_mem (mul_mem b x) six) e0)).sub
    (Fiber.W.left (div_mem z six) e1))).add (e2.div (mul_mem two a))
  have wy := ((y0.add (Fiber.W.left (div_mem x six) e0)).sub
    (Fiber.W.left (div_mem (mul_mem b x) six) e1)).add (e3.div a)
  constructor
  · convert wm using 1
    dsimp only [m,L,t0,t1,t2]
    rw [← sub_eq_zero]
    field_simp (config := {maxDischargeDepth := 40})
    ring
  · convert wy using 1
    dsimp only [y,L,t1,t2,t3]
    rw [← sub_eq_zero]
    field_simp (config := {maxDischargeDepth := 40})
    ring

end QSR.Integration.Ord.AxisField.Third
