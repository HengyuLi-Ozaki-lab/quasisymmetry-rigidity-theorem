import Code0au

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.SlowUa
open PackT Labels0au
set_option maxHeartbeats 60000000
set_option maxRecDepth 120000
variable {E : Type} [_root_.Field E]

noncomputable def point (H Y J : E) (i : ℕ) :=
  if i=3 then H else if i=4 then Y else if i=5 then J else 1

noncomputable def sumCheck (a b c d f g h i : Term55) (n : ℕ) : Bool :=
  zeroCheck (run PackT.Data.atom (.sub (.add (.add (.mul f a) (.mul g b))
    (.add (.mul h c) (.mul i d))) (.lit n)))

theorem collapse [CharZero E] (H Y J : E) (a b c d f g h i : Term55) (n : ℕ)
    (check : sumCheck a b c d f g h i n=true) (nn : n≠0)
    (w : ev (point H Y J) a=0) (x : ev (point H Y J) b=0)
    (y : ev (point H Y J) c=0) (z : ev (point H Y J) d=0) : False := by
  let s := point H Y J
  have nz : basis s≠0 := mul_ne_zero (show (1:E)≠0 from one_ne_zero) (show (1:E)≠0 from one_ne_zero)
  have q := zero_spec (run_correct nz (PackT.Correct.atom s)
    (.sub (.add (.add (.mul f a) (.mul g b)) (.add (.mul h c) (.mul i d))) (.lit n))) nz check
  change (ev s f*ev s a+ev s g*ev s b)+(ev s h*ev s c+ev s i*ev s d)-
    (if n=0 then 0 else if n=1 then 1 else (n:E))=0 at q
  change ev s a=0 at w
  change ev s b=0 at x
  change ev s c=0 at y
  change ev s d=0 at z
  rw [w,x,y,z,mul_zero,mul_zero,mul_zero,mul_zero,zero_add,zero_add,zero_sub,neg_eq_zero,if_neg nn] at q
  split at q
  · exact one_ne_zero q
  exact (Nat.cast_ne_zero.mpr nn) q

end QSR.Integration.Ord.AxisField.Lower.SlowUa
