import CodeGp

noncomputable section
namespace QSR.Integration.LiveSx.StepGp
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000

namespace Build
abbrev EV := ℕ → Expr
abbrev FieldV := ℕ → ℕ → EV
abbrev FieldS := ℕ → ℕ → Expr
noncomputable def sub (x y : Expr) := x.plus y.neg

noncomputable def one (i : ℕ) : Expr := if i=0 then .lit 1 else .lit 0
noncomputable def entry (slot : ℕ → ℕ → ℕ → Slot) (n j i : ℕ) : Expr :=
  if j≤n then .ref (slot n j i) else .lit 0
noncomputable def position : FieldV := fun n j i =>
  if n=0 then .lit 0 else entry Slot.pos n j i
noncomputable def nonpos (slot : ℕ → ℕ → ℕ → Slot) (n j i : ℕ) : Expr :=
  if n=0 ∧ j=0 then one i else entry slot n j i
noncomputable def velocity : FieldV := nonpos Slot.vel
noncomputable def numerator : FieldV := nonpos Slot.num
noncomputable def magnetic : FieldV := nonpos Slot.mag
noncomputable def surface : FieldV := nonpos Slot.area
noncomputable def scalar (slot : ℕ → ℕ → Slot) (n j : ℕ) : Expr :=
  if j≤n then .ref (slot n j) else .lit 0
noncomputable def dx (f : FieldV) (n j i : ℕ) : Expr :=
  if j≤n then .mul (sub (.lit (n+1)) (.lit j)) (f (n+1) j i) else .lit 0
noncomputable def dy (f : FieldV) (n j i : ℕ) : Expr :=
  .mul (.lit (j+1)) (f (n+1) (j+1) i)
noncomputable def stretch (n j i : ℕ) : Expr := .mul (.lit n) (position n j i)
noncomputable def current (n j i : ℕ) : Expr :=
  sub (.mul (.mul (.ref .b) (.lit (j+1))) (position n (j+1) i))
    (if j=0 then .lit 0 else
      .mul (.mul (.ref .a) (sub (.lit (n+1)) (.lit j))) (position n (j-1) i))

noncomputable def sum (f : ℕ → Expr) : ℕ → Expr :=
  @Nat.rec (fun _ => Expr) (.lit 0) (fun j z => z.plus (f j))
noncomputable def convS {A B : Type} (pair : A → B → Expr) (x : ℕ → ℕ → A)
    (y : ℕ → ℕ → B) (trim : Bool) (n j : ℕ) : Expr :=
  sum (fun h => if trim=true ∧ ¬(h<n ∧ n-h<n) then .lit 0 else
    sum (fun k => pair (x h k) (y (n-h) (j-k))) (j+1)) (n+1)
noncomputable def dot (x y : EV) : Expr :=
  .plus (.plus (.mul (x 0) (y 0)) (.mul (x 1) (y 1))) (.mul (x 2) (y 2))
noncomputable def cross (i : ℕ) (x y : EV) : Expr :=
  if i=0 then sub (.mul (x 1) (y 2)) (.mul (x 2) (y 1))
  else if i=1 then sub (.mul (x 2) (y 0)) (.mul (x 0) (y 2))
  else sub (.mul (x 0) (y 1)) (.mul (x 1) (y 0))
noncomputable def sc (i : ℕ) (x : Expr) (y : EV) := x.mul (y i)
noncomputable def midDot (f g : FieldV) (n j : ℕ) := convS dot f g true n j
noncomputable def scaling (q : ℕ → ℕ → Slot) (f : FieldV) (n j i : ℕ) : Expr :=
  convS (sc i) (scalar q) f true n j

noncomputable def lower (q : ℕ → ℕ → Slot) (f : FieldV) (n j i : ℕ) : Expr :=
  .plus (scaling q f n j i) (.mul (scalar q n j) (one i))

noncomputable def area (n j i : ℕ) : Expr :=
  convS (cross i) (dx position) (dy position) false n j
noncomputable def corner (n j : ℕ) : Expr :=
  .plus (.plus (midDot velocity surface (n-1) j) (velocity (n-1) j 0))
    (convS (cross 0) (dx position) (dy position) true (n-1) j)
noncomputable def solveT (n j : ℕ) : Expr :=
  .mul (sub (.ref (.radial n j)) (midDot numerator stretch n j)) (.invN n)
noncomputable def solveU (n j : ℕ) : Expr :=
  .mul (.mul (sub (.plus (.plus (.plus (lower Slot.flux velocity n j 0)
    (.mul (.lit 2) (.rate (.pos n j 0)))) (current n j 0))
    (midDot numerator velocity n j)) (.ref (.longitudinal n j))) (.invN 2)) (.ref .ik)
noncomputable def solveV (n j : ℕ) : Expr :=
  .mul (.mul (.ref .k) (.invN (j+1)))
    (sub (sub (scalar Slot.mass (n-1) j) (corner n j))
      (sub (.mul (.mul (.ref .k) (sub (.lit n) (.lit j))) (position n j 1))
        (.mul (.mul (.ref .kS) (.lit (j+1))) (position n (j+1) 1))))

noncomputable def edge (n j : ℕ) : Expr :=
  sub (midDot (dx magnetic) (dy position) (n-1) j) (midDot (dy magnetic) (dx position) (n-1) j)
noncomputable def rim (n j : ℕ) : Expr :=
  .plus (sub (edge n j) (.mul (sub (.lit n) (.lit j)) (dot (magnetic 1 1) (position n j))))
    (.mul (.lit (j+1)) (sub (sub (dot (magnetic 1 0) (position n (j+1)))
      (.mul (magnetic n (j+1) 1) (.ref .ik))) (.mul (.ref .kS) (magnetic n (j+1) 2))))
noncomputable def shifted (n : ℕ) : Expr :=
  sub (.plus (.plus (lower Slot.flux velocity n 1 2) (velocity n 1 2))
    (.mul (.mul (.lit 2) (.ref .b)) (position n 2 2))) (scaling Slot.mass magnetic n 1 2)
noncomputable def solveH (n : ℕ) : Expr :=
  .mul (.mul (.mul (.mul (sub (.plus (rim n 1)
    (.mul (.mul (sub (.lit n) (.lit 1)) (.ref .k)) (shifted n)))
      (.ref (.rot n 1))) (.ref .ia)) (.ref .ik)) (.invN n)) (.invN (n-1))

noncomputable def arc (n j i : ℕ) : Expr :=
  if i=0 then sub (.rate (.pos n j 0)) (.mul (.ref .k) (position n j 1))
  else if i=1 then sub (.plus (.rate (.pos n j 1)) (.mul (.ref .k) (position n j 0)))
    (.mul (.ref .tau) (position n j 2))
  else .plus (.rate (.pos n j 2)) (.mul (.ref .tau) (position n j 1))
noncomputable def src (n j i : ℕ) : Expr :=
  .plus (.plus (lower Slot.flux velocity n j i) (velocity n j i)) (current n j i)
noncomputable def mag (n j i : ℕ) : Expr :=
  sub (numerator n j i) (lower Slot.mass magnetic n j i)
noncomputable def fpos (n j i : ℕ) : Expr :=
  if i=0 then solveT n j else if i=1 then solveU n j
  else if j=0 then solveH n else solveV n (j-1)

end Build

noncomputable def emit : Slot → Expr :=
  @Slot.rec (fun _ => Expr) (.lit 0) (.lit 0) (.lit 0) (.lit 0) (.lit 0) (.lit 0) (.lit 0)
    (fun _ _ => .lit 0) (fun _ _ => .lit 0) (fun _ _ => .lit 0)
    (fun _ _ => .lit 0) (fun _ _ => .lit 0)
    Build.fpos Build.arc Build.src Build.mag Build.area

noncomputable def curl (n j : ℕ) : Expr :=
  Build.sub ((Build.rim n j).plus (((Build.sub (.lit n) (.lit j)).mul (.ref .k)).mul
    (Build.magnetic n j 2))) (.ref (.rot n j))

end QSR.Integration.LiveSx.StepGp
