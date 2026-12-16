import RowR0bc
import RowH0bc
import RowJ0bc
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Slow0bc
open Taylor0av
set_option maxHeartbeats 240000000
set_option maxRecDepth 230000
variable {F : Type} [_root_.Field F]

noncomputable def rate (x : ℕ→F) := prod (sc (-2)) x

noncomputable def chain (x v : ℕ→F) : ℕ→ℕ→F :=
  @Nat.rec (fun _ => ℕ→F) v (fun _ d => prod (rate x) (eul d))

noncomputable def chart (L w x t : ℕ→F) (i : ℕ) : ℕ→F :=
  if i=0 then Taylor0av.shift else if 2≤ i ∧ i≤16 then sc (L i) else
  if i=41 then w else if 42≤ i ∧ i < 52 then chain x x (i-42) else
  if 52≤ i ∧ i < 62 then chain x t (i-52) else 0

noncomputable def riccati (L w x t : ℕ→F) : ℕ→F :=
  prod (rate x) (eul w) + power w 2 + sc (L 2*L 3) -
    prod (prod (sc (L 2)) (sc (L 4) - prod (sc 2) t)) Taylor0av.shift +
    prod (power (sc (L 2)) 2) (power Taylor0av.shift 2)

structure Laws (L w x t : ℕ→F) : Prop where
  na : L 2 ≠ 0
  nb : L 3 ≠ 0
  nw : w 0 ≠ 0
  sq : w 0 ^ 2 = -(L 2 * L 3)
  hx : 2*x 0=w 0
  W : riccati L w x t=0
  R : series (chart L w x t) rowR=0
  H : series (chart L w x t) rowH=0
  J : series (chart L w x t) rowJ=0

end QSR.Integration.Ord.AxisField.Lower.Slow0bc
