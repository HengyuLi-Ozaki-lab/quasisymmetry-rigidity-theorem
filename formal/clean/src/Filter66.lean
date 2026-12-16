import Monomial66
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000

noncomputable def selects66 (n b d j m : ℕ) : Bool :=
  (weight66 m == n) && (depth66 b m == d) && ((b-level66 m) == j)

noncomputable def keep66 (n b d j : ℕ) : Raw → Raw :=
  @Raw.rec (fun _ => Raw) .nil
    (fun m z _ r => if selects66 n b d j m then .node m z r else r)

noncomputable def valid66 (n b d : ℕ) : Raw → Bool :=
  @Raw.rec (fun _ => Bool) true (fun m _ _ r =>
    Nat.ble (weight66 m) n && Nat.ble (level66 m) b && Nat.ble d (depth66 b m) && r)

noncomputable def project66 (n b d j : ℕ) (p : Pack.Data) : Pack.Data :=
  ⟨p.ok,p.b,p.d,p.s,keep66 n b d j p.p⟩

inductive Form66 where
  | atom (i : ℕ)
  | lit (z : ℤ)
  | mul (x y : Form66)
  | add (x y : Form66)
  | pow (x : Form66) (n : ℕ)

noncomputable def Form66.eval {F : Type} [Field F] (ρ : ℕ → F) : Form66 → F :=
  @Form66.rec (fun _ => F) ρ (fun z => (z:F)) (fun _ _ x y => x*y) (fun _ _ x y => x+y)
    (fun _ n x => x^n)

noncomputable def Form66.code : Form66 → Pack.Data :=
  @Form66.rec (fun _ => Pack.Data) Data.atom (fun z => ⟨true,0,0,1,Raw.cons 0 z .nil⟩)
    (fun _ _ x y => x.mul y) (fun _ _ x y => x.plus y) (fun _ n x => x.power n)

noncomputable def same66 (n b d j : ℕ) (p : Pack.Data) (f : Form66) : Bool :=
  zeroCheck ((project66 n b d j p).plus f.code.neg)

noncomputable def test66 (n b d : ℕ) (p : Pack.Data) (f g : Form66) : Bool :=
  p.ok && valid66 n b d p.p && same66 n b d 0 p f && same66 n b d 1 p g

end QSR.Integration.Ord.AxisField.Fast
