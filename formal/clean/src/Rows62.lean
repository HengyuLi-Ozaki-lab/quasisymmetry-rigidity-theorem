import Assembly61
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 11000000
set_option maxRecDepth 9000

variable {F : Type} [Field F]

def B62 (z w r v t : F) : Prop :=
  720*r^4*w^2 - 3040*r^3*w^2*z + 184*r^2*v^2*w^2 + 7968*r^2*w^2*z^2 - 48*r*t*v*w - 504*r*v^2*w^2*z - 9120*r*w^2*z^3 -
    4*t^2 - 72*t*v*w*z + v^4*w^2 - 200*v^2*w^2*z^2 + 2960*w^2*z^4 = 0

def DB62 (z w r v t : F) : Prop :=
  -2160*r^5*w^2 + 16560*r^4*w^2*z - 584*r^3*v^2*w^2 - 36096*r^3*w^2*z^2 + 544*r^2*t*v*w + 4880*r^2*v^2*w^2*z +
    46656*r^2*w^2*z^3 - 52*r*t^2 - 1928*r*t*v*w*z - 11*r*v^4*w^2 - 11312*r*v^2*w^2*z^2 - 43920*r*w^2*z^4 - 20*t^2*z +
    12*t*v^3*w + 576*t*v*w*z^2 + 73*v^4*w^2*z + 4840*v^2*w^2*z^3 + 18960*w^2*z^5 = 0

def DDB62 (z w r v t : F) : Prop :=
  43200*r^6*w^3 - 391680*r^5*w^3*z + 9040*r^4*v^2*w^3 + 1528896*r^4*w^3*z^2 - 11840*r^3*t*v*w^2 - 107328*r^3*v^2*w^3*z -
    2599680*r^3*w^3*z^3 + 2384*r^2*t^2*w + 65888*r^2*t*v*w^2*z - 444*r^2*v^4*w^3 + 353056*r^2*v^2*w^3*z^2 +
    2055744*r^2*w^3*z^4 - 6624*r*t^2*w*z + 176*r*t*v^3*w^2 - 125952*r*t*v*w^2*z^2 + 784*r*v^4*w^3*z -
    536576*r*v^2*w^3*z^3 - 756480*r*w^3*z^5 + 68*t^2*v^2*w + 4464*t^2*w*z^2 + 1096*t*v^3*w^2*z + 76000*t*v*w^2*z^3 -
    v^6*w^3 + 4292*v^4*w^3*z^2 + 302800*v^2*w^3*z^4 + 120000*w^3*z^6 = 0

theorem four_iff62 (z w r v t : F) : FourRows z w r v t ↔
    G61 z w r v t ∧ B62 z w r v t ∧ DB62 z w r v t ∧ DDB62 z w r v t := Iff.rfl

theorem infinity62 [CharZero F] {r v t i : F} (nz : r ≠ 0)
    (fi : FirstRow 0 1 r v i) (g : G61 0 1 r v t)
    (b : B62 0 1 r v t) (db : DB62 0 1 r v t) :
    v^2 = -4*r^2 ∧ t = 0 ∧ i = 0 := by
  unfold G61 at g
  unfold B62 at b
  unfold DB62 at db
  have p := mac_infinite_point r (v^2) (t*v) nz (by linear_combination b + 4*g)
    (by linear_combination v^2*g) (by linear_combination db + 52*r*g)
  have nv : v ≠ 0 := by
    intro vv
    have vv0 : (-4:F)*r^2 = 0 := by rw [← p.1,vv]; ring
    exact (mul_ne_zero (by norm_num) (pow_ne_zero 2 nz)) vv0
  refine ⟨p.1,(mul_eq_zero.mp p.2).resolve_right nv,?_⟩
  unfold FirstRow at fi
  rw [p.1] at fi
  linear_combination fi/8

end QSR.Integration.Ord.AxisField.Fast
