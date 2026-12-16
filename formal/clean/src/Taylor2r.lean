import Map2r
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

theorem peel2r {O : ValuationSubring K} {η R C M N U V W B z : K}
    (ne : η≠0) (tiny : Reduces O (C-N) 0)
    (e3 : U = η*B*z) (e4 : V+B*z=M+η*B*W)
    (r : K) (e5 : r + B*W = C)
    (h : Tiny134 O (η^5) (η^3*R - η^3*U - η^4*V - η^5*r)) :
    Tiny134 O (η^2) (R-η*M-η^2*N) := by
  have nz := pow_ne_zero 5 ne
  have t : Tiny134 O (η^5) (η^5*(C-N)) := by
    unfold Tiny134
    rw [mul_div_cancel_left₀ _ nz]
    exact tiny
  have a := h.add t
  have eq : η^3*R - η^3*U - η^4*V - η^5*r + η^5*(C-N) =
      η^3*(R-η*M-η^2*N) := by
    linear_combination -η^3*e3 - η^4*e4 - η^5*e5
  unfold Tiny134 at a
  rw [eq,show η^5=η^3*η^2 by ring,mul_div_mul_left _ _ (pow_ne_zero 3 ne)] at a
  exact a

theorem taylor2r {O : ValuationSubring K} (η R a b l r5 r6 r7 r8 s u t w X Y B : K)
    (ne : η≠0) (tiny : Reduces O η 0)
    (ha : a∈O)
    (hb : b∈O)
    (hl : l∈O)
    (hr5 : r5∈O)
    (hr6 : r6∈O)
    (hr7 : r7∈O)
    (hr8 : r8∈O)
    (hs : s∈O)
    (hu : u∈O)
    (ht : t∈O)
    (hw : w∈O)
    (hX : X∈O)
    (hY : Y∈O)
    (hB : B∈O)
    (cut : let z := 4*u+η*B
           Tiny134 O (η^5) (η^3*R - η^3*H32r a b l r5 r6 r7 r8 s u t w X Y B z - η^4*H42r a b l r5 r6 r7 r8 s u t w X Y B z
              - η^5*H52r a b l r5 r6 r7 r8 s u t w X Y B z)) :
    Tiny134 O (η^2) (R - η*headOne2q a l r5 s u t w X Y B - η^2*headTwo2q a b l r5 r6 r7 r8 s u t w X Y B) := by
  have r := high_reduces2r η a b l r5 r6 r7 r8 s u t w X Y B tiny ha hb hl hr5 hr6 hr7 hr8 hs hu ht hw hX hY hB
  let z := 4*u+η*B
  have a₁ := three2r a b l r5 r6 r7 r8 s u t w X Y B z
  have b₁ := four2r a b l r5 r6 r7 r8 s u t w X Y B z
  have e : z-4*u=η*B := add_sub_cancel_left _ _
  rw [e] at a₁ b₁
  exact peel2r ne r a₁ b₁ (H52r a b l r5 r6 r7 r8 s u t w X Y B z) rfl cut

end QSR.Integration.Ord.AxisField.Lower
