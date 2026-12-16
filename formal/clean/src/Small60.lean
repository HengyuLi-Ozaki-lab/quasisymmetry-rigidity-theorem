import Assembly59
import Check60_0
import Check60_1
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)

variable {O : ValuationSubring K} (pc : FirstCenter h O)
  (c : FastChart O (fastU h) (fastV h))

include pc in
theorem final_sized (z : KnownSix h c) {n : ℕ} (lim : n < 99) :
    Sized56 O ((δ (k h))⁻¹) c.e 1 (symbol55 h r) 6 n := by
  have f := basis_all h r pc c z (l:=6) (q:=0) (by decide) (by decide)
  intro i ii le
  simp only [show ((1:O):K)=(1:K) from rfl,one_pow,mul_one]
  by_cases e : i=23
  · subst i
    change ((δ (k h))⁻¹)^0*(c.e:K)^0*δ (j h) ∈ O
    rw [pow_zero,pow_zero,one_mul,one_mul]
    exact as_member pc.rate
  have eq : degree59 6 i = order56 6 i := if_neg e
  have hh := (f i ii (eq.trans_lt (lt_of_le_of_lt le lim))).mem
  rw [eq] at hh
  exact hh

include pc in
theorem final_small (z : KnownSix h c) {n b : ℕ} (x : Term55)
    (test : small56 6 n b 9 (runCode x) = true) (lim : n < 99) :
    Reduces O (((δ (k h))⁻¹)^(n+1) * (c.e:K)^b * read55 h r x) 0 := by
  have u : Reduces O (Pack.basis (symbol55 h r)) (1*putConstant pc.base (m.a:ℂ)) :=
    pc.curv.mul (pc.base.specialize (m.a:ℂ))
  have nz : 1*putConstant pc.base (m.a:ℂ) ≠ 0 :=
    mul_ne_zero one_ne_zero ((map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne))
  have out := check_small pc.base pc.small (final_sized h r pc c z lim) u nz (runCode_spec h r x) test
  simpa only [show ((1:O):K) = (1:K) from rfl,one_pow,mul_one] using out

theorem remove60 {F : Type} [Field F] {R : ValuationSubring F} {L C x y : F} {s : ResidueField R}
    (hc : Reduces R C s) (hz : Reduces R (L*x) 0)
    (t : Reduces R (L*(C*x-y)) 0) : Reduces R (L*y) 0 := by
  have v := (hc.mul hz).sub t
  rw [mul_zero,sub_zero] at v
  convert v using 1
  ring

include pc in
theorem head_zero (z : KnownSix h c)
    (z0 : Reduces O (((δ (k h))⁻¹)^9*(c.e:K)^4*read55 h r Block59.Bpart) 0)
    (z1 : Reduces O (((δ (k h))⁻¹)^10*(c.e:K)^5*δ (read55 h r Block59.Bpart)) 0) :
    Reduces O (((δ (k h))⁻¹)^9*(c.e:K)^4*read55 h r head60_0) 0 ∧
    Reduces O (((δ (k h))⁻¹)^10*(c.e:K)^5*read55 h r head60_1) 0 := by
  have a := final_small h r pc c z _ support60_0 (by decide)
  have b := final_small h r pc c z _ support60_1 (by decide)
  have three : Reduces O 3 3 := by simpa only [map_ofNat] using pc.base.specialize (3:ℂ)
  have ha : Reduces O (realInclusion m.a) _ := pc.base.specialize (m.a:ℂ)
  have q := (three.mul (ha.pow 2)).mul (pc.curv.pow 10)
  exact ⟨remove60 q z0 a,remove60 q z1 b⟩

end QSR.Integration.Ord.AxisField.Fast
