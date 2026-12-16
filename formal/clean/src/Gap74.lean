import Data74
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {F : Type} [Field F] {O : ValuationSubring F} {t η l : F}
    {a b n d m : ℕ} {z : F}

theorem gapP74 (st : Reduces O t 0) (se : Reduces O η 0) (ne : η ≠ 0)
    (sm : Reduces O (t^2/η) 0) (s4 : Reduces O (t^4/η^3) 0)
    (hb : b ≤ 4) (ha : a ≤ d+2) (q : b ≤ 2 ∨ a ≤ d)
    (mz : t^a * η^b * z ∈ O) :
    Reduces O (t^(4+d) * η * z) 0 := by
  have r := Reduces.self (⟨_,mz⟩ : O)
  dsimp only at r
  have f (i j : ℕ) (a1 : a+i ≤ 4+d) (a2 : b ≤ j+1) (e : Reduces O (t^i/η^j) 0) :
      Reduces O (t^(4+d)*η*z) 0 := by
    have v := (((st.pow (4+d-(a+i))).mul (se.pow (j+1-b))).mul e).mul r
    rw [mul_zero,zero_mul] at v
    convert v using 1
    rw [show t^(4+d) = t^(4+d-(a+i))*(t^a*t^i) by
      rw [← pow_add,← pow_add,Nat.sub_add_cancel a1]]
    rw [show t^(4+d-(a+i)) * η^(j+1-b) * (t^i / η^j) * (t^a * η^b * z) =
        t^(4+d-(a+i)) * (t^a*t^i) * (η^(j+1-b)*η^b / η^j) * z by ring,
        ← pow_add η,Nat.sub_add_cancel a2,pow_succ,mul_div_cancel_left₀ _ (pow_ne_zero _ ne)]
  rcases q with v|v
  · exact f 2 1 (by omega) (by omega) (by rwa [pow_one])
  exact f 4 3 (by omega) hb s4

theorem gapH74 (st : Reduces O t 0) (ta : t/l ∈ O) (ea : η/l ∈ O)
    (hb : b ≤ 4) (q : a+b ≤ d+5) (mz : t^a * η^b * z ∈ O) :
    Reduces O (t^(6+d) * (η/l)^4 * z) 0 := by
  have m := O.toSubring.mul_mem (O.pow_mem ta b) (O.pow_mem ea (4-b))
  have v := ((st.pow (6+d-(a+b))).mul (Reduces.self (⟨_,m⟩ : O))).mul
    (Reduces.self (⟨_,mz⟩ : O))
  rw [zero_pow (by omega : 6+d-(a+b) ≠ 0),zero_mul,zero_mul] at v
  dsimp only at v
  convert v using 1
  rw [show t^(6+d)=t^(6+d-(a+b))*(t^a*t^b) by rw [← pow_add,← pow_add,Nat.sub_add_cancel (by omega : a+b ≤ 6+d)]]
  rw [show (η/l)^4 = (η/l)^b * (η/l)^(4-b) by rw [← pow_add,Nat.add_sub_of_le hb],div_pow η l b,div_pow t l b]
  ring

end QSR.Integration.Ord.AxisField.Lower
