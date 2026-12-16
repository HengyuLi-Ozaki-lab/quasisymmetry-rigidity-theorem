import Sub0W4p
import Sub1W4p
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 22000000
set_option maxRecDepth 120000
attribute [local instance] czW1f
namespace Face4o
open Drift4d Spectrum4j

theorem main0_value (τ : ℕ → K) : τ 13 * main0.eval τ =
    final0 (τ 2) (τ 11) (τ 10) (τ 0) (τ 15) (τ 9) (τ 13) := by
  simp only [main0,Form65.eval,final0]
  push_cast
  ring

theorem main1_value (τ : ℕ → K) : τ 13 * main1.eval τ =
    final1 (τ 2) (τ 11) (τ 10) (τ 15) (τ 13) := by
  simp only [main1,Form65.eval,final1]
  push_cast
  ring

private theorem readBundle (τ : ℕ → K) (x y z u a b c d : Form65)
    (hx : x.eval τ=0) (hy : y.eval τ=0) (hz : z.eval τ=0) (hu : u.eval τ=0) :
    (Form65.add (.add (.mul x a) (.mul y b)) (.add (.mul z c) (.mul u d))).eval τ = 0 := by
  change x.eval τ*a.eval τ+y.eval τ*b.eval τ+(z.eval τ*c.eval τ+u.eval τ*d.eval τ)=0
  simp only [hx,hy,hz,hu,zero_mul,zero_add]

private theorem sliced_eq (τ : ℕ → K) (sq : τ 0^2 = -1) (det slice bundle : Form65)
    (n : ℤ) (nz : (n:K)≠0)
    (ok : exact133 (sub (.mul (.lit n) (sub det slice)) bundle) = true)
    (rb : bundle.eval τ = 0) : det.eval τ = slice.eval τ := by
  have eq := exact_spec133 sq _ ok
  rw [read_sub,rb,sub_zero] at eq
  change (n:K)*(sub det slice).eval τ=0 at eq
  rw [read_sub] at eq
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left nz)

theorem profile0 (τ : ℕ → K) (R : Subring K) (mem : ∀ j, j<16 → τ j∈R)
    (sq : τ 0^2 = -1) (hK : τ 5 = 3*τ 4) (h1 : τ 7=0)
    (h0 : 6*τ 6=3*τ 3*τ 4-1) (h2 : 6*τ 3*τ 8=3*τ 3*τ 2*τ 4-14*τ 2)
    (nb : τ 3≠0) :
    ∃ z∈R, ∃ t∈R, τ 13 * det0.eval τ =
      final0 (τ 2) (τ 11) (τ 10) (τ 0) (τ 15) (τ 9) (τ 13) +
        τ 9 * τ 13^3*z + τ 9^2 * τ 13^2*t := by
  clear nb
  have rb : bundle0.eval τ=0 := by
    apply readBundle τ law0_0 law0_1 law0_2 law0_3 mix0_0 mix0_1 mix0_2 mix0_3
    · simp only [law0_0,Form65.eval,h1,zero_mul]
    · simp only [law0_1,Form65.eval]
      push_cast
      linear_combination hK
    · simp only [law0_2,Form65.eval]
      push_cast
      linear_combination h0
    · simp only [law0_3,Form65.eval]
      push_cast
      linear_combination h2
  have eq := sliced_eq τ sq det0 sliced0 bundle0 9 (by norm_num) verifyProfile0 rb
  refine ⟨_,Face4m.permitted mem e3piece permitE3,_,Face4m.permitted mem e2piece permitE2,?_⟩
  rw [eq,←main0_value]
  change τ 13 * (main0.eval τ + τ 9 * (τ 13 * τ 13) * e3piece.eval τ +
    τ 9 * τ 9 * τ 13 * e2piece.eval τ) = _
  ring

theorem profile1 (τ : ℕ → K) (R : Subring K) (mem : ∀ j, j<16 → τ j∈R)
    (sq : τ 0^2 = -1) (hK : τ 5 = 3*τ 4) (h1 : τ 7=0)
    (h0 : 6*τ 6=3*τ 3*τ 4+3) (h2 : 6*τ 3*τ 8=3*τ 3*τ 2*τ 4-12*τ 2)
    (nb : τ 3≠0) :
    τ 13 * det1.eval τ = final1 (τ 2) (τ 11) (τ 10) (τ 15) (τ 13) := by
  clear nb mem R
  have rb : bundle1.eval τ=0 := by
    apply readBundle τ law1_0 law1_1 law1_2 law1_3 mix1_0 mix1_1 mix1_2 mix1_3
    · simp only [law1_0,Form65.eval,h1,zero_mul]
    · simp only [law1_1,Form65.eval]
      push_cast
      linear_combination hK
    · simp only [law1_2,Form65.eval]
      push_cast
      linear_combination h0
    · simp only [law1_3,Form65.eval]
      push_cast
      linear_combination h2
  have eq := sliced_eq τ sq det1 sliced1 bundle1 3 (by norm_num) verifyProfile1 rb
  rw [eq]
  exact main1_value τ

end Face4o
end QSR.Integration.Ord.AxisField.Lower
