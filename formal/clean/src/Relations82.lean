import Bridge82
import Carry82
import Vanish81
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 20000000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η σ : K}

def Relations82 {F : Type} [Field F] (a b w l u v x y d p C f q z R M N e : F) : Prop :=
    poly82P0 a b w l u v 0 x y d p C f q z R M N e = 0 ∧
    poly82P1 a b w l u v 0 x y d p C f q z R M N e = 0 ∧
    poly82P2 a b w l u v 0 x y d p C f q z R M N e = 0 ∧
    poly82H0 a b w l u v 0 x y d p C f q z R M N e = 0 ∧
    poly82G0 a b w l u v 0 x y d p C f q z R M N e = 0 ∧
    poly82G1 a b w l u v 0 x y d p C f q z R M N e = 0 ∧
    poly82B0 a b w l u v 0 x y d p C f q z R M N e = 0

theorem relations82 (rows : FieldRows h r)
    {w x y d p C f q z R M N e : ResidueField O}
    (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0)
    (ns : σ ≠ 0) (ss : Reduces O σ 0)
    (slots : ∀ i : ℕ, i<36 → (k h)⁻¹ ^ wt77 i * η ^ speed77 i * symbol55 h r i / σ^higher82 i ∈ O)
    (hw : Reduces O (W h) w)
    (hx : Reduces O (hor81 h 0) x) (hy : Reduces O (S74 h) y)
    (hd : Reduces O (η*hor81 h 1) d) (hp : Reduces O (η*ver81 h 1) p)
    (hc : Reduces O (η^2*Delta82 h / σ) C)
    (hf : Reduces O (η^2*hor81 h 2 / σ) f) (hq : Reduces O (η^2*ver81 h 2 / σ) q)
    (hz : Reduces O (η^3*hor81 h 3 / σ) z) (hr : Reduces O (η^3*ver81 h 3 / σ) R)
    (hM : Reduces O (η^4*hor81 h 4 / σ) M) (hN : Reduces O (η^4*ver81 h 4 / σ) N)
    (he : Reduces O (η/(k h)⁻¹^2 / σ) e)
    (certP0 : check82 4 2 (runCode rem82P0) = true)
    (certP1 : check82 4 3 (runCode rem82P1) = true)
    (certP2 : check82 4 4 (runCode rem82P2) = true)
    (certH0 : check82 4 3 (runCode rem82H0) = true)
    (certG0 : check82 4 4 (runCode rem82G0) = true)
    (certG1 : check82 4 5 (runCode rem82G1) = true)
    (certB0 : check82 10 4 (runCode rem82B0) = true)
    : Relations82 (putConstant co (m.a:ℂ)) (putConstant co (m.b:ℂ)) w (putConstant co (m.lam:ℂ))
        (putConstant co (r.p₂ 1:ℂ)) (putConstant co (r.p₂ 2:ℂ)) x y d p C f q z R M N e := by
  have red (c : ℝ) : Reduces O (realInclusion c) (putConstant co (c:ℂ)) :=
    co.specialize (c:ℂ)
  have he' := he
  rw [inv_pow,div_inv_eq_mul] at he'
  have zero := top_zero82 h r co st ns ss (as_member he) slots
  have pv : read55 h r originalP59 = 0 := rowP_zero h r rows
  have hv : read55 h r originalH59 = 0 := hstar_read h r rows
  have gv := vanish72 h r rows
  have mul (x y : Term55) : read55 h r (.mul x y) = read55 h r x * read55 h r y := rfl
  have der (x : Term55) : read55 h r (.der x) = δ (read55 h r x) := rfl
  have pz : read55 h r P81 = 0 := by rw [P81,mul,pv,mul_zero]
  have hz' : read55 h r H81 = 0 := by rw [H81,mul,hv,mul_zero]
  have gz : read55 h r G81 = 0 := by rw [G81,mul,gv,mul_zero]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · have zz := zero 4 2 (.mul (.lit 3) (.atom 2)) P81 top82P0 (pz) certP0
    rw [read82P0] at zz
    exact (carry82P0 (red m.a) (red m.b) hw (red m.lam) (red (r.p₂ 1)) (red (r.p₂ 2))
      st hx hy hd hp hc hf hq hz hr hM hN he').unique zz
  · have zz := zero 4 3 (.mul (.lit 3) (.atom 2)) P81.der top82P1 (by simp only [der,pz,map_zero]) certP1
    rw [read82P1] at zz
    exact (carry82P1 (red m.a) (red m.b) hw (red m.lam) (red (r.p₂ 1)) (red (r.p₂ 2))
      st hx hy hd hp hc hf hq hz hr hM hN he').unique zz
  · have zz := zero 4 4 (.mul (.lit 3) (.atom 2)) P81.der.der top82P2 (by simp only [der,pz,map_zero]) certP2
    rw [read82P2] at zz
    exact (carry82P2 (red m.a) (red m.b) hw (red m.lam) (red (r.p₂ 1)) (red (r.p₂ 2))
      st hx hy hd hp hc hf hq hz hr hM hN he').unique zz
  · have zz := zero 4 3 (.mul (.lit 3) (.atom 2)) H81 top82H0 (hz') certH0
    rw [read82H0] at zz
    exact (carry82H0 (red m.a) (red m.b) hw (red m.lam) (red (r.p₂ 1)) (red (r.p₂ 2))
      st hx hy hd hp hc hf hq hz hr hM hN he').unique zz
  · have zz := zero 4 4 (.mul (.lit 3) (.atom 2)) G81 top82G0 (gz) certG0
    rw [read82G0] at zz
    exact (carry82G0 (red m.a) (red m.b) hw (red m.lam) (red (r.p₂ 1)) (red (r.p₂ 2))
      st hx hy hd hp hc hf hq hz hr hM hN he').unique zz
  · have zz := zero 4 5 (.mul (.lit 3) (.atom 2)) G81.der top82G1 (by simp only [der,gz,map_zero]) certG1
    rw [read82G1] at zz
    exact (carry82G1 (red m.a) (red m.b) hw (red m.lam) (red (r.p₂ 1)) (red (r.p₂ 2))
      st hx hy hd hp hc hf hq hz hr hM hN he').unique zz
  · have zz := zero 10 4 (.mul (.lit 6) (.pow (.atom 2) 3)) syn81 top82B0 (vanish81 h r rows) certB0
    rw [read82B0] at zz
    exact (carry82B0 (red m.a) (red m.b) hw (red m.lam) (red (r.p₂ 1)) (red (r.p₂ 2))
      st hx hy hd hp hc hf hq hz hr hM hN he').unique zz

end QSR.Integration.Ord.AxisField.Lower
