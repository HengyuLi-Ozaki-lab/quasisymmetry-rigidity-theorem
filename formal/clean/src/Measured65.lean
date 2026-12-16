import Sound65
import Slots65
noncomputable section
namespace QSR.Integration.Ord.AxisField.Fast
open QSR.Target QSR.LocalJet Third IsLocalRing Lower Lower.Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)
variable {O : ValuationSubring K} (p : FirstCenter h O)
    (c : FastChart O (fastU h) (fastV h))

theorem diff_zero65 (x : Term55) (z : read55 h r x = 0) (i : ℕ) :
    read55 h r (diff65 x i) = 0 := by
  induction i with
  | zero => exact z
  | succ i ih =>
    change δ (read55 h r (diff65 x i)) = 0
    rw [ih,map_zero]

theorem trueP65 (rows : FieldRows h r) (i : ℕ) : read55 h r (prow65 i) = 0 := by
  change realInclusion m.a * read55 h r (diff65 originalP59 i) = 0
  rw [diff_zero65 h r originalP59 (rowP_zero h r rows),mul_zero]

theorem trueH65 (rows : FieldRows h r) (i : ℕ) : read55 h r (hrow65 i) = 0 :=
  diff_zero65 h r originalH59 (hstar_read h r rows) i

theorem trueG65 (rows : FieldRows h r) (i : ℕ) : read55 h r (grow65 i) = 0 := by
  have gz : read55 h r originalG59 = 0 := by
    change read55 h r g57 / (3*(realInclusion m.a)^2*(k h)^8) = 0
    rw [g57_vanish h r rows,zero_div]
  change 3 * (realInclusion m.a)^2 * read55 h r (diff65 originalG59 i) = 0
  rw [diff_zero65 h r _ gz,mul_zero]

noncomputable def params65 : ℕ → ResidueField O := fun i =>
  if i = 2 then putConstant p.base (m.a:ℂ) else
  if i = 3 then putConstant p.base (m.b:ℂ) else
  putConstant p.base (m.lam:ℂ)

def FieldTest65 (y : Fin 13 → ResidueField O) : Prop :=
  ∀ (n : ℕ) (x : Term55) (w f : Form65), read55 h r x = 0 →
    (w = .lit 1 ∨ w = .atom 0) → f.keys = true → check65 n (runCode x) w f = true →
    f.eval (lift65 (params65 h p) (residue O c.V) y) = 0

include p in
theorem measured_test65 (cen : GeneralCenter h O) (e : residue O c.e = 1)
    (Q : ℂ) (s : K) (y : Fin 13 → ResidueField O) (hQ : Q^2 = 8)
    (rQ : Reduces O (algebraMap ℂ K Q) (residue O c.V))
    (dir : Direction64 O (deviation64 h c Q) s y) : FieldTest65 h r p c y := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  letI : CharZero (ResidueField O) := p.base.characteristic
  let q := algebraMap ℂ K Q
  let Y := fun i => deviation64 h c Q i / s
  let ρ := lift65 (symbol55 h r) q Y
  let ψ := lift65 (params65 h p) (residue O c.V) y
  have h8 : Reduces O 8 8 := by simpa only [map_ofNat] using p.base.specialize (8:ℂ)
  have st := dir.2.1.div h8 (by norm_num)
  rw [zero_div] at st
  obtain ⟨slots,ep⟩ := slots65 h r p c cen e Q s y hQ rQ dir
  have env : Env65 O (s/8) ((δ (k h))⁻¹) (symbol55 h r) ρ :=
    ⟨div_ne_zero dir.1 (by norm_num),st,p.small,ep,slots⟩
  have q2 : ρ 0 ^ 2 = 8 := by
    change (algebraMap ℂ K Q)^2 = 8
    rw [← map_pow,hQ,map_ofNat]
  have ha : Reduces O (ρ 2) (putConstant p.base (m.a:ℂ)) := p.base.specialize (m.a:ℂ)
  have na : putConstant p.base (m.a:ℂ) ≠ 0 :=
    (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have nz : Pack.basis ρ ≠ 0 := by
    have qn : ρ 0 ≠ 0 := by
      intro z
      rw [z] at q2
      norm_num at q2
    exact mul_ne_zero qn (ha.nonzero na)
  have all (i : ℕ) (key : key65 i = true) : Reduces O (ρ i) (ψ i) := by
    rcases of_decide_eq_true key with eq|eq|eq|hi|eq
    · subst i
      exact ha
    · subst i
      exact p.base.specialize (m.b:ℂ)
    · subst i
      exact p.base.specialize (m.lam:ℂ)
    · dsimp only [ρ,ψ,lift65]
      rw [if_neg (by omega : i ≠ 0),if_neg (by omega : i ≠ 34),dif_pos hi,
          if_neg (by omega : i ≠ 0),if_neg (by omega : i ≠ 34),dif_pos hi]
      exact dir.2.2.1 _
    · subst i
      exact dir.2.2.1 12
  intro n x w f z hw kf cert
  obtain ⟨w',rw'⟩ : ∃ a, Reduces O (w.eval ρ) a := by
    rcases hw with rfl|rfl
    · refine ⟨1,?_⟩
      change Reduces O ((1:ℤ):K) 1
      rw [Int.cast_one]
      exact Reduces.one O
    · exact ⟨_,rQ⟩
  have val := runCode_spec h r x
  rw [z] at val
  exact (Form65.red all f kf).unique (env.result nz q2 ha na rw' val cert)

end QSR.Integration.Ord.AxisField.Fast
