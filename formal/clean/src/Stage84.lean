import Bridge84
import Slots84
import Spike84
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η τ γ : K} {l j D : ℕ}

def PairBound84 (O : ValuationSubring K) (τ : K) (i : ℕ) : Prop :=
  τ^i * hz83 h i ∈ O ∧ τ^i * vt83 h i ∈ O

def PairMem84 (O : ValuationSubring K) (τ γ : K) (i : ℕ) : Prop :=
  γ * τ^i * hz83 h i ∈ O ∧ γ * τ^i * vt83 h i ∈ O

def PairZero84 (O : ValuationSubring K) (τ γ : K) (i : ℕ) : Prop :=
  Reduces O (γ * τ^i * hz83 h i) 0 ∧ Reduces O (γ * τ^i * vt83 h i) 0

theorem compact84 (test : ∀ γ, Reduces O γ 0 →
    PairMem84 h O τ γ l → PairMem84 h O τ γ (l+1) →
    PairZero84 h O τ γ l ∧ PairZero84 h O τ γ (l+1)) :
    PairBound84 h O τ l ∧ PairBound84 h O τ (l+1) := by
  by_contra fail
  obtain ⟨φ,sm,a,b,c,d,bad⟩ := spike84 (R:=O)
    (τ^l*hz83 h l) (τ^l*vt83 h l) (τ^(l+1)*hz83 h (l+1)) (τ^(l+1)*vt83 h (l+1))
    (fun e => fail ⟨⟨e.1,e.2.1⟩,e.2.2⟩)
  simp only [← mul_assoc] at a b c d bad
  obtain ⟨⟨A,B⟩,C⟩ := test φ sm ⟨a,b⟩ ⟨c,d⟩
  exact bad ⟨A,B,C⟩

theorem package84 (hl : 2 ≤ l) (lh : l ≤ 4)
    (prior : ∀ i, i<l → PairBound84 h O τ i)
    (first : PairMem84 h O τ γ l) (next : PairMem84 h O τ γ (l+1))
    (zero : j=l+1 → PairZero84 h O τ γ l) :
    ∀ i, i≤l+1 → Duo84 h O τ γ l j i := by
  intro i hi
  have ie : speed77 (17+i) = i := by
    have : i ≤ 5 := by omega
    interval_cases i <;> rfl
  unfold Duo84
  dsimp only
  rw [band84,ie]
  rcases lt_trichotomy i l with lt|eq|gt
  · rw [if_neg (by omega),pow_zero,one_mul]
    exact ⟨(prior i lt).1,(prior i lt).2,by rintro ⟨_,e⟩;omega⟩
  · subst i
    rw [if_pos le_rfl,pow_one]
    exact ⟨first.1,first.2,fun a => zero a.1⟩
  · have e : i=l+1 := by omega
    subst i
    rw [if_pos (by omega),pow_one]
    exact ⟨next.1,next.2,by rintro ⟨_,e⟩;omega⟩

theorem rows84 (rows : FieldRows h r) :
    read55 h r P81 = 0 ∧ read55 h r H81 = 0 ∧ read55 h r G81 = 0 := by
  have pv : read55 h r originalP59 = 0 := rowP_zero h r rows
  have hv : read55 h r originalH59 = 0 := hstar_read h r rows
  have gv := vanish72 h r rows
  have mul (x y : Term55) : read55 h r (.mul x y) = read55 h r x * read55 h r y := rfl
  exact ⟨by rw [P81,mul,pv,mul_zero],by rw [H81,mul,hv,mul_zero],by rw [G81,mul,gv,mul_zero]⟩

theorem jet_bounds84 (rows : FieldRows h r)
    (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0) (nx : X h ≠ 0)
    (g : Tangent69 h O η) (hw : W h ∈ O) (hu : U h ∈ O)
    (s : Speed83 h O η τ) (sy : Reduces O (vt83 h 0) 0)
    (cP : check84 2 2 1 (runCode (.sub P81 (principal84 2 true))) = true)
    (cG : check84 2 4 2 (runCode (.sub G81 principalG84)) = true)
    (cD : check84 2 3 1 (runCode (.sub P81.der (principal84 3 true))) = true)
    (cH : check84 2 3 1 (runCode (.sub H81 (principal84 3 false))) = true)
    (cM : check84 4 4 1 (runCode (.sub P81.der.der (principal84 4 true))) = true)
    (cN : check84 4 4 1 (runCode (.sub H81.der (principal84 4 false))) = true)
    (cL : check84 4 5 1 (runCode (.sub P81.der.der.der (principal84 5 true))) = true)
    (cT : check84 4 5 1 (runCode (.sub H81.der.der (principal84 5 false))) = true) :
    ∀ i, i≤5 → PairBound84 h O τ i := by
  obtain ⟨pz,hz,gz⟩ := rows84 h r rows
  have der (x : Term55) : read55 h r (.der x) = δ (read55 h r x) := rfl
  have prior : ∀ i, i<2 → PairBound84 h O τ i := by
    intro i hi
    interval_cases i
    · unfold PairBound84
      rw [pow_zero,one_mul,one_mul,(normalized84 h nx).1]
      exact ⟨O.one_mem,as_member sy⟩
    · unfold PairBound84
      rw [pow_one]
      exact ⟨s.horizontal,s.vertical⟩
  have early : PairBound84 h O τ 2 ∧ PairBound84 h O τ 3 := by
    apply compact84
    intro σ sg first next
    have sl (j) (q : j=2+1 → PairZero84 h O τ σ 2) :=
      cap84 h r co st g hw hu (l:=2) le_rfl (by decide) (package84 h le_rfl (by decide) prior first next q) sy
    have f : Reduces O (σ*τ^2*hz83 h 2) 0 :=
      vanish_single84 h r co st nx s sg (sl 2 (by simp)) (by decide) pz cP
    have q := vanish_square84 h r co st nx s sg (sl 4 (by simp)) gz cG f first.2
    have full := sl 3 (fun _ => ⟨f,q⟩)
    refine ⟨⟨f,q⟩,?_,?_⟩
    · exact vanish_single84 h r co st nx s sg full (by decide)
        (term:=P81.der) (by simp only [der,pz,map_zero]) cD
    · exact vanish_single84 h r co st nx s sg full (by decide) hz cH
  have small : ∀ i, i<4 → PairBound84 h O τ i := by
    intro i hi
    interval_cases i
    · exact prior 0 (by decide)
    · exact prior 1 (by decide)
    · exact early.1
    · exact early.2
  have late : PairBound84 h O τ 4 ∧ PairBound84 h O τ 5 := by
    apply compact84
    intro σ sg first next
    have sl (j) (q : j=4+1 → PairZero84 h O τ σ 4) :=
      cap84 h r co st g hw hu (l:=4) (by decide) le_rfl (package84 h (by decide) le_rfl small first next q) sy
    have init := sl 4 (by simp)
    have p : PairZero84 h O τ σ 4 := by
      refine ⟨?_,?_⟩
      · exact vanish_single84 h r co st nx s sg init (by decide)
          (term:=P81.der.der) (by simp only [der,pz,map_zero]) cM
      · exact vanish_single84 h r co st nx s sg init (by decide)
          (term:=H81.der) (by simp only [der,hz,map_zero]) cN
    have full := sl 5 (fun _ => p)
    refine ⟨p,?_,?_⟩
    · exact vanish_single84 h r co st nx s sg full (by decide)
        (term:=P81.der.der.der) (by simp only [der,pz,map_zero]) cL
    · exact vanish_single84 h r co st nx s sg full (by decide)
        (term:=H81.der.der) (by simp only [der,hz,map_zero]) cT
  intro i hi
  by_cases lo : i<4
  · exact small i lo
  rcases (show i=4 ∨ i=5 by omega) with rfl|rfl
  · exact late.1
  · exact late.2

end QSR.Integration.Ord.AxisField.Lower
