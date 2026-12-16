import Shift114
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16600000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}

variable {σ : K}

theorem small_pair114 {p : K} (n i j : ℕ) (le : i+j+1 ≤ n)
    (na : (k h)⁻¹ ≠ 0)
    (se : η/(k h)⁻¹^2/σ ∈ O)
    (c : Reduces O ((k h)⁻¹^4 * η^(n-1-(i+j)) * p) 0) {P : K}
    (mem : η^(i+j)*P/disc94 h r ∈ O) :
    Small106 h r O η σ n (p*P) := by
  have lo := ((Reduces.self (⟨_,se⟩ : O)).mul c).mul (Reduces.self (⟨_,mem⟩ : O))
  rw [mul_zero,zero_mul] at lo
  change Reduces O ((η/(k h)⁻¹^2/σ)*((k h)⁻¹^4*η^(n-1-(i+j))*p)*
      (η^(i+j)*P/disc94 h r)) 0 at lo
  unfold Small106
  have pw : η^(n-1-(i+j))*η^(i+j)*η=η^n := by
    rw [← pow_add,← pow_succ,show n-1-(i+j)+(i+j)+1=n by omega]
  convert lo using 1
  rw [← pw,show (k h)⁻¹^4=((k h)⁻¹^2)^2 by ring]
  generalize heq : (k h)⁻¹^2 = A
  have nA : A ≠ 0 := heq ▸ pow_ne_zero 2 na
  have aux : (η/A/σ)*(A^2*η^(n-1-(i+j))*p)=(η/σ)*A*η^(n-1-(i+j))*p := by
    rw [div_right_comm η A σ,pow_two,mul_assoc A A,mul_assoc A,← mul_assoc (η/σ/A),div_mul_cancel₀ _ nA]
    ring
  rw [aux]
  ring

private theorem ratios114 {A ρ Z J a : K} (η σ : K) (nA : A ≠ 0) (nρ : ρ ≠ 0)
    (nZ : Z ≠ 0) (nJ : J ≠ 0) (na : a ≠ 0) :
    let E := ρ*Z/(2*a)
    let G := a*ρ/(2*A*J)
    η/A/σ = η/ρ*(E/σ)*(2*a)/(A*Z) ∧
    η/(A^2*(Z*J))/σ = η/ρ*(G/σ)*2/a/(A*Z) := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  intro E G
  constructor
  · calc
      _ = (η/ρ*E*(2*a)/(A*Z))/σ := by
        congr 1
        unfold E
        field_simp
        ring
      _ = _ := by ring
  · calc
      _ = (η/ρ*G*2/a/(A*Z))/σ := by
        congr 1
        unfold G
        field_simp
        apply (eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero nρ
          (mul_ne_zero (mul_ne_zero two_ne_zero nA) nJ)) na) (mul_ne_zero nA nZ))).2
        ring
      _ = _ := by ring

theorem small_raw114 {p q : K} (j : ℕ)
    (se : η/(k h)⁻¹^2/σ ∈ O)
    (nd : Reduces O (η/((k h)⁻¹^4*disc94 h r)) 0)
    (ne : σ ≠ 0) (nD : disc94 h r ≠ 0)
    (lo : (k h)⁻¹^8*η^j*q ∈ O)
    (eq : q = -p) : Small106 h r O η σ (j+2) p := by
  have z := (((Reduces.self (⟨_,lo⟩:O)).mul nd).mul (Reduces.self (⟨_,se⟩:O))).neg
  rw [mul_zero, zero_mul, neg_zero] at z
  change Reduces O (-((k h)⁻¹^8*η^j*q*(η/((k h)⁻¹^4*disc94 h r))*(η/(k h)⁻¹^2/σ))) 0 at z
  rw [eq] at z
  unfold Small106
  convert z using 1
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  rw [pow_add]
  field_simp
  ring

theorem ratio114 {co : ConstantsIn O} {v b d : ResidueField O} {i : ℂ}
    (chart : Chart95 h r O co v η i b d) :
    let a := realInclusion m.a
    let A := (k h)⁻¹^2
    let Z := big95 h i
    let J := little95 h i
    let ρ := Z/δ Z
    let E := ρ*Z/(2*a)
    let G := a*ρ/(2*A*J)
    E ≠ 0 → Reduces O G 0 →
    η/(k h)⁻¹^2/E ∈ O ∧ Reduces O (η/((k h)⁻¹^4*disc94 h r)) 0 := by
  intro a A Z J ρ E G ne rg
  letI : CharZero (ResidueField O) := co.characteristic
  have scale : Reduces O (η/ρ) d := by
    unfold ρ
    rw [div_div_eq_mul_div]
    exact chart.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_,_,_,nx,nd,_,_,_,_,fac,nZ,nJ,rZ,_⟩ := chart
  have nA : (k h)⁻¹^2 ≠ 0 := pow_ne_zero _ (inv_ne_zero (inc_ne (curvature_nonzero h)))
  have nρ := (div_ne_zero_iff.mp (scale.nonzero nd)).2
  have nz := mul_ne_zero (two_ne_zero : (2:ResidueField O) ≠ 0) nx
  have na : putConstant co (m.a:ℂ) ≠ 0 :=
    (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have ra : Reduces O (realInclusion m.a) (putConstant co (m.a:ℂ)) := co.specialize _
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have first := (ratios114 η E nA nρ nZ nJ (ra.nonzero na)).1
  have second := (ratios114 η 1 nA nρ nZ nJ (ra.nonzero na)).2
  change η/(k h)⁻¹^2/E = η/ρ*(E/E)*(2*a)/(A*Z) at first
  rw [div_self ne,mul_one] at first
  rw [fac,← pow_mul,show 2*2=4 from rfl,div_one,div_one] at second
  rw [first,second]
  refine ⟨as_member ((scale.mul (two.mul ra)).div rZ nz),?_⟩
  have q := (((scale.mul rg).mul two).div ra na).div rZ nz
  rwa [mul_zero,zero_mul,zero_div,zero_div] at q

end QSR.Integration.Ord.AxisField.Lower
