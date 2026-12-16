import GDataW1e
import GReduceW1e
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 350000000
set_option maxRecDepth 96000

variable {Ω : Set V} {B u₀ : Target.Field} {Ψ : Scalar} {m₀ : Mark Ω B Ψ}
variable (h : Ready u₀ m₀) (r : Remaining) {O : ValuationSubring K} {ε : K}

private theorem bandW1e (co : ConstantsIn O)
    {κ : ResidueField O} (rk : Reduces O (k h) κ) (nk : κ ≠ 0)
    (se : Reduces O ε 0) {n b : ℕ}
    (base : Basis59 O ε 1 (symbol55 h r) 4 0)
    (lim : n < 99) (P p : Term55) (zero : Reduces O (ε^(n+1)*read55 h r P) 0)
    (ok : check59 4 n b (runCode (.sub P p)) = true) :
    Reduces O (ε^(n+1)*read55 h r p) 0 := by
  have u : Reduces O (Pack.basis (symbol55 h r)) (κ*putConstant co (m₀.a:ℂ)) :=
    rk.mul (co.specialize (m₀.a:ℂ))
  have nz : κ*putConstant co (m₀.a:ℂ) ≠ 0 :=
    mul_ne_zero nk ((map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m₀.a_ne))
  have t := data_band co (as_member se) base u nz (runCode_spec h r _) ok lim
  change Band O ε 1 0 n b (read55 h r P-read55 h r p) at t
  have m := t.mem
  change ε^n*(1:K)^b*(read55 h r P-read55 h r p) ∈ O at m
  rw [one_pow,mul_one] at m
  have q := se.mul (Reduces.self (⟨_,m⟩:O))
  rw [zero_mul] at q
  change Reduces O (ε*(ε^n*(read55 h r P-read55 h r p))) 0 at q
  rw [← mul_assoc,← pow_succ',mul_sub] at q
  have p₁ := zero.sub q
  rwa [sub_sub_cancel,sub_zero] at p₁

private theorem physicalW1e (rows : FieldRows h r) (co : ConstantsIn O)
    {κ : ResidueField O} (rk : Reduces O (k h) κ) (nk : κ ≠ 0)
    (se : Reduces O ε 0) (base : Basis59 O ε 1 (symbol55 h r) 4 0) :
    Reduces O (ε^5*read55 h r Q_rW1d) 0 ∧ Reduces O (ε^6*read55 h r G_TopW1e) 0 := by
  have p0 : read55 h r originalP59 = 0 := rowP_zero h r rows
  have h0 : read55 h r originalH59 = 0 := hstar_read h r rows
  have pp : read55 h r F_PW1c = 0 := by
    change realInclusion m₀.a*k h^4*read55 h r originalP59 = 0
    rw [p0,mul_zero]
  have rr : read55 h r Q_DW1d = 0 := by
    change realInclusion m₀.a*k h^5*δ (read55 h r originalP59) = 0
    rw [p0,map_zero,mul_zero]
  have r₁ : Reduces O (ε^5 * read55 h r Q_DW1d) 0 := by
    rw [rr,mul_zero]
    exact Reduces.zero O
  have g₁ : Reduces O (ε^6*read55 h r G_FullW1e) 0 := by
    have g := glowW1c h r rows co rk nk se base
    change Reduces O (ε^6 * (1:K)^4 * read55 h r GW1c) 0 at g
    rw [one_pow,mul_one] at g
    have ra : Reduces O (realInclusion m₀.a) (putConstant co (m₀.a:ℂ)) := co.specialize _
    have six : Reduces O 6 6 := by simpa only [map_ofNat] using co.specialize (6:ℂ)
    have q := (((six.mul ra).mul (rk.pow 4)).mul g)
    rw [mul_zero] at q
    change Reduces O (ε^6*(6*realInclusion m₀.a*k h^4*read55 h r GW1c -
        read55 h r G_rCoefW1e*read55 h r Q_DW1d+
        read55 h r G_hCoefW1e*(k h^5*read55 h r originalH59)-
        read55 h r G_pCoefW1e*read55 h r F_PW1c)) 0
    rw [rr,h0,pp]
    convert q using 1
    ring
  exact ⟨bandW1e h r co rk nk se base (n:=4) (b:=3) (by decide)
    Q_DW1d Q_rW1d r₁ checkDW1d,
    bandW1e h r co rk nk se base (n:=5) (b:=4) (by decide)
      G_FullW1e G_TopW1e g₁ checkGW1e⟩

theorem fieldW1e (rows : FieldRows h r) (curve : CurveFastW1b h) (clock : ClockW1c h)
    (inc : ∀ z ∈ Positions h, z ∈ O) (out : X h ∉ O) (co : ConstantsIn O)
    {u d f m y z t : ResidueField O}
    (ru : Reduces O (k h^3*(δ (j h)/δ (k h))) u)
    (rd : Reduces O (k h^4*(δ (δ (j h)/δ (k h))/δ (k h))) d)
    (rf : Reduces O (k h^5*(δ (δ (δ (j h)/δ (k h))/δ (k h))/δ (k h))) f)
    (rm : Reduces O (k h^6*(δ (δ (δ (δ (j h)/δ (k h))/δ (k h))/δ (k h))/δ (k h))) m)
    (ry : Reduces O (((δ (k h))⁻¹)^2*(k h*δ^[2] (k h))) y)
    (rz : Reduces O (((δ (k h))⁻¹)^3*(k h^2*δ^[3] (k h))) z)
    (rt : Reduces O (((δ (k h))⁻¹)^4*(k h^3*δ^[4] (k h))) t) :
    rW1e u d f m y z t = 0 ∧ gW1e u d f m y z t = 0 := by
  obtain ⟨_,jets⟩ := clock O inc out
  obtain ⟨bad,_,κ,c,rk,_,nk,_,_⟩ := curve.2 O inc out
  obtain ⟨mk,mw⟩ := positions_mem h
  have mj := (shear_first h mk mw).1
  let ε := (δ (k h))⁻¹
  let D := fun a : K => δ a/δ (k h)
  let q := D (j h)
  obtain ⟨e,one,_,s⟩ := pole_inverse bad
  have se : Reduces O ε 0 := ⟨e,eq_inv_of_mul_eq_one_left one,s⟩
  have dk : δ (k h) ≠ 0 := right_ne_zero_of_mul (one.trans_ne one_ne_zero)
  have unit : ε*δ (k h)=1 := inv_mul_cancel₀ dk
  have defn (a : K) : δ a=D a*δ (k h) := (div_mul_cancel₀ _ dk).symm
  obtain ⟨rU,rV,rW,rR⟩ := finite_chainW1c (k:=k h) (j:=j h) (ε:=ε) co unit
    (defn _) (defn q) (defn (D q)) (defn (D (D q))) ru rd rf rm ry rz rt
  have base : Basis59 O ε 1 (symbol55 h r) 4 0 := by
    apply basisW1c h r co (as_member rk) (inc _ mj) (by decide)
    intro n _ _
    change ε^n*(1:K)^(n-1)*δ^[n] (k h) ∈ O ∧ ε^n*(1:K)^(n-1)*δ^[n] (j h) ∈ O
    simp only [one_pow,mul_one]
    exact jets n
  obtain ⟨rawR,rawG⟩ := physicalW1e h r rows co rk nk se base
  have rx : Reduces O (ε*δ (k h)) 1 := by rw [unit];exact Reduces.one _
  have ra : Reduces O (realInclusion m₀.a) (putConstant co (m₀.a:ℂ)) := co.specialize _
  have na := (map_ne_zero (putConstant co)).mpr (Complex.ofReal_ne_zero.mpr m₀.a_ne)
  exact reduceGW1e co rx ry rz rt rU rV rW rR ra na rawR rawG

end QSR.Integration.Ord.AxisField.Lower
