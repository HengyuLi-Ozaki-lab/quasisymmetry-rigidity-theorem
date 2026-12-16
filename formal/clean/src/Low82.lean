import Cost82
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

variable {F : Type} [Field F] {O : ValuationSubring F} {t η σ : F}
    {v : ℕ → F} {n j : ℕ} {p : Raw}

theorem mono82 {m : ℕ} (st : Reduces O t 0) (nt : t ≠ 0) (ns : σ ≠ 0)
    (ss : Reduces O σ 0) (es : η/t^2/σ ∈ O)
    (slots : ∀ i : ℕ, i < 36 → t ^ wt77 i * η ^ speed77 i * v i / σ^higher82 i ∈ O)
    (ok : cost82 n j m = true) : Reduces O (t^n * η^j * Pack.value v m / σ) 0 := by
  let a := cost63 wt77 m 36
  let c := cost63 speed77 m 36
  let z := cost63 higher82 m 36
  let u := j-c
  let d := z+u
  let i := n+2*u-a
  have whole : t^a * η^c * Pack.value v m / σ^z ∈ O := by
    have raw : ∏ k ∈ Finset.range 36,
        (t ^ wt77 k * η ^ speed77 k * v k / σ^higher82 k)^digit m k ∈ O := by
      apply O.prod_mem
      intro k hk
      exact O.pow_mem (slots k (Finset.mem_range.mp hk)) _
    simp only [div_pow,mul_pow,← pow_mul,Finset.prod_div_distrib,Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum] at raw
    simp only [a,c,z,cost_sumx,Pack.value]
    exact raw
  change (Nat.ble c j && Nat.ble (a+2*c) (n+2*j) &&
      (Nat.ble 2 d || (Nat.ble 1 d && Nat.ble (a+2*c+1) (n+2*j)))) = true at ok
  simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq] at ok
  obtain ⟨⟨hc,le⟩,gap⟩ := ok
  have hd : 1 ≤ d := by omega
  have tp : t^i*t^a = t^n*(t^2)^u := by
    rw [← pow_mul,← pow_add,← pow_add,show i+a = n+2*u by unfold i u;omega]
  have ep : η^u*η^c = η^j := by rw [← pow_add, Nat.sub_add_cancel hc]
  have sp : σ^(d-1)/(σ^z*σ^u) = 1/σ := by
    rw [← pow_add, div_eq_div_iff (pow_ne_zero _ ns) ns,one_mul,← pow_succ,Nat.sub_add_cancel hd]
  have fact : t^n * η^j * Pack.value v m / σ =
      (t^i * σ^(d-1) * (η/t^2/σ)^u) * (t^a*η^c*Pack.value v m/σ^z) := by
    rw [div_pow,div_pow,show t^i * σ^(d-1) * (η^u/(t^2)^u/σ^u) * (t^a*η^c*Pack.value v m/σ^z) =
      ((t^i*t^a)/(t^2)^u) * (η^u*η^c) * Pack.value v m * (σ^(d-1)/(σ^z*σ^u)) by ring,
      tp,ep,sp,mul_div_cancel_right₀ _ (pow_ne_zero _ (pow_ne_zero _ nt))]
    ring
  rw [fact]
  have out := (((st.pow i).mul (ss.pow (d-1))).mul (Reduces.self (⟨_,O.pow_mem es u⟩ : O))).mul
    (Reduces.self (⟨_,whole⟩ : O))
  rcases gap with fast|strict
  · rw [zero_pow (by omega : d-1 ≠ 0),mul_zero,zero_mul,zero_mul] at out
    exact out
  · rw [zero_pow (by unfold i u; omega : i ≠ 0),zero_mul,zero_mul,zero_mul] at out
    exact out

theorem low_raw82 (st : Reduces O t 0) (nt : t ≠ 0) (ns : σ ≠ 0)
    (ss : Reduces O σ 0) (es : η/t^2/σ ∈ O)
    (slots : ∀ i : ℕ, i < 36 → t ^ wt77 i * η ^ speed77 i * v i / σ^higher82 i ∈ O)
    (ok : inside82 n j p = true) :
    Reduces O (t^n * η^j * p.meaning v / σ) 0 := by
  induction p with
  | nil =>
    change Reduces O (_ * 0 / σ) 0
    rw [mul_zero,zero_div]
    exact Reduces.zero O
  | node m u p ih =>
    obtain ⟨yes,q⟩ := Bool.and_eq_true_iff.mp ok
    have z : Reduces O (u:F) (u:ResidueField O) :=
      ⟨(u:O),map_intCast O.subtype u,map_intCast _ _⟩
    have out := (z.mul (mono82 st nt ns ss es slots yes)).add (ih q)
    rw [Raw.mn,mul_add,add_div,mul_left_comm _ (u:F),mul_div_assoc]
    rwa [mul_zero,zero_add] at out

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}

theorem low82 (h : Ready u m) (r : Remaining) {O : ValuationSubring K}
    {η σ : K} (co : ConstantsIn O) (st : Reduces O (k h)⁻¹ 0) (ns : σ ≠ 0)
    (ss : Reduces O σ 0) (es : η/(k h)⁻¹^2/σ ∈ O)
    (slots : ∀ i : ℕ, i<36 → (k h)⁻¹ ^ wt77 i * η ^ speed77 i * symbol55 h r i / σ^higher82 i ∈ O)
    (n j : ℕ) (t : Term55) (cert : check82 n j (Pack.runCode t) = true) :
    Reduces O ((k h)⁻¹ ^ n * η^j * read55 h r t / σ) 0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  let p := Pack.runCode t
  obtain ⟨ok,v⟩ := Bool.and_eq_true_iff.mp cert
  obtain ⟨np,_,eq⟩ := runCode_spec h r t ok
  have num := low_raw82 st (inv_ne_zero (inc_ne (curvature_nonzero h))) ns ss es slots v
  rw [eq] at num
  have nat : Reduces O (p.s:K) (p.s:ResidueField O) := by
    simpa only [map_natCast] using co.specialize (p.s:ℂ)
  have a : Reduces O (realInclusion m.a) _ := co.specialize (m.a:ℂ)
  have den := nat.mul (a.pow p.d)
  have nz : (p.s:ResidueField O) * (putConstant co (m.a:ℂ))^p.d ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr np)
      (pow_ne_zero _ ((map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)))
  have out := num.div den nz
  have kn : k h ≠ 0 := inc_ne (curvature_nonzero h)
  change Reduces O (((k h)⁻¹^(n+p.d) * η^j * (read55 h r t * (p.s:K) *
      (k h * realInclusion m.a)^p.d) / σ) / ((p.s:K)*(realInclusion m.a)^p.d)) (0 / _) at out
  rw [zero_div,pow_add,mul_pow,show (k h)⁻¹^n * (k h)⁻¹^p.d * η^j *
      (read55 h r t * (p.s:K) * (k h ^ p.d * (realInclusion m.a)^p.d)) / σ =
      ((k h)⁻¹^n * η^j * read55 h r t / σ) * ((p.s:K)*(realInclusion m.a)^p.d) *
        ((k h)⁻¹^p.d * (k h)^p.d) by ring,
      ← mul_pow,inv_mul_cancel₀ kn,one_pow,mul_one,mul_div_cancel_right₀ _ (den.nonzero nz)] at out
  exact out

end QSR.Integration.Ord.AxisField.Lower
