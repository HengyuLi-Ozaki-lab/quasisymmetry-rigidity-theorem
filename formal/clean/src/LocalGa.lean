import ReadGa
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.TraceGa
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack Time0s EndW0r Time0t
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 60000000
set_option maxRecDepth 80000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}

def speed (h : Ready u m) := mass h / δ (mass h)

theorem local_clock {n : ℕ} {g : Fin n → K}
    (gen : intrinsic h = IntermediateField.adjoin ℂ (Set.range g))
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1)
    (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O)
    (out : mass h ∉ O) (ik : k h∈O) :
    speed h ≠ 0 ∧ Reduces O (speed h) 0 ∧ LogW1e h O (speed h) ∧ Still75 h O (speed h) := by
  have fail := mass_clock gen rank r rows co out ik
  have ny : mass h ≠ 0 := fun bad => out (bad.symm ▸ O.zero_mem)
  have nd : δ (mass h) ≠ 0 := by intro bad;rw [bad,zero_div] at fail;exact fail O.zero_mem
  have ne : speed h ≠ 0 := div_ne_zero ny nd
  have sm : Reduces O (speed h) 0 := (small_iff ne).mpr (by rw [speed,inv_div];exact fail)
  refine ⟨ne,sm,pole_clockW0 gen rank co (mass_mem h) out ?_⟩
  rw [speed,div_mul_cancel₀ _ nd,div_self ny]
  exact O.one_mem

theorem finite_ratio (r : Remaining) (rows : FieldRows h r) (co : ConstantsIn O)
    (out : mass h ∉ O) (ik : k h∈O) (ne : speed h ≠ 0) (lg : LogW1e h O (speed h)) :
    speed h * W h ∈ O := by
  by_contra bad
  let e := speed h
  let B := (mass h)⁻¹
  let q := B * U₀ h
  have ny : mass h ≠ 0 := fun z => out (z.symm ▸ O.zero_mem)
  have ny' : B*mass h=1 := inv_mul_cancel₀ ny
  have sb : Reduces O B 0 := (small_iff (inv_ne_zero ny)).mpr (by rw [inv_inv];exact out)
  have nq : q≠0 := mul_ne_zero (inv_ne_zero ny) (pow_ne_zero 2 (inc_ne (curvature_nonzero h)))
  have sq : Reduces O (q/e) 0 := by
    apply (small_iff (div_ne_zero nq ne)).mpr
    have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
    have nw : W h ≠ 0 := fun z => ny (by rw [mass,z,mul_zero])
    rw [inv_div,show e/q=speed h*W h by unfold q B mass U₀ e;field_simp;ring]
    exact bad
  have mg : B*mass h∈O := ny'.symm ▸ O.one_mem
  have ll : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mx := ll (first_coords h).2.2.2
  have ix : e*X h∈O := by
    unfold X
    rw [←mul_div_assoc]
    exact lg _ (ll (first_coords h).1)
  have red (i : ℕ) (hi : i ≠ 0) (a : K) (ha : e^i*a∈O) :
      Reduces O (q^i*a) 0 := by
    have z := sq.pow i
    rw [zero_pow hi] at z
    have t := smulW1f z ha
    have nex : e ≠ 0 := ne
    rw [div_pow,←mul_assoc,div_mul_cancel₀ _ (pow_ne_zero i nex)] at t
    exact t
  have dm (i : ℕ) (hi : i ≠ 0) :
      Reduces O (B*q^i*δ^[i] (mass h)) 0 := by
    have t := multW1i h lg (mass_mem h) mg i
    rw [mul_comm B,mul_assoc] at t
    rw [mul_comm B,mul_assoc]
    exact red i hi _ t
  have dx (i : ℕ) : Reduces O (q^(i+1)*δ^[i] (X h)) 0 := by
    have t := multW1i h lg mx ix i
    rw [←pow_succ'] at t
    exact red _ (Nat.succ_ne_zero _) _ t
  have ri (i : ℝ) : Reduces O (realInclusion i) _ := co.specialize (i:ℂ)
  have c : Reduces O (q68 h) _ := (ri m.a).mul (ri m.b)
  have iu : Reduces O (U₀ h) _ := Reduces.self (O:=O) ⟨_,O.pow_mem ik 2⟩
  have bx : Reduces O (q * X h) 0 := by simpa only [zero_add,pow_one,Function.iterate_zero_apply] using dx 0
  have yd : Reduces O (B*q*δ (mass h)) 0 := by simpa only [pow_one,Function.iterate_one] using dm 1 one_ne_zero
  have y0 : Reduces O (B*mass h) 1 := by rw [ny'];exact Reduces.one O
  have t := reduceRow co (ri m.a) c (ri m.lam) (ri r.K₀) (ri (r.p₂ 0)) (ri (r.p₂ 1))
    (ri (r.p₂ 2)) sb iu y0 bx (dx 1) (dx 2) yd (dm 2 (by decide)) (dm 3 (by decide))
  rw [valueRow] at t
  have van := actual r rows
  dsimp only at van
  have eq := scaleRow (realInclusion m.a) (q68 h) (realInclusion m.lam) (realInclusion r.K₀)
    (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2)) B
    (U₀ h) (mass h) (X h) (δ (X h)) (δ (δ (X h))) (δ (mass h)) (δ (δ (mass h)))
    (δ (δ (δ (mass h))))
  rw [van,mul_zero] at eq
  exact one_ne_zero (t.unique (eq ▸ Reduces.zero O))

end QSR.Integration.Ord.AxisField.Lower.TraceGa
