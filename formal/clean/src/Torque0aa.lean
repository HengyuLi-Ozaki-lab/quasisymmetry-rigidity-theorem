import Labels0aa
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Strong0aa
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 30000000
set_option maxRecDepth 90000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {e : K} {σ : ℕ → K}

theorem torque_fit (g : MovingW0j h O (X h)⁻¹ 1) (ok : X h/k h∈O)
    (gn : GainsN1s h O) : δ (torque h)/(X h)⁻¹ ∈ O := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  let A := algebraMap ℂ K (m.a:ℂ)
  let τ := inc (torsion h)
  let t := (k h)⁻¹^2
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have s : V76 h+2*A*τ = A*algebraMap ℂ K (m.lam:ℂ) - A^2*t := by
    dsimp [V76,S74,q68,A,τ,t]
    have z := shear_law h
    unfold U at z
    dsimp only at z
    field_simp at z ⊢
    apply mul_left_cancel₀ (pow_ne_zero 4 nk)
    linear_combination z
  have fixed (x y : K) (hx : δ x=0) : δ (x*y)=x*δ y := by
    rw [Derivation.leibniz,hx,smul_eq_mul,smul_eq_mul,mul_zero,add_zero]
  have a : δ A=0 := δ.map_algebraMap _
  have a2 : δ (A^2)=0 := by rw [sq,fixed _ _ a,a,mul_zero]
  have ca : δ (2*A)=0 := by
    rw [fixed _ _ (show δ (2:K)=0 by simpa only [map_ofNat] using δ.map_algebraMap (2:ℂ)),a,mul_zero]
  have eq := congrArg δ s
  rw [map_add,map_sub,fixed _ _ ca,fixed _ _ a,fixed _ _ a2,Derivation.map_algebraMap,mul_zero,zero_sub] at eq
  let e := (X h)⁻¹
  have ne : e ≠ 0 := g.ne
  have mt : t∈intrinsic h := pow_mem (inv_mem (intrinsic_jets h 0).1) 2
  have dt : δ t/e∈O := by
    have i : (e^2)⁻¹*t∈O := by
      convert O.pow_mem ok 2 using 1
      rw [←inv_pow,show e⁻¹=X h from inv_inv _]
      dsimp only [t]
      rw [div_eq_mul_inv,mul_pow]
    have v := growN1s g mt i 1
    rw [pow_one,Function.iterate_one] at v
    change (e^2)⁻¹*e*δ t∈O at v
    convert v using 1
    field_simp
    ring
  have ra := g.co.specialize (m.a:ℂ)
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using g.co.specialize (2:ℂ)
  have na := (map_ne_zero (putConstant g.co)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have un := two.mul ra
  have nn := mul_ne_zero (two_ne_zero : (2:ResidueField O)≠0) na
  have f : 2*A*(δ τ/e) = -(A^2*(δ t/e))-δ (V76 h)/e := by
    rw [← mul_div_assoc,←mul_div_assoc,←neg_div,←sub_div]
    exact congrArg (· / e) (by linear_combination eq)
  have mem := O.toSubring.sub_mem (O.toSubring.neg_mem
    (O.toSubring.mul_mem (O.pow_mem (as_member ra) 2) dt)) gn.2.2.2
  change -(A^2*(δ t/e))-δ (V76 h)/e∈O at mem
  rw [←f] at mem
  have m := as_member ((Reduces.self (⟨_,mem⟩:O)).div un nn)
  change 2*A*(δ τ/e)/(2*A)∈O at m
  rwa [mul_div_cancel_left₀ _ (un.nonzero nn)] at m

theorem torque_jets (g : MovingW0j h O e 1)
    {s : ResidueField O} (rs : Reduces O (δ (torque h)/e) s) :
    Reduces O (δ (δ (torque h))) (-s) ∧
    Reduces O (e*δ (δ (δ (torque h)))) 0 := by
  have z := intrinsic_stable h _ (torsion_mem h)
  have de : Reduces O (e*δ e/e) (-1) := by rw [mul_div_cancel_left₀ _ g.ne];exact g.de
  have inv := logInvW1jS g.ne de
  rw [div_eq_inv_mul] at rs
  have p := jetW1i h g.still (inv_mem g.me) (inv_ne_zero g.ne) z inv rs
  rw [inv_mul_cancel₀ g.ne,one_mul,neg_one_mul] at p
  exact ⟨p,g.still _ (intrinsic_stable h _ z) (as_member p)⟩
end QSR.Integration.Ord.AxisField.Lower.Strong0aa
