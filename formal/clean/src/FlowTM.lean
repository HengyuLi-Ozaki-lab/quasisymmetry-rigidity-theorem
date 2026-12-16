import BasicTM
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTM
open FaceZ





open Time0s Time0t EndW0r CommonTB CommonTL
open CommonTF (Clock frame_x act)
variable {r : Remaining} {E ρ x : K} {χ : ℂ}
variable {d v y : ResidueField O} {p : Panel h O ρ d}

theorem seed_succ (i : ℕ) : seed K (i+1)=-(↑(i+1):K)*seed K i := rfl

theorem seed_mem (h : Ready u m) (i : ℕ) : seed K i∈intrinsic h := by
  induction i with
  | zero => exact neg_mem (one_mem _)
  | succ i hi => exact mul_mem (neg_mem ((intrinsic h).natCast_mem _)) hi

theorem seed_deriv (i : ℕ) : δ (seed K i)=0 := by
  induction i with
  | zero => change δ (-(1:K))=0;rw [map_neg,Derivation.map_one_eq_zero,neg_zero]
  | succ i hi =>
    rw [seed_succ,Derivation.leibniz,hi,map_neg,Derivation.map_natCast]
    simp

theorem Site.driftbound (s : Site h r O χ) :
    (drift h-q68 h)/eps h^2∈O := by
  have ne := s.clock.ne
  have nw := right_ne_zero_of_mul_eq_one s.part
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have nc : χ≠0 := (CommonTL.label s.law).2
  have unit := (Reduces.one O).div s.ru ((map_ne_zero _).mpr nc)
  rw [one_div] at unit
  have iv : (rawU h)⁻¹∈O := as_member unit
  have ik : (k h)⁻¹∈O := by
    have s0 := O.toSubring.mul_mem iv (O.pow_mem (as_member s.clock.se) 2)
    rw [rawU,mul_inv,mul_comm ((eps h^2)⁻¹),inv_mul_cancel_right₀ (pow_ne_zero 2 ne)] at s0
    rw [←inv_pow] at s0
    exact Spectrum0x.square s0
  let a := realInclusion m.a
  let l := realInclusion m.lam
  have ia : a∈O := s.co (m.a:ℂ)
  have il : l∈O := s.co (m.lam:ℂ)
  have two : (2:K)∈O := by simpa only [Nat.cast_ofNat] using natCast_mem O.toSubring 2
  have v : (-(a*l)+a^2*(k h)⁻¹^2+2*a*torque h)*(rawU h)⁻¹∈O :=
    O.toSubring.mul_mem (O.toSubring.add_mem (O.toSubring.add_mem
      (O.toSubring.neg_mem (O.toSubring.mul_mem ia il))
      (O.toSubring.mul_mem (O.pow_mem ia 2) (O.pow_mem ik 2)))
      (O.toSubring.mul_mem (O.toSubring.mul_mem two ia) s.tv)) iv
  have law : δ (W h)+q68 h+W h^2=a*l/k h^2-a^2/k h^4-2*(a*torque h/k h^2) := shear_law h
  have eq : drift h= -δ (W h)-W h^2 := by
    rw [drift,eps,Derivation.leibniz_inv,smul_eq_mul]
    field_simp
  rw [eq]
  convert v using 1
  rw [rawU]
  simp only [mul_inv,←inv_pow,div_eq_mul_inv] at law ⊢
  linear_combination -(eps h)⁻¹^2*law

theorem Site.drift_mem (s : Site h r O χ) : drift h∈intrinsic h := by
  exact div_mem (sub_mem (intrinsic_stable h _ s.clock.me) (one_mem _)) (pow_mem s.clock.me 2)

theorem Site.u_mem (s : Site h r O χ) : rawU h∈intrinsic h :=
  mul_mem (pow_mem s.clock.me 2) (pow_mem (show k h∈intrinsic h from (intrinsic_jets h 0).1) 2)

theorem Site.cu_mem (s : Site h r O χ) : corrU h χ∈intrinsic h :=
  div_mem (sub_mem s.u_mem ((intrinsic h).algebraMap_mem _)) (pow_mem s.clock.me 2)

theorem Site.cx_mem (s : Site h r O χ) (i : ℕ) : corrX h i∈intrinsic h :=
  div_mem (sub_mem (s.x_mem i).1 (seed_mem h i)) (pow_mem s.clock.me 2)

theorem Site.rawx (s : Site h r O χ) (i : ℕ) :
    rawX h i=seed K i+eps h^2*corrX h i := by
  rw [corrX,mul_div_cancel₀ _ (pow_ne_zero 2 s.clock.ne)]
  ring

theorem Site.rawu (s : Site h r O χ) : rawU h=turn χ+eps h^2*corrU h χ := by
  rw [corrU,mul_div_cancel₀ _ (pow_ne_zero 2 s.clock.ne)]
  ring

theorem Site.de (s : Site h r O χ) : δ (eps h)-1=eps h^2*drift h :=
  (mul_div_cancel₀ _ (pow_ne_zero 2 s.clock.ne)).symm

theorem deltaPart (E x : K) :
    act E (E^2*x)=E^2*(act E x+2*δ E*x) := by
  rw [act,act,Derivation.leibniz,Derivation.leibniz_pow]
  simp only [smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,pow_one]
  ring

theorem Site.ladder (s : Site h r O χ) (i : ℕ) :
    corrX h (i+1)=act (eps h) (corrX h i)+(2-(↑(i+1):K))*δ (eps h)*corrX h i-
      (↑(i+1):K)*seed K i*drift h := by
  apply mul_left_cancel₀ (pow_ne_zero 2 s.clock.ne)
  have q := shiftX h i
  rw [s.rawx (i+1),s.rawx i,seed_succ] at q
  have e : act (eps h) (seed K i+eps h^2*corrX h i) =
      eps h^2*(act (eps h) (corrX h i)+2*δ (eps h)*corrX h i) := by
    rw [←deltaPart,act,act,map_add,seed_deriv,zero_add]
  rw [e] at q
  linear_combination q-((↑(i+1):K)*seed K i)*s.de

theorem Site.lift (s : Site h r O χ) :
    act (eps h) (corrU h χ)+2*δ (eps h)*corrU h χ =
      2*(drift h+corrX h 0)*rawU h := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have dk : δ (k h)=X h*k h := (div_mul_cancel₀ _ nk).symm
  have q : act (eps h) (rawU h)=2*(δ (eps h)+rawX h 0)*rawU h := by
    rw [act,rawU,rawX,pow_one,Function.iterate_zero_apply,Derivation.leibniz,
      Derivation.leibniz_pow,Derivation.leibniz_pow]
    simp only [smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,pow_one,dk]
    ring
  have t : δ (turn χ)=0 := δ.map_algebraMap _
  have u : act (eps h) (rawU h)=eps h^2*(act (eps h) (corrU h χ)+2*δ (eps h)*corrU h χ) := by
    rw [←deltaPart,act,act,s.rawu,map_add,t,zero_add]
  rw [u,s.rawx 0,show seed K 0= -1 by rfl] at q
  apply mul_left_cancel₀ (pow_ne_zero 2 s.clock.ne)
  linear_combination q+2*rawU h*s.de

theorem Site.allX (s : Site h r O χ) (low : corrX h 0∈O)
    (i : ℕ) : corrX h i∈O := by
  induction i with
  | zero => exact low
  | succ i ih =>
    have a : (↑(i+1):K)∈O := natCast_mem O.toSubring _
    have b : (2:K)∈O := by simpa only [Nat.cast_ofNat] using natCast_mem O.toSubring 2
    have c : seed K i∈O := by
      clear ih
      induction i with
      | zero => exact O.toSubring.neg_mem O.one_mem
      | succ j hj =>
        rw [seed_succ]
        exact O.toSubring.mul_mem (O.toSubring.neg_mem (natCast_mem O.toSubring _))
          (hj (natCast_mem O.toSubring _))
    rw [s.ladder]
    exact O.toSubring.sub_mem (O.toSubring.add_mem
      (as_member (s.clock.still _ (s.cx_mem _) ih)) (O.toSubring.mul_mem
        (O.toSubring.mul_mem (O.toSubring.sub_mem b a) (as_member s.clock.de)) ih))
      (O.toSubring.mul_mem (O.toSubring.mul_mem a c) s.rem)

end CommonTM
end QSR.Integration.Ord.AxisField.Lower
