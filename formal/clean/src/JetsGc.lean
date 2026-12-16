import UnitGb
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ShearGc
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ ShearGb
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 65000000
set_option maxRecDepth 65000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {e s t : K} {κ : ResidueField O}

abbrev Chart (h : Ready u m) (O : ValuationSubring K) (e : K) (κ : ResidueField O) :=
  ShearGb.Local h O e 1 (-1) κ

structure ReadAt (h : Ready u m) (O : ValuationSubring K) (e γ z : K)
    (d v : ResidueField O) : Prop where
  mg : γ ∈ intrinsic h
  ng : γ ≠ 0
  mz : z ∈ intrinsic h
  dg : Reduces O (e*δ γ/γ) (-d)
  value : Reduces O (γ*z) v

variable {γ z : K} {d v : ResidueField O}

theorem ReadAt.next (a : ReadAt h O e γ z d v) (g : Chart h O e κ) :
    ReadAt h O e (γ*e) (δ z) (d+1) (d*v) := by
  have ne := g.ne
  have ng := a.ng
  refine ⟨mul_mem a.mg g.me,mul_ne_zero ng ne,intrinsic_stable h _ a.mz,?_,
    jetW1i h g.still a.mg ng a.mz a.dg a.value⟩
  rw [neg_add]
  convert a.dg.add g.de using 1
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  field_simp
  ring

noncomputable def rf {F : Type} [Field F] (d : F) : ℕ → F :=
  @Nat.rec (fun _ => F) 1 (fun i u => (d+i)*u)

theorem ReadAt.run (a : ReadAt h O e γ z d v) (g : Chart h O e κ) (j : ℕ) :
    ReadAt h O e (γ*e^j) (δ^[j] z) (d+j) (rf d j*v) := by
  induction j with
  | zero => simpa only [pow_zero,mul_one,Function.iterate_zero_apply,Nat.cast_zero,
      add_zero,show rf d 0=1 from rfl,one_mul] using a
  | succ i ih =>
    rw [Function.iterate_succ_apply',pow_succ,←mul_assoc,Nat.cast_succ,←add_assoc]
    rw [show rf d (i+1)=(d+i)*rf d i from rfl,mul_assoc (d+(i:ResidueField O))]
    exact ih.next g

theorem ReadAt.bound (a : ReadAt h O e γ z d v) (g : Chart h O e κ) (j : ℕ) :
    γ*e^j*δ^[j] z∈O := multW1i h g.lg a.mz (as_member a.value) j

theorem xmem (h : Ready u m) : X h∈intrinsic h := by
  have low : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  exact low (first_coords h).2.2.2

theorem simple (g : Chart h O e κ) (mz : z∈intrinsic h) (vz : Reduces O (e*z) v) :
    ReadAt h O e e z 1 v :=
  ⟨g.me,g.ne,mz,by rw [mul_div_cancel_left₀ _ g.ne];exact g.de,vz⟩

theorem regular (mz : z ∈ intrinsic h) (vz : Reduces O z v) : ReadAt h O e 1 z 0 v := by
  refine ⟨one_mem _, one_ne_zero,mz,?_,by rwa [one_mul]⟩
  rw [Derivation.map_one_eq_zero,mul_zero,div_one,neg_zero]
  exact Reduces.zero O

theorem ratio (g : Chart h O e κ) (mz : z∈intrinsic h) (vz : Reduces O (z/e) v) :
    ReadAt h O e e⁻¹ z (-1) v := by
  refine ⟨inv_mem g.me, inv_ne_zero g.ne,mz,?_,by rwa [mul_comm,←div_eq_mul_inv]⟩
  have ne := g.ne
  rw [show e*δ e⁻¹/e⁻¹ = -(δ e) by
    rw [Derivation.leibniz_inv,smul_eq_mul];field_simp;ring]
  exact g.de.neg

end QSR.Integration.Ord.AxisField.Lower.ShearGc
