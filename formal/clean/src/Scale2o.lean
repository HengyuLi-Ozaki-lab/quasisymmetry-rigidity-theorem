import Bound2o
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f

namespace PackT
variable {O : ValuationSubring K} {e : K} {σ : ℕ → K}
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
  {h : Ready u m} {η : K}

theorem raise2o (g : Tangent69 h O η) (b : e^2/η∈O)
    {f : K} {n : ℕ} (mf : f∈intrinsic h) (a : e^n*f∈O) (i : ℕ) :
    e^(2*i+n)*δ^[i] f∈O := by
  by_cases nf : f=0
  · have f0 (j : ℕ) : δ^[j] f = 0 := by
      induction j with
      | zero => exact nf
      | succ j ih => rw [Function.iterate_succ_apply',ih,map_zero]
    rw [f0,mul_zero]
    exact O.zero_mem
  have z := O.toSubring.mul_mem (O.pow_mem b i) (O.toSubring.mul_mem a (g.jets f mf i))
  have ne := g.ne
  convert z using 1
  rw [pow_add,pow_mul,div_pow]
  field_simp
  ring

structure Jets2o (h : Ready u m) (O : ValuationSubring K) : Prop where
  co : ConstantsIn O
  ik : (k h)⁻¹∈O
  mw : W h∈O
  jk : ∀ i : ℕ, (k h)⁻¹^(2*i+1)*δ^[i] (k h)∈O
  jj : ∀ i : ℕ, (k h)⁻¹^(2*i)*δ^[i] (j h)∈O
  jx : ∀ i : ℕ, (k h)⁻¹^(2*(i+1))*δ^[i] (X h)∈O
  jt : ∀ i : ℕ, (k h)⁻¹^(2*(i+1))*δ^[i] (inc (torsion h))∈O

theorem jets2o (co : ConstantsIn O) {v t p c q z : ResidueField O}
    (g : Tangent69 h O (X h)⁻¹) (ik : Reduces O (k h)⁻¹ 0)
    (mw : W h∈O) (mu : U h ∈ O) (f : FaceW2 h O co v t p c q z) : Jets2o h O := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have na : algebraMap ℂ K (m.a:ℂ)≠0 :=
    (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have iA : (algebraMap ℂ K (m.a:ℂ))⁻¹∈O := by
    rw [←map_inv₀]
    exact co _
  have b : (k h)⁻¹^2/(X h)⁻¹∈O := by
    convert as_member ((Reduces.one O).div f.speed f.nt) using 1
    rw [inv_pow,div_eq_mul_inv,one_div,mul_inv_rev]
  refine ⟨co,as_member ik,mw,?_,?_,?_,?_⟩
  · apply raise2o g b (intrinsic_jets h 0).1
    change (k h)⁻¹^1*k h∈O
    rw [pow_one,inv_mul_cancel₀ nk]
    exact O.one_mem
  · intro i
    rw [←Nat.add_zero (2*i)]
    apply raise2o g b (intrinsic_jets h 0).2
    rw [pow_zero,one_mul]
    have e := O.toSubring.mul_mem iA mw
    rw [shear,inv_mul_cancel_left₀ na] at e
    exact e
  · intro i
    rw [Nat.mul_add,Nat.mul_one]
    have lo : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
    apply raise2o g b (lo (first_coords h).2.2.2)
    rw [div_inv_eq_mul] at b
    exact b
  · intro i
    rw [Nat.mul_add,Nat.mul_one]
    apply raise2o g b (torsion_mem h)
    convert O.toSubring.mul_mem iA mu using 1
    unfold U
    field_simp

end PackT
end QSR.Integration.Ord.AxisField.Lower
