import NearW0f
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 65000000
set_option maxRecDepth 36000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K}

theorem shift0f {μ X a b d e : K} {T S E : ResidueField O} {β : ℂ}
    (l2 : intrinsic h = L h 2) (f : Fiber δ (k h) (j h))
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1) (co : ConstantsIn O) (pole : j h ∉ O)
    (c : Clock0b h O μ (-1)) (mw : Reduces O (μ*W h) (-1)) (mx : X ∈ intrinsic h)
    (rx : Reduces O X (putConstant co β))
    (nt : T ≠ 0) (ns : S ≠ 0)
    (ra : Reduces O a (-3*T*S)) (rb : Reduces O b (T*S)) (rd : Reduces O d (2*T*S))
    (re : Reduces O e E)
    (eq : a*X + b*(δ X/W h) + d*(δ (δ X)/W h^2) + e = 0)
    (red : -3*T*S*(putConstant co β)+E=0)
    (sw : Reduces O (W h)⁻¹ 0) (near : Near0f O (W h) (a*algebraMap ℂ K β+e)) :
    W h * (X-algebraMap ℂ K β) ∈ O := by
  letI : CharZero (ResidueField O) := co.characteristic
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  let r := algebraMap ℂ K β
  let Y := W h * (X-r)
  have nw := right_ne_zero_of_mul (mw.nonzero (neg_ne_zero.mpr one_ne_zero))
  have ml : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun n _ => seeds δ _ _ n)
  have mW := ml (first_coords h).2.1
  have my : Y ∈ intrinsic h := mul_mem mW (sub_mem mx ((intrinsic h).algebraMap_mem β))
  have sy : Reduces O (Y/W h) 0 := by
    dsimp only [Y]
    rw [mul_div_cancel_left₀ _ nw]
    simpa only [sub_self] using rx.sub (co.specialize β)
  have ve := (ra.mul (co.specialize β)).add re
  rw [red] at ve
  have me := Near0f.zero co nw sw near ve
  let n := δ (W h)/W h^2
  let m := δ (δ (W h))/W h^3
  have rn := next0e h c mw mW (head0e O nw)
  have rm := next0e h c mw (intrinsic_stable h _ mW) rn
  change Reduces O n _ at rn
  change Reduces O m _ at rm
  push_cast at rn rm
  rw [mul_one] at rn
  rw [mul_one,neg_mul, mul_neg, neg_neg,mul_one] at rm
  have two : Reduces O (2:K) 2 := by simpa only [map_ofNat] using co.specialize 2
  have a' := (ra.sub (rb.mul rn)).add (rd.mul ((two.mul (rn.pow 2)).sub rm))
  have b' := rb.sub ((two.mul rd).mul rn)
  have dr : δ r = 0 := Derivation.map_algebraMap _ _
  have dy : δ Y = W h*δ X + (X-r)*δ (W h) := by
    dsimp only [Y]
    rw [Derivation.leibniz,map_sub,dr,sub_zero,smul_eq_mul,smul_eq_mul]
  have ddy : δ (δ Y) = W h*δ (δ X)+2*δ (W h)*δ X+(X-r)*δ (δ (W h)) := by
    rw [dy,map_add,Derivation.leibniz,Derivation.leibniz,map_sub,dr,sub_zero]
    simp only [smul_eq_mul]
    ring
  have u : δ Y/W h = n*Y+W h*(δ X/W h) := by
    rw [dy];dsimp only [n,Y]
    field_simp [nw]
    ring
  have v : δ (δ Y)/W h^2 = m*Y+2*n*(W h*(δ X/W h))+W h*(δ (δ X)/W h^2) := by
    rw [ddy];dsimp only [m,Y,n]
    field_simp [nw]
    ring
  obtain ⟨q,rr,_⟩ := indicial0f h l2 f rank co pole c mw my sy a' b' rd
    (Reduces.self (⟨_,me⟩ : O))
    (by
      change _ + W h*(a*r+e) = 0
      rw [v,u]
      dsimp only [Y]
      linear_combination W h * eq)
    (by
      intro l lo hi bad
      have p : T*S*((l-2)*(2*l+1)) = 0 := by linear_combination bad
      rcases mul_eq_zero.mp ((mul_eq_zero.mp p).resolve_left (mul_ne_zero nt ns)) with k|k
      · obtain ⟨i,j,ni,_,hh⟩ := hi
        apply (show ((i+j:ℕ):ResidueField O) ≠ 0 from Nat.cast_ne_zero.mpr (by omega))
        push_cast
        linear_combination -hh - (i:ResidueField O)*k
      obtain ⟨i,j,ni,_,hh⟩ := lo
      apply (show ((i+2*j:ℕ):ResidueField O) ≠ 0 from Nat.cast_ne_zero.mpr (by omega))
      push_cast
      linear_combination (i:ResidueField O)*k - 2*hh)
  exact as_member rr

end QSR.Integration.Ord.AxisField.Lower

