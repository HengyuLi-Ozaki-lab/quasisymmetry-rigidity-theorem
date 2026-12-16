import AssemblyW0f
import NearsW0f
import ShiftW0f
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 65000000
set_option maxRecDepth 36000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K}
theorem second_face0f (r : Remaining) (rows : FieldRows h r)
    (l2 : intrinsic h = L h 2) (f : Fiber δ (k h) (j h))
    (rank : Algebra.trdeg ℂ (intrinsic h) ≤ 1) (co : ConstantsIn O) (pole : j h ∉ O)
    {μ : K} (c : Clock0b h O μ (-1)) (mw : Reduces O (μ*W h) (-1))
    {b σ : ℂ} (hb : algebraMap ℂ K b = k h) (nb : b ≠ 0)
    (rs : Reduces O (U h/W h) (putConstant co σ)) (ns : putConstant co σ ≠ 0)
    (sq : (putConstant co (m.a:ℂ))^2+(putConstant co b)^4*(putConstant co σ)^2=0) :
    W h * (U h-algebraMap ℂ K σ * W h-
      algebraMap ℂ K ((m.a:ℂ)*m.lam/(2*b^2)-(m.a:ℂ)^2/b^4)) ∈ O := by
  letI : CharZero (ResidueField O) := co.characteristic
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  let s := algebraMap ℂ K σ
  let S := putConstant co σ
  let a := putConstant co (m.a:ℂ)
  let l := putConstant co (m.lam:ℂ)
  let k' := putConstant co b
  let C := algebraMap ℂ K ((m.a:ℂ)*m.lam/b^2-(m.a:ℂ)^2/b^4-(m.a:ℂ)*m.b)
  have rs' : Reduces O s S := co.specialize σ
  have rk : Reduces O (k h) k' := by rw [← hb];exact co.specialize b
  have nk : k' ≠ 0 := (map_ne_zero _).mpr nb
  have dk : δ (k h) = 0 := by rw [←hb,Derivation.map_algebraMap]
  have dC : δ C = 0 := Derivation.map_algebraMap _ _
  have ds : δ s = 0 := Derivation.map_algebraMap _ _
  have dw : δ (W h) = C - W h ^ 2 - 2*U h := by
    dsimp only [C]
    simp only [map_sub,map_div₀,map_pow,map_mul,hb]
    linear_combination shear_law h
  have ddw : δ (δ (W h)) = -2 * W h * (C - W h ^ 2 - 2*U h) - 2 * δ (U h) := by
    rw [dw,map_sub,map_sub,dC,Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul,
      Nat.cast_ofNat,show 2-1=1 from rfl,pow_one,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
      show δ (2:K) = 0 by simpa only [map_ofNat] using δ.map_algebraMap (2:ℂ),dw]
    ring
  have nw := right_ne_zero_of_mul (mw.nonzero (neg_ne_zero.mpr one_ne_zero))
  have sw : Reduces O (W h)⁻¹ 0 := by
    have ra := co.specialize (m.a:ℂ)
    have na : a ≠ 0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
    rw [shear h,mul_inv]
    simpa only [mul_zero] using (ra.inv na).mul c.sm
  have lo : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun n _ => seeds δ _ _ n)
  have mu : U h ∈ intrinsic h := lo (first_coords h).2.2.1
  have mW : W h ∈ intrinsic h := lo (first_coords h).2.1
  have ru : Level0e O (W h) 1 (U h) S := by unfold Level0e; rwa [pow_one]
  have rv := next0e h c mw mu ru
  have rz := next0e h c mw (intrinsic_stable h _ mu) rv
  change Reduces O (δ (U h)/W h^2) _ at rv
  change Reduces O (δ (δ (U h))/W h^3) _ at rz
  push_cast at rv rz
  rw [neg_mul,one_mul] at rv
  rw [neg_mul,neg_mul,one_mul,mul_neg,neg_neg] at rz
  have ra : Reduces O (realInclusion m.a) a := co.specialize _
  have rl : Reduces O (realInclusion m.lam) l := co.specialize _
  have nat (i : ℕ) : Reduces O (i:K) i := ⟨(i:O),map_natCast O.subtype _,map_natCast _ _⟩
  have mk := as_member rk
  have r8 : Reduces O (8:K) 8 := by simpa only [map_ofNat] using co.specialize 8
  have r0 := (((nat 16).mul (ra.pow 2)).mul (rk.pow 8)).add ((((nat 8).mul ra).mul rl).mul (rk.pow 10))
  have r3 := (((nat 16).mul (ra.pow 2)).mul (rk.pow 8)).add (((((nat 20).neg).mul ra).mul rl).mul (rk.pow 10))
  have r5 := ((nat 24).neg).mul (rk.pow 12)
  have r8' := (((nat 16).mul (ra.pow 2)).mul (rk.pow 8)).add (((((nat 8).neg).mul ra).mul rl).mul (rk.pow 10))
  change Reduces O (read55 h r c0W0d) _ at r0
  change Reduces O (read55 h r c3W0d) _ at r3
  change Reduces O (read55 h r c5W0d) _ at r5
  change Reduces O (read55 h r c8W0d) _ at r8'
  obtain ⟨A,B',D,e⟩ := limit0f co rs' (r8.mul (rk.pow 12)) rs rv rz sw (show C ∈ O from co _)
    r0 (m1W0d h r co mk) (m2W0d h r co mk) r3 (m4W0d h r co mk) r5
    (m6W0d h r co mk) (m7W0d h r co mk) r8' (m9W0d h r co mk)
  have norm := expand0f (C:=C) (s:=s) nw (physical0d h r rows dk)
  let X := U h - s * W h
  have dx : δ X = δ (U h) - s * (C-W h^2-2*U h) := by
    dsimp only [X]
    rw [map_sub,Derivation.leibniz,ds,smul_eq_mul,smul_eq_mul,dw,mul_zero,add_zero]
  have d2x : δ (δ X) = δ (δ (U h)) - s * (-2*W h*(C-W h^2-2*U h)-2*δ (U h)) := by
    rw [dx,← dw,map_sub,Derivation.leibniz,ds,smul_eq_mul,smul_eq_mul,mul_zero,add_zero,ddw,dw]
  have mx : X ∈ intrinsic h := sub_mem mu (mul_mem ((intrinsic h).algebraMap_mem σ) mW)
  have sx : Reduces O (X/W h) 0 := by
    dsimp only [X]
    rw [sub_div,mul_div_cancel_right₀ _ nw]
    simpa only [S,sub_self] using rs.sub rs'
  obtain ⟨q,rq,eq⟩ := indicial0f h l2 f rank co pole c mw mx sx A B' D e
    (by rw [d2x,dx];exact norm)
    (rate0f _ _ (mul_ne_zero (by norm_num : (8:ResidueField O) ≠ 0) (pow_ne_zero 12 nk)) ns)
  have saved := eq
  push_cast at eq
  have ch := first_solve0f nk ns sq eq
  rw [ch] at rq
  let β := (m.a:ℂ)*m.lam/(2*b^2)-(m.a:ℂ)^2/b^4
  have red : Reduces O X (putConstant co β) := by
    dsimp only [β]
    simpa only [map_sub,map_div₀,map_mul,map_pow,map_ofNat] using rq
  have beq : q = putConstant co β := by
    dsimp only [β]
    rw [ch]
    simp only [l,k',map_sub,map_div₀,map_mul,map_pow,map_ofNat]
  rw [beq] at saved
  have Z := next0e h c mw mx (base0e (W h) red)
  have J := next0e h c mw (intrinsic_stable h _ mx) Z
  have mZ : δ X / W h ∈ O := by
    simpa only [zero_add,pow_one] using as_member Z
  have mJ : δ (δ X) / W h^2 ∈ O := as_member J
  have t : (2:K) ∈ O := natCast_mem O.toSubring 2
  have mc : C ∈ O := co _
  have ms := as_member rs'
  have x : Near0f O (W h) (U h/W h) := by
    refine ⟨as_member rs,σ,ms,?_⟩
    convert as_member red using 1
    dsimp only [X,s]
    field_simp
    ring
  have mg := O.toSubring.sub_mem (O.toSubring.mul_mem mc (as_member sw))
    (O.toSubring.mul_mem t x.1)
  have y : Near0f O (W h) (δ (U h)/W h^2) := by
    refine ⟨as_member rv,-σ,co _,?_⟩
    rw [map_neg]
    convert O.toSubring.add_mem mZ (O.toSubring.mul_mem ms mg) using 1
    rw [dx]; dsimp only [s]
    simp only [inv_eq_one_div]
    field_simp
    ring
  have z : Near0f O (W h) (δ (δ (U h))/W h^3) := by
    refine ⟨as_member rz,2*σ,co _,?_⟩
    rw [map_mul,map_ofNat]
    convert O.toSubring.add_mem mJ (O.toSubring.mul_mem ms
      (O.toSubring.sub_mem (O.toSubring.mul_mem (O.toSubring.neg_mem t) mg)
        (O.toSubring.mul_mem t y.1))) using 1
    rw [d2x];dsimp only [s]
    simp only [inv_eq_one_div]
    field_simp
    ring
  have kn : Near0f O (W h) (k h) := by rw [←hb];exact Near0f.cst co _ _
  have hn : Near0f O (W h) (8:K) := by simpa only [map_ofNat] using Near0f.cst co (W h) (8:ℂ)
  have near := nears0f (β:=β) co nw (Near0f.cst co _ σ) (hn.mul (kn.pow 12)) x y z sw mc
    (clean_near0f h r co kn c0W0d (by decide +kernel)) (m1W0d h r co mk) (m2W0d h r co mk)
    (clean_near0f h r co kn c3W0d (by decide +kernel)) (m4W0d h r co mk)
    (clean_near0f h r co kn c5W0d (by decide +kernel)) (m6W0d h r co mk) (m7W0d h r co mk)
    (clean_near0f h r co kn c8W0d (by decide +kernel)) (m9W0d h r co mk)
  exact shift0f h l2 f rank co pole c mw mx red
    (mul_ne_zero (by norm_num : (8:ResidueField O) ≠ 0) (pow_ne_zero 12 nk)) ns
    A B' D e (by rw [d2x,dx];exact norm) saved sw near

end QSR.Integration.Ord.AxisField.Lower

