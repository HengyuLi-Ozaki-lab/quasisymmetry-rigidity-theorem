import FinalW0g
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 30000000
set_option maxRecDepth 36000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining)
variable {O : ValuationSubring K} {k₀ s : ℂ}

def finiteL0g (a l k₀ : ℂ) := (27*a*l*k₀^2-102*a^2)/(28*k₀^4)
def factorG0g (a k₀ : ℂ) := a^2/k₀^4
def factorC0g (l k₀ : ℂ) := (l^2-k₀^2)*5/128

def value0g (k₀ : ℂ) : K :=
  let T := algebraMap ℂ K
  let L := T (finiteL0g m.a m.lam k₀)
  let B := T (center0g m.a m.lam k₀)
  let G := T (factorG0g m.a k₀)
  let C := T (factorC0g m.lam k₀)
  (U h-L)*((U h-B)^2+G*W h^2+2*G*C)

theorem commonValue0g (co : ConstantsIn O) (hk : algebraMap ℂ K k₀ = k h)
    (nw : W h ≠ 0) (sw : (W h)⁻¹ ∈ O) (sh : Sharp0g h r O co) :
    value0g h k₀ ∈ O := by
  obtain ⟨_,b,s,hb,nb,_,rel,rs,ry,mz⟩ := sh
  have eb := (algebraMap ℂ K).injective (hb.trans hk.symm)
  subst b
  let T := algebraMap ℂ K
  let L := T (finiteL0g m.a m.lam k₀)
  let B := T (center0g m.a m.lam k₀)
  let G := T (factorG0g m.a k₀)
  let C := T (factorC0g m.lam k₀)
  let S := T s
  let Y := W h*(U h-S*W h-B)
  have e : G=-(S^2) := by
    have v : factorG0g m.a k₀ = -(s^2) := by
      unfold factorG0g
      apply (div_eq_iff (pow_ne_zero _ nb)).mpr
      linear_combination rel
    dsimp only [S,G]
    rw [v,map_neg,map_pow]
  have eγ : S*C = T (s*((m.lam:ℂ)^2-k₀^2)*5/128) := by
    dsimp only [S,C]
    rw [←map_mul]
    congr 1
    unfold factorC0g
    ring
  have rz : W h*(Y-S*C) ∈ O := by rw [eγ]; exact mz
  have my : Y ∈ O := as_member ry
  have mt : (2:K) ∈ O := natCast_mem O.toSubring 2
  have mm : (U h/W h-L*(W h)⁻¹)*(2*S*(W h*(Y-S*C))+Y^2*(W h)⁻¹) ∈ O :=
    O.toSubring.mul_mem (O.toSubring.sub_mem (as_member rs) (O.toSubring.mul_mem (co _) sw))
      (O.toSubring.add_mem (O.toSubring.mul_mem (O.toSubring.mul_mem mt (co _)) rz)
        (O.toSubring.mul_mem (O.pow_mem my 2) sw))
  convert mm using 1
  change (U h-L)*((U h-B)^2+G*W h^2+2*G*C) = _
  rw [e]
  dsimp only [Y]
  simp only [inv_eq_one_div]
  field_simp [nw]
  ring

theorem finiteValue0g (co : ConstantsIn O) (mu : U h ∈ O)
    (bound : W h^2*(U h-algebraMap ℂ K (finiteL0g m.a m.lam k₀)) ∈ O) :
    value0g h k₀ ∈ O := by
  let T := algebraMap ℂ K
  let L := T (finiteL0g m.a m.lam k₀)
  let B := T (center0g m.a m.lam k₀)
  let G := T (factorG0g m.a k₀)
  let C := T (factorC0g m.lam k₀)
  have mt : (2:K) ∈ O := natCast_mem O.toSubring 2
  have mm : (U h-L)*((U h-B)^2+2*G*C)+G*(W h^2*(U h-L)) ∈ O :=
    O.toSubring.add_mem (O.toSubring.mul_mem (O.toSubring.sub_mem mu (co _))
      (O.toSubring.add_mem (O.pow_mem (O.toSubring.sub_mem mu (co _)) 2)
        (O.toSubring.mul_mem (O.toSubring.mul_mem mt (co _)) (co _))))
      (O.toSubring.mul_mem (co _) bound)
  convert mm using 1
  change (U h-L)*((U h-B)^2+G*W h^2+2*G*C) = _
  ring

theorem finiteResidue0g (co : ConstantsIn O) (hk : algebraMap ℂ K k₀ = k h)
    (fc : Faces0e h O co) (mu : U h ∈ O) :
    Reduces O (U h) (putConstant co (finiteL0g m.a m.lam k₀)) := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨b,rb,nb,alt⟩ := fc
  obtain ⟨_,q,rq,e⟩ := alt.resolve_right (fun o => o.1 mu)
  have rk := co.specialize k₀
  rw [hk] at rk
  rw [rb.unique rk] at e nb
  have eq : q=putConstant co (finiteL0g m.a m.lam k₀) := by
    unfold finiteL0g
    simp only [map_sub,map_div₀,map_pow,map_mul,map_ofNat]
    apply (eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero _ nb))).mpr
    linear_combination e
  rwa [←eq]

end QSR.Integration.Ord.AxisField.Lower
