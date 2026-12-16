import AnchorW2
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) {O : ValuationSubring K} {η : K}

private theorem nextJetW2 {h : Ready u m} {N z : K} {x y : ResidueField O}
    (g : Tangent69 h O η) (pair : Pair74 h O η N x y) (mz : z ∈ intrinsic h)
    (red : Reduces O (N*z) x) : Reduces O (N*η*δ z) y := by
  obtain ⟨w,mw,r,s⟩ := pair
  have d := red.sub r
  rw [← mul_sub,sub_self] at d
  have t := Rate73.small g (sub_mem mz mw) d
  rw [map_sub,mul_sub] at t
  simpa only [sub_add_cancel,zero_add] using t.add s

variable {co : ConstantsIn O} {v t p c : ResidueField O}
theorem allJetsW2 (r : Remaining) (st : Reduces O (k h)⁻¹ 0)
    (g : Tangent69 h O (X h)⁻¹) {w : ResidueField O}
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v) {q e Q E : ResidueField O}
    (f : FaceW2 h O co v t p c q e)
    (dq : Pair74 h O (X h)⁻¹ 1 q Q) (de : Pair74 h O (X h)⁻¹ 1 e E) :
    let ρ := (X h)⁻¹
    Reduces O (read55 h r s73) (-2*v) ∧
    Reduces O (ρ*(read55 h r (kjet78 1))) 1 ∧
    Reduces O (ρ^2*(read55 h r (kjet78 2))) (1+p) ∧
    Reduces O (ρ^3*(read55 h r (kjet78 3))) (q+(1+p)*(1+2*p)) ∧
    Reduces O (ρ^4*(read55 h r (kjet78 4))) (Q+(3+4*p)*q+(1+3*p)*(q+(1+p)*(1+2*p))) ∧
    Reduces O (ρ*read55 h r (z77 1)) (-2*v*(c-2)) ∧
    Reduces O (ρ^2*read55 h r (z77 2)) (-2*v*(e+(c-2)*(c-2+p))) ∧
    Reduces O (ρ^3*read55 h r (z77 3)) (-2*v*(E+e*(c-2+p)+(c-2)*(e+q)+
      (c-2+2*p)*(e+(c-2)*(c-2+p)))) := by
  intro ρ
  have lo : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mx := lo (first_coords h).2.2.2
  have mw := lo (first_coords h).2.1
  have nx : X h ≠ 0 := fun hz => g.ne (by rw [hz,inv_zero])
  have unit : ρ*X h=1 := inv_mul_cancel₀ nx
  have hx : Reduces O (ρ*X h) 1 := by rw [unit];exact Reduces.one O
  have xx : Pair74 h O ρ ρ 1 p :=
    ⟨_,mx,hx,by rw [← pow_two]; exact f.curvature⟩
  have one : Pair74 h O ρ 1 1 0 := by
    simpa only [map_one] using (Pair74.cst (h:=h) (η:=ρ) co 1)
  have two : Pair74 h O ρ 1 2 0 := by
    simpa only [map_ofNat] using (Pair74.cst (h:=h) (η:=ρ) co 2)
  have cr : Pair74 h O ρ 1 (c-2) e := by
    simpa only [sub_eq_add_neg,neg_zero,add_zero] using f.dc.add (negPair74 two)
  have c1 : Pair74 h O ρ 1 (1+p) q := by simpa using one.add f.dp
  have c2 : Pair74 h O ρ 1 (1+2*p) (2*q) := by simpa using one.add (two.times f.dp)
  have c3 : Pair74 h O ρ 1 (q+(1+p)*(1+2*p)) (Q+(3+4*p)*q) := by
    convert dq.add (c1.times c2) using 1 <;> ring
  have kk := (intrinsic_jets h 0).1
  have kx : ρ*(k h)⁻¹*δ (k h) = 1 := by
    rw [mul_assoc,mul_comm (k h)⁻¹,← div_eq_mul_inv]
    exact unit
  have base : Pair74 h O ρ (k h)⁻¹ 1 1 :=
    ⟨k h,kk,by rw [inv_mul_cancel₀ (show k h ≠ 0 from inc_ne (curvature_nonzero h))];exact Reduces.one O,
      by rw [mul_comm (k h)⁻¹,kx];exact Reduces.one O⟩
  have k1 : Pair74 h O ρ (ρ*(k h)⁻¹) 1 (1+p) := by
    simpa only [mul_one,one_mul] using xx.mul base
  have k2 : Pair74 h O ρ (ρ^2*(k h)⁻¹) (1+p) (q+(1+p)*(1+2*p)) := by
    convert c1.times (xx.mul k1) using 1 <;> ring
  have k3 : Pair74 h O ρ (ρ^3*(k h)⁻¹) (q+(1+p)*(1+2*p)) (Q+(3+4*p)*q+(1+3*p)*(q+(1+p)*(1+2*p))) := by
    have k2' : Pair74 h O ρ (ρ^2*(k h)⁻¹) 1 (1+2*p) := by
      convert xx.mul k1 using 1 <;> ring
    convert c3.times (xx.mul k2') using 1 <;> ring
  have a1 : Reduces O (ρ*(k h)⁻¹*δ (k h)) 1 := by rw [kx];exact Reduces.one O
  have a2 := nextJetW2 g k1 (seeds δ (k h) (j h) 1).1 a1
  rw [mul_right_comm ρ (k h)⁻¹ ρ,← pow_two] at a2
  have a3 := nextJetW2 g k2 (seeds δ (k h) (j h) 2).1 a2
  rw [mul_right_comm (ρ^2) (k h)⁻¹ ρ,← pow_succ] at a3
  have a4 := nextJetW2 g k3 (seeds δ (k h) (j h) 3).1 a3
  rw [mul_right_comm (ρ^3) (k h)⁻¹ ρ,← pow_succ] at a4
  have du : Reduces O (ρ*δ (U h)) (v*(c-2)) := by
    have dy : Reduces O (2:K) 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
    rw [du68, mul_left_comm, mul_sub, mul_left_comm ρ (2:K),unit,mul_one]
    exact hu.mul (f.torsion.sub dy)
  obtain ⟨_,_,hs,_,w1,_,_⟩ := jets77 h co st g hw hu du
  rw [← mul_assoc] at w1
  have cp : Pair74 h O ρ 1 (c-2+p) (e+q) := cr.add f.dp
  have cj : Pair74 h O ρ 1 (e+(c-2)*(c-2+p)) (E+e*(c-2+p)+(c-2)*(e+q)) := by
    convert de.add (cr.times cp) using 1 <;> ring
  have w0 : Pair74 h O ρ 1 (-2*v) (-2*v*(c-2)) := by
    convert (negPair74 two).times f.dv using 1
    ring
  have p1 : Pair74 h O ρ ρ (-2*v*(c-2)) (-2*v*(e+(c-2)*(c-2+p))) := by
    convert cr.times (w0.times xx) using 1 <;> ring
  have p2 : Pair74 h O ρ (ρ^2) (-2*v*(e+(c-2)*(c-2+p))) (-2*v*(E+e*(c-2+p)+(c-2)*(e+q)+
      (c-2+2*p)*(e+(c-2)*(c-2+p)))) := by
    convert cj.times (w0.times (xx.mul xx)) using 1 <;> ring
  have m2 := intrinsic_stable h _ (intrinsic_stable h _ mw)
  have w2 := nextJetW2 g p1 m2 w1
  rw [← pow_two] at w2
  have w3 := nextJetW2 g p2 (intrinsic_stable h _ m2) w2
  rw [← pow_succ] at w3
  rw [(readS74 h r).1,← show δ (δ (W h)) = read55 h r (z77 1) from (scaled_rates68 h 2).symm,
    ← show δ (δ (δ (W h))) = read55 h r (z77 2) from (scaled_rates68 h 3).symm,
    ← show δ (δ (δ (δ (W h)))) = read55 h r (z77 3) from (scaled_rates68 h 4).symm]
  rw [mul_assoc] at a1 a2 a3 a4
  exact ⟨hs,a1,a2,a3,a4,w1,w2,w3⟩

end QSR.Integration.Ord.AxisField.Lower

