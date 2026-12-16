import Final2q
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 190000
attribute [local instance] czW1f

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

noncomputable def Integral2q (h : Ready u m) (O : ValuationSubring K) (s : ℂ) : Prop :=
  let η := (X h)⁻¹
  let P := η^2*δ (X h)
  let T := η*k h^2
  let x := η*δ P-v2k P
  let y := P+(z2g h s)⁻¹*η*δ (z2g h s)-(P+2)
  let β := algebraMap ℂ K s*T*(z2g h s)⁻¹-4*(P+2)
  let θ := 4*(P+2)+η*(η⁻¹*β)
  η⁻¹*x∈O ∧ η⁻¹*y∈O ∧ η⁻¹*β∈O ∧ δ x∈O ∧ δ y∈O ∧ δ (η*δ y)∈O ∧
  θ∈O ∧ θ⁻¹∈O ∧ θ≠0 ∧ T⁻¹∈O ∧ T≠0 ∧
  z2g h s≠0 ∧ z2g h s = algebraMap ℂ K s*T/θ

theorem integral2q (r : Remaining)
    (st : Reduces O (k h)⁻¹ 0) (g : Tangent69 h O (X h)⁻¹)
    (hw : Reduces O (W h) w) (hu : Reduces O (U h) v)
    (face : FaceW2 h O co v t p c q e) (dq : Pair74 h O (X h)⁻¹ 1 q Q)
    (data : Null2g h O co s v t p q Q n b M)
    (np : p≠ -2) (sharp : Sharp2k h r O co s p t w) : Integral2q h O s := by
  letI : CharZero (ResidueField O) := co.characteristic
  let η := (X h)⁻¹
  let P := η^2*δ (X h)
  let T := η*k h^2
  let x := η*δ P-v2k P
  let y := P+(z2g h s)⁻¹*η*δ (z2g h s)-(P+2)
  let β := algebraMap ℂ K s*T*(z2g h s)⁻¹-4*(P+2)
  let θ := 4*(P+2)+η*(η⁻¹*β)
  have lo : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mp : P∈intrinsic h := mul_mem (pow_mem g.inside 2) (intrinsic_stable h _ (lo (first_coords h).2.2.2))
  have ms := (jet2g g st hw hu face dq s data.sign).zmem
  have mx : x∈intrinsic h := sub_mem (mul_mem g.inside (intrinsic_stable h _ mp))
    (mul_mem (neg_mem mp) (add_mem mp (natCast_mem _ 2)))
  have my : y∈intrinsic h := sub_mem (add_mem mp (mul_mem (mul_mem (inv_mem ms) g.inside) (intrinsic_stable h _ ms)))
    (add_mem mp (natCast_mem _ 2))
  obtain ⟨X₀,Y₀,B₀,rx,ry,rb,_⟩ := sharp
  obtain ⟨_,dx,_⟩ := scaledPair2j g mx rx
  obtain ⟨_,dy,_⟩ := scaledPair2j g my ry
  obtain ⟨_,ddy,_⟩ := scaledPair2j g (mul_mem g.inside (intrinsic_stable h _ my)) dy
  rw [inv_mul_cancel_left₀ g.ne] at dx dy ddy
  have four : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have nt : 4*(p+2)≠0 := mul_ne_zero (by norm_num) (fun q => np (eq_neg_of_add_eq_zero_left q))
  have rt : Reduces O θ (4*(p+2)) := by
    have e := (four.mul (face.curvature.add two)).add (smulW1f g.tiny (as_member rb))
    rwa [add_zero] at e
  refine ⟨as_member rx,as_member ry,as_member rb,as_member dx,as_member dy,as_member ddy,
    as_member rt,as_member (rt.inv nt),rt.nonzero nt,as_member (face.speed.inv face.nt),
    face.speed.nonzero face.nt,data.nonzero,?_⟩
  change z2g h s=algebraMap ℂ K s*T/θ
  rw [eq_div_iff (rt.nonzero nt)]
  unfold θ β
  rw [mul_inv_cancel_left₀ g.ne,add_sub_cancel,mul_comm, mul_assoc, inv_mul_cancel₀ data.nonzero,mul_one]

end QSR.Integration.Ord.AxisField.Lower
