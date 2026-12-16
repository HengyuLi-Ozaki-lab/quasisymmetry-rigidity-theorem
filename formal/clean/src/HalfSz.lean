import TransportSz

noncomputable section
namespace QSR.Integration.LiveSx.EndRead
open QSR.Target QSR.LocalJet Ord Ord.AxisField Ord.AxisField.Lower Third IsLocalRing Time0s Time0t EndW0r FaceZ
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 8000000
set_option maxRecDepth 80000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {r : Remaining} {O : ValuationSubring K}
variable {f g : m.interval → ℝ} {z t : K}
variable {C : ℝ}

theorem form (pc : Spectrum0x.P h = realInclusion C)
    (ht : torque h=realInclusion m.lam/2-realInclusion C/(4*realInclusion m.a)-
      realInclusion m.a/(2*(k h)^2)) :
    W h^2= -(realInclusion m.a*realInclusion m.b)+realInclusion C*(k h)⁻¹^2-
      realInclusion m.a^2*(k h)⁻¹^4 ∧
    δ (W h)=realInclusion m.a^2*(k h)⁻¹^4-(realInclusion C/2)*(k h)⁻¹^2 := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have na : realInclusion m.a ≠ 0 := (map_ne_zero realInclusion).mpr m.a_ne
  have eq : W h^2= -(realInclusion m.a*realInclusion m.b)+realInclusion C*(k h)⁻¹^2-
      realInclusion m.a^2*(k h)⁻¹^4 := by
    rw [← pc,Spectrum0x.P_expand,U₀]
    change W h^2 = -(q68 h)+_ -_
    field_simp
    ring
  refine ⟨eq,?_⟩
  have law : δ (W h)+realInclusion m.a*realInclusion m.b+W h^2=
        realInclusion m.a*realInclusion m.lam/k h^2-(realInclusion m.a)^2/k h^4-
        2*(realInclusion m.a*torque h/k h^2) := shear_law h
  rw [ht,eq] at law
  rw [eq_sub_of_add_eq (eq_sub_of_add_eq law)]
  have pr : realInclusion m.a*(realInclusion m.lam/2-realInclusion C/(4*realInclusion m.a)-
      realInclusion m.a/(2*(k h)^2)) =
      realInclusion m.a*realInclusion m.lam/2-realInclusion C/4-realInclusion m.a^2/(2*k h^2) := by
    rw [mul_sub,mul_sub,show realInclusion m.a*(realInclusion C/(4*realInclusion m.a)) =
      realInclusion C/4 by field_simp; ring]
    ring
  rw [pr]
  simp only [div_eq_mul_inv,mul_inv,inv_pow]
  ring

theorem rings {w : ResidueField O} {co : ConstantsIn O} (r : Remaining)
    (base : Time0u.Base h O co w) (pc : Spectrum0x.P h = realInclusion C)
    (hx : X h=W h/2)
    (ht : torque h=realInclusion m.lam/2-realInclusion C/(4*realInclusion m.a)-
      realInclusion m.a/(2*(k h)^2)) :
    Nonempty (Rings m r C) := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have mk : k h∈intrinsic h := (intrinsic_jets h 0).1
  have ik : (k h)⁻¹∈O := (O.mem_or_inv_mem (k h)).resolve_left base.out
  obtain ⟨eq,ew⟩ := form pc ht
  let J := realBridge h
  have cj (c : ℝ) : realRel h (fun _ => c) (realInclusion c) := J.base c
  have p2 := power (invK h r) 2
  have p4 := power (invK h r) 4
  refine ⟨big h,small h O,?_,fun c => ⟨_,cj c,(intrinsic h).algebraMap_mem (c:ℂ),co _⟩,
    ⟨_,curv h r⟩,⟨_,invK h r,inv_mem mk,ik⟩,
    ⟨_,massW h r,Bound0y.w_mem h,(by obtain ⟨a,eq,_⟩ := base.shear;rw [←eq];exact a.property)⟩,?_,?_,?_,dc h r,
    fun f g => dadd r f g,fun f g => dmul r f g,?_,?_,?_,?_⟩
  · rintro _ ⟨z,mz,_⟩
    exact ⟨z,mz⟩
  · rintro n ⟨z,mz,_,oz⟩
    have e := unique mz (power (curv h r) (n+1))
    rw [e] at oz
    have v := O.toSubring.mul_mem oz (O.pow_mem ik n)
    rw [pow_succ',mul_assoc,←mul_pow,mul_inv_cancel₀ nk,one_pow,mul_one] at v
    exact base.out v
  · rintro _ ⟨z,mz⟩
    exact ⟨δ z,real_rate h mz⟩
  · rintro _ ⟨z,mz,iz,oz⟩
    exact ⟨δ z,real_rate h mz,intrinsic_stable h _ iz,(base.tng.2.2.2 z iz 1).1 oz⟩
  · apply reflect (real_rate h (curv h r))
      (J.div (J.mul (curv h r) (massW h r)) J.two (fun _ => two_ne_zero))
    have hk := (div_eq_iff nk).mp hx
    rw [hk]
    ring
  · apply reflect (real_rate h (massW h r)) (J.sub (J.mul (cj (m.a^2)) p4) (J.mul (cj (C/2)) p2))
    rw [map_pow,map_div₀,map_ofNat,ew]
  · apply reflect (realTau h r) (J.sub (cj (m.lam/2-C/(4*m.a))) (J.mul (cj (m.a/2)) p2))
    rw [ht,map_sub,map_div₀,map_div₀,map_div₀,map_mul,map_ofNat,map_ofNat]
    simp only [div_eq_mul_inv,mul_inv,inv_pow]
    ring
  · apply reflect (power (massW h r) 2)
      (J.sub (J.add (J.neg (cj (m.a*m.b))) (J.mul (cj C) p2)) (J.mul (cj (m.a^2)) p4))
    rw [map_mul,map_pow,eq]

end QSR.Integration.LiveSx.EndRead
