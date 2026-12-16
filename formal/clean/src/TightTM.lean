import DeepTM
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

theorem Site.hom_x (s : Site h r O χ) (rows : FieldRows h r)
    (g : Motion p (eps h)) (pd : PosIW1i d) (ps : PosIW1i (2-d))
    {A B₀ : ResidueField O}
    (va : Reduces O ((corrX h 0-turn (gamma m r χ:ℂ))/ρ) A)
    (vb : Reduces O ((corrU h χ-turn (pairU m r χ))/ρ) B₀) : A=0 ∧ B₀=0 := by
  letI : CharZero (ResidueField O) := s.co.characteristic
  have jv0 : CommonTL.Jet p (rawT h 0) (putConstant s.co (beta m r χ:ℂ)) 0 :=
    ⟨_,rfl,motion_small g (s.tight_t rows)⟩

  have jv1 := advance (x:=torque h) 0 jv0 (torsion_mem h) g
  rw [Nat.cast_zero,neg_zero,zero_mul,sub_zero] at jv1
  have jv2 := advance 1 jv1 (intrinsic_stable h _ (torsion_mem h)) g
  rw [Nat.cast_one,mul_zero] at jv2

  have jD0 : CommonTL.Jet p (corrX h 0) (putConstant s.co (gamma m r χ:ℂ)) A :=
    ⟨_,rfl,va⟩
  have jUv : CommonTL.Jet p (corrU h χ) (putConstant s.co (pairU m r χ)) B₀ :=
    ⟨_,rfl,vb⟩
  have jD1 := s.runX g jD0
  have jD2 := s.runX g jD1
  have sub := motion_small g (s.band rows)
  have h0 := ((((((((((((((((((((((((p.lit 12).mul jD0).mul (p.const (m.a:ℂ))).mul (sqjet (p.const χ))).add ((((p.lit 304).mul jD0).mul (p.const (m.a:ℂ))).mul (p.const χ))).add ((((p.lit 4).mul jD1).mul (p.const (m.a:ℂ))).mul (sqjet (p.const χ)))).sub ((((p.lit 80).mul jD1).mul (p.const (m.a:ℂ))).mul (p.const χ))).sub ((((p.lit 32).mul jD2).mul (p.const (m.a:ℂ))).mul (p.const χ))).add ((((((p.lit 2).mul jUv).mul (p.const (m.a:ℂ))).mul (p.const (m.b:ℂ))).mul (p.const χ)).mul (p.const (m.lam:ℂ)))).sub (((((p.lit 8).mul jUv).mul (p.const (m.a:ℂ))).mul (p.const χ)).mul (p.const ((r.p₂ 0):ℂ)))).sub ((((p.lit 24).mul jUv).mul (p.const (m.a:ℂ))).mul (p.const χ))).sub (((p.lit 160).mul jUv).mul (p.const (m.a:ℂ)))).add (((((p.lit 4).mul jUv).mul (p.const (m.b:ℂ))).mul (p.const χ)).mul (p.const ((r.p₂ 2):ℂ)))).add ((((sqjet (p.const (m.a:ℂ))).mul (sqjet (p.const (m.b:ℂ)))).mul (sqjet (p.const χ))).mul (p.const (m.lam:ℂ)))).add (((((p.lit 2).mul (sqjet (p.const (m.a:ℂ)))).mul (p.const (m.b:ℂ))).mul (sqjet (p.const χ))).mul (p.const ((r.p₂ 0):ℂ)))).sub ((((p.lit 4).mul (sqjet (p.const (m.a:ℂ)))).mul (p.const (m.b:ℂ))).mul (sqjet (p.const χ)))).sub (((((p.lit 4).mul (p.const (m.a:ℂ))).mul (sqjet (p.const (m.b:ℂ)))).mul (sqjet (p.const χ))).mul (p.const ((r.p₂ 2):ℂ)))).add (((((p.lit 16).mul (p.const (m.a:ℂ))).mul (p.const χ)).mul (p.const (m.lam:ℂ))).mul jv0)).sub (((((p.lit 36).mul (p.const (m.a:ℂ))).mul (p.const χ)).mul (p.const (m.lam:ℂ))).mul jv1)).sub (((((p.lit 8).mul (p.const (m.a:ℂ))).mul (p.const χ)).mul (p.const (m.lam:ℂ))).mul jv2)).sub ((((p.lit 16).mul (p.const (m.a:ℂ))).mul (p.const χ)).mul (sqjet jv0))).add (((((p.lit 72).mul (p.const (m.a:ℂ))).mul (p.const χ)).mul jv0).mul jv1)).add (((((p.lit 16).mul (p.const (m.a:ℂ))).mul (p.const χ)).mul jv0).mul jv2)).add ((((p.lit 16).mul (p.const (m.a:ℂ))).mul (p.const χ)).mul (sqjet jv1)))
  have res := h0.zero_rate (by
    unfold valBand at sub
    simpa only [Nat.cast_ofNat] using sub)
  obtain ⟨_,_,n5,_,pr⟩ := small_shift pd ps
  apply bottom_x s pr n5 (s.runU rows g jD0 jUv)
  unfold stepR
  simp only [Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,Nat.cast_add,
    zero_mul,mul_zero,add_zero,zero_add,zero_sub,sub_zero] at res
  linear_combination res

theorem Site.tight_x (s : Site h r O χ) (rows : FieldRows h r) :
    (corrX h 0-turn (gamma m r χ:ℂ))/eps h^2∈O ∧
    (corrU h χ-turn (pairU m r χ))/eps h^2∈O := by
  have w := s.base rows
  apply twoWay s.clock (sub_mem (s.cx_mem 0) ((intrinsic h).algebraMap_mem _))
    (sub_mem s.cu_mem ((intrinsic h).algebraMap_mem _))
    (small_delta s.co w.2.1) (small_delta s.co w.2.2) s.rem
  intro ρ d p g pd ps A B₀ va vb
  exact s.hom_x rows g pd ps va vb

theorem Site.tight (s : Site h r O χ) (rows : FieldRows h r) :
    (torque h-realInclusion (beta m r χ))/eps h^2∈O ∧
    (eps h*X h+1-eps h^2*realInclusion (gamma m r χ))/eps h^4∈O ∧
    (eps h^2*k h^2-turn χ-eps h^2*turn (pairU m r χ))/eps h^4∈O := by
  have ne := s.clock.ne
  have w := s.tight_t rows
  rw [rawT,pow_zero,one_mul,Function.iterate_zero_apply] at w
  have q := s.tight_x rows
  refine ⟨w,?_,?_⟩
  · convert q.1 using 1
    rw [corrX,rawX,show seed K 0= -1 by rfl,pow_one,Function.iterate_zero_apply]
    unfold realInclusion turn
    field_simp
    ring_nf <;> simp
  convert q.2 using 1
  rw [corrU,rawU]
  field_simp
  ring_nf <;> simp

end CommonTM
end QSR.Integration.Ord.AxisField.Lower
