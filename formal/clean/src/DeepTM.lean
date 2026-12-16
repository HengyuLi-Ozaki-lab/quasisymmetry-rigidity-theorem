import AltBaseTM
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

theorem small_delta (co : ConstantsIn O) {x : K} {c : ℂ}
    (rd : Reduces O x (putConstant co c)) : Reduces O (x-turn c) 0 := by
  have r := rd.sub (co.specialize c)
  rw [sub_self] at r
  exact r

theorem Site.hom_t (s : Site h r O χ) (rows : FieldRows h r)
    (g : Motion p (eps h)) (pd : PosIW1i d) (ps : PosIW1i (2-d))
    {C : ResidueField O}
    (va : Reduces O ((rawT h 0-turn (beta m r χ:ℂ))/ρ) C) : C=0 := by
  letI : CharZero (ResidueField O) := s.co.characteristic
  have jv0 : CommonTL.Jet p (rawT h 0) (putConstant s.co (beta m r χ:ℂ)) C :=
    ⟨_,rfl,va⟩

  have jv1 := advance (x:=torque h) 0 jv0 (torsion_mem h) g
  rw [Nat.cast_zero,neg_zero,zero_mul,sub_zero] at jv1
  have jv2 := advance 1 jv1 (intrinsic_stable h _ (torsion_mem h)) g
  rw [Nat.cast_one,mul_zero] at jv2

  have jv3 := advance 2 jv2 (intrinsic_stable h _ (intrinsic_stable h _ (torsion_mem h))) g
  rw [Nat.cast_ofNat,mul_zero] at jv3
  have sub := motion_small g (s.gate rows)
  have h0 := ((((((((((((((((((((((p.const (r.K₀:ℂ)).neg).mul (sqjet (p.const (m.a:ℂ)))).mul (p.const χ)).sub (((((p.lit 2).mul (sqjet (p.const (m.a:ℂ)))).mul (p.const (m.b:ℂ))).mul (p.const χ)).mul (sqjet (p.const (m.lam:ℂ))))).add (((((p.lit 10).mul (sqjet (p.const (m.a:ℂ)))).mul (p.const χ)).mul (p.const (m.lam:ℂ))).mul (p.const ((r.p₂ 0):ℂ)))).sub ((((p.lit 47).mul (sqjet (p.const (m.a:ℂ)))).mul (p.const χ)).mul (p.const (m.lam:ℂ)))).add ((((p.lit 112).mul (sqjet (p.const (m.a:ℂ)))).mul (p.const χ)).mul jv0)).sub ((((p.lit 12).mul (sqjet (p.const (m.a:ℂ)))).mul (p.const χ)).mul jv1)).sub ((((p.lit 4).mul (sqjet (p.const (m.a:ℂ)))).mul (p.const χ)).mul jv2)).sub (((p.lit 408).mul (sqjet (p.const (m.a:ℂ)))).mul (p.const (m.lam:ℂ)))).add (((p.lit 784).mul (sqjet (p.const (m.a:ℂ)))).mul jv0)).add (((p.lit 368).mul (sqjet (p.const (m.a:ℂ)))).mul jv1)).sub (((p.lit 240).mul (sqjet (p.const (m.a:ℂ)))).mul jv2)).add (((p.lit 32).mul (sqjet (p.const (m.a:ℂ)))).mul jv3)).sub ((((((p.lit 4).mul (p.const (m.a:ℂ))).mul (p.const (m.b:ℂ))).mul (p.const χ)).mul (p.const (m.lam:ℂ))).mul (p.const ((r.p₂ 2):ℂ)))).add ((((p.lit 8).mul (p.const (m.a:ℂ))).mul (p.const χ)).mul (p.const ((r.f₃ 2):ℂ)))).sub ((((p.lit 32).mul (p.const (m.a:ℂ))).mul (p.const χ)).mul (p.const ((r.m₂ 2):ℂ)))).sub (((((p.lit 12).mul (p.const (m.a:ℂ))).mul (p.const χ)).mul (p.const ((r.p₂ 0):ℂ))).mul (p.const ((r.p₂ 2):ℂ)))).sub ((((p.lit 28).mul (p.const (m.a:ℂ))).mul (p.const χ)).mul (p.const ((r.p₂ 2):ℂ)))).sub (((p.lit 160).mul (p.const (m.a:ℂ))).mul (p.const ((r.p₂ 2):ℂ)))).add ((((p.lit 8).mul (p.const (m.b:ℂ))).mul (p.const χ)).mul (sqjet (p.const ((r.p₂ 2):ℂ)))))
  have res := h0.zero_rate (by
    unfold valGate at sub
    simpa only [Nat.cast_ofNat] using sub)
  obtain ⟨_,n5,_,pr,_⟩ := small_shift pd ps
  apply bottom_t s pr n5
  unfold stepH
  simp only [Nat.cast_ofNat,zero_mul,mul_zero,add_zero,zero_add,zero_sub,sub_zero] at res
  linear_combination res

theorem Site.tight_t (s : Site h r O χ) (rows : FieldRows h r) :
    (rawT h 0-turn (beta m r χ:ℂ))/eps h^2∈O := by
  have t : rawT h 0-turn (beta m r χ:ℂ)∈intrinsic h :=
    sub_mem (s.t_mem 0).1 ((intrinsic h).algebraMap_mem _)
  have w := small_delta s.co (s.base rows).1
  exact (twoWay s.clock t t w w s.rem (fun g pd ps _ _ va vb =>
    ⟨s.hom_t rows g pd ps va,s.hom_t rows g pd ps vb⟩)).1

theorem Site.fixed (s : Site h r O χ) (g : Motion p (eps h)) :
    CommonTL.Jet p (drift h)
      (putConstant s.co (m.a:ℂ)*putConstant s.co (m.b:ℂ)) 0 := by
  refine ⟨(m.a:ℂ)*(m.b:ℂ),(map_mul _ _ _).symm,?_⟩
  rw [turn,map_mul]
  exact motion_small g s.driftbound

theorem Site.runX (s : Site h r O χ) (g : Motion p (eps h))
    {i : ℕ} (q : CommonTL.Jet p (corrX h i) v y) :
    CommonTL.Jet p (corrX h (i+1))
      ((2-(↑(i+1):ResidueField O))*v-(↑(i+1):ResidueField O)*seed (ResidueField O) i*
        (putConstant s.co (m.a:ℂ)*putConstant s.co (m.b:ℂ)))
      ((d+2-(↑(i+1):ResidueField O))*y) := by
  have j : CommonTL.Jet p (seed K i) (seed (ResidueField O) i) 0 := by
    clear q
    induction i with
    | zero => simpa only [Nat.cast_one,neg_zero] using (p.lit 1).neg
    | succ i ih => exact (show CommonTL.Jet p (seed K (i+1))
        (seed (ResidueField O) (i+1)) 0 by
        have z := (p.lit (i+1)).neg.mul ih
        rw [neg_zero,zero_mul,mul_zero,add_zero] at z
        exact z)
  have w := ((derive q (s.cx_mem i) g).add
    ((((p.lit 2).sub (p.lit (i+1))).mul g.de).mul q)).sub
      (((p.lit (i+1)).mul j).mul (s.fixed g))
  rw [s.ladder]
  simp only [Nat.cast_ofNat,zero_mul,mul_zero,add_zero,zero_add,sub_zero,mul_one] at w
  convert w using 1 <;> ring

theorem Site.runU (s : Site h r O χ) (rows : FieldRows h r) (g : Motion p (eps h))
    {A B₀ : ResidueField O}
    (j : CommonTL.Jet p (corrX h 0) v A)
    (n : CommonTL.Jet p (corrU h χ) y B₀) :
    (d+2)*B₀=2*putConstant s.co χ*A := by
  have raw : CommonTL.Jet p (rawU h) (putConstant s.co χ) 0 :=
    ⟨χ,rfl,motion_small g (s.low rows).2⟩
  have q := ((derive n s.cu_mem g).add (((p.lit 2).mul g.de).mul n)).sub
    (((p.lit 2).mul ((s.fixed g).add j)).mul raw)
  have r := q.zero_rate (by
    rw [Nat.cast_ofNat,s.lift,sub_self,zero_div]
    exact Reduces.zero O)
  rw [Nat.cast_ofNat] at r
  linear_combination r

end CommonTM
end QSR.Integration.Ord.AxisField.Lower
