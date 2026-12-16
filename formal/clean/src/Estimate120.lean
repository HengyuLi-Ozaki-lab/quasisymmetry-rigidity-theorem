import Assembly118
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16600000
set_option maxRecDepth 16000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {η : K}

private theorem prod120 {X Y G E : K} {x y μ : ResidueField O} (ng : G ≠ 0)
    (tiny : Reduces O (G^2/E) μ) (rx : Reduces O (X/G) x) (ry : Reduces O (Y/G) y) :
    Reduces O (X*Y/E) (x*y*μ) := by
  have a := (rx.mul ry).mul tiny
  rw [div_mul_div_comm,← pow_two,div_mul_div_cancel₀ (pow_ne_zero 2 ng)] at a
  exact a

theorem estimate120 (co : ConstantsIn O) {μ : ResidueField O} {ρ E T V U F L G c n Y w h₂ h₅ g₃ g₅ g₉ I a Z : K}
    {t : ResidueField O} (s : Seed110 O ρ E T V U F L G G 0 t 1)
    (ng : G ≠ 0) (tiny : Reduces O (G^2/E) μ) (mt : T ∈ intrinsic h) (mg : G ∈ intrinsic h)
    (ry : Reduces O Y 0) (sy : Reduces O (Y*G/E) 0)
    (rc : Mode114 h O ρ E G 1 c) (rn : Mode114 h O ρ E G 2 n)
    (rw0 : Mode114 h O ρ E G 1 w)
    (h2 : Mode114 h O ρ E G 1 (I*a/Z*h₂)) (h5 : Mode114 h O ρ E G 1 (a/Z*h₅))
    (g3 : Reduces O (a/Z*g₃) 0) (g5 : Reduces O (a/Z*g₅) 0)
    (g9 : Reduces O (a/Z*(I*g₉)) 0)
    {p₀ p₁ h₀ : K} (sp : Shift114 h O ρ E G 0 p₀)
    (sq : Shift114 h O ρ E G 1 p₁) (sh : Shift114 h O ρ E G 0 h₀)
    (p : Reduces O (((V+2*T+U+G)/E+n*T-(1+Y-w)*(1+T)-c*(1-T)-(p₀+p₁))/E) 0)
    (hh : Reduces O (((F-L+V*T-U+G*V)/E-n*U+(4*V+5*T+2*U+1)-Y*(4*U+5*T+2*V+T^2)-
      I*a/Z*(h₂*(V+U+2*T))-4*c*T-a/Z*(h₅*(V-U))-h₀)/E) 3)
    (q : Reduces O (((T*F+2*V*U+L)/E-(4+3*T)*V-Y*((4*T+3)*U)+
      a/Z*(g₃*(F+L)+g₅*(U+V*T)-I*g₉*(F-L+V*T-U))+c*(F-L))/E) 1) :
    Reduces O ((V+2*T+G)/E) ((1-μ*t*(1+2*t))/2) ∧
    ∃ p₀ p₁ h₀, Shift114 h O ρ E G 0 p₀ ∧ Shift114 h O ρ E G 1 p₁ ∧
      Shift114 h O ρ E G 0 h₀ ∧
      Reduces O (((V+2*T+U+G)/E-((1+Y-w+c)+T+p₀+p₁))/E) 0 ∧
      Reduces O (((F-L+V*T-U+G*V)/E-(-1+3*T+4*G+h₀))/E) (μ*t*(1+2*t)) ∧
      Reduces O (((T*F+2*V*U+L)/E-(-8*T-4*G+3*E))/E) (-5*μ*t*(1+2*t)) := by
  letI : CharZero (ResidueField O) := co.characteristic
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have three : Reduces O 3 3 := by simpa only [map_ofNat] using co.specialize (3:ℂ)
  have four : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  have five : Reduces O 5 5 := by simpa only [map_ofNat] using co.specialize (5:ℂ)
  have j := jets110 co s
  have gt := prod120 ng tiny s.sg s.st
  have tt := prod120 ng tiny s.st s.st
  have b : Reduces O ((V+2*T+G)/E) ((1-μ*t*(1+2*t))/2) := by
    convert ((j.m.sub gt).sub (two.mul tt)).div two two_ne_zero using 1 <;> ring
  have u : Reduces O (U/E) ((1+μ*t*(1+2*t))/2) := by
    convert s.p.sub b using 1 <;> ring
  have vt := prod120 ng tiny j.sv s.st
  have gv := prod120 ng tiny s.sg j.sv
  have tf := prod120 ng tiny s.st j.sf
  have vu := prod120 ng tiny j.sv j.su
  have l : Reduces O (L/E) 0 := by
    convert (s.f.sub tf).sub (two.mul vu) using 1 <;> ring
  have f := (((s.h.add l).sub vt).add u).sub gv
  rw [show (F-L+V*T-U+G*V)/E+L/E-V*T/E+U/E-G*V/E = F/E by ring] at f
  obtain ⟨dt,_,dg0,_⟩ := s.sol
  have rt := ((dt.sub b).sub vt).sub tt
  rw [show (ρ*δ T-(-(1+T)*(V+T+G)+T*G))/E-(V+2*T+G)/E-V*T/E-T*T/E =
    (ρ*δ T-T)/E by ring] at rt
  have dg := (dg0.sub gv).sub gt
  rw [show (ρ*δ G-(-(V-1+T)*G))/E-G*V/E-G*T/E = (ρ*δ G-G)/E by ring] at dg
  have wt := rw0.mul ng mt s.st rt (show (1:K)=0+1 by ring)
  have ct := rc.mul ng mt s.st rt (show (1:K)=0+1 by ring)
  have nt := rn.mul ng mt s.st rt (show (2:K)=1+1 by ring)
  have ag := h2.mul ng mg s.sg dg (show (1:K)=0+1 by ring)
  have bt := h5.mul ng mt s.st rt (show (1:K)=0+1 by ring)
  have bg := h5.mul ng mg s.sg dg (show (1:K)=0+1 by ring)
  have ct2 := ct.add ct
  have ph := (((sh.sub ag).add (ct2.add ct2)).sub (bt.add bt)).sub bg
  refine ⟨b,_,_,_,(sp.sub wt).sub ct,sq.sub nt,ph,?_,?_,?_⟩
  · have yt : Reduces O (Y*T/E) 0 := by
      have v := sy.mul s.st
      rw [div_mul_div_comm,mul_assoc Y G T,mul_comm G T,← mul_assoc,
        mul_div_mul_right _ _ ng,zero_mul] at v
      exact v
    convert p.add yt using 1 <;> ring
  · have y := sy.mul ((((four.mul j.su).add (five.mul s.st)).add (two.mul j.sv)).add
      (s.rt.mul s.st))
    have y0 : Reduces O (Y*(4*U+5*T+2*V+T^2)/E) 0 := by
      rw [zero_mul] at y
      convert y using 1
      rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc,
        ← add_div, ← add_div, ← add_div, div_mul_div_comm, mul_assoc Y G,
        mul_comm G, ← mul_assoc, mul_div_mul_right _ _ ng, pow_two]
    have z := ((hh.add (rn.red.mul u)).sub (four.mul b)).sub (two.mul u)
    convert ((z.add y0).add (h2.red.mul s.p)).add (h5.red.mul (b.sub u)) using 1 <;> ring
  · have y := ry.mul (((four.mul s.rt).add three).mul u)
    have s3 := g3.mul (f.add l)
    have s5 := g5.mul (u.add vt)
    have s9 := g9.mul (((f.sub l).add vt).sub u)
    have r := rc.red.mul (f.sub l)
    have e : Reduces O (E/E) 1 := by rw [div_self s.ne]; exact Reduces.one _
    have d := ((q.add (four.mul b)).add (three.mul vt)).sub (three.mul e)
    convert ((((d.add y).sub s3).sub s5).add s9).sub r using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower
