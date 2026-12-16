import Data110
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16600000
set_option maxRecDepth 16000

variable {O : ValuationSubring K} {ρ E T V U F L G N σ : K} {e t g : ResidueField O}
variable {C : K}

/-- Twice the growth rate of T differs from that of G by exactly
G+2T, after the M/E contribution is included in the coefficient x.
This avoids dividing by any of the three factors of the cubic. -/
private theorem cubic_rate111 {x y : K} (ne : E ≠ 0)
    (rate : ρ*δ E=(1-(V-1))*E)
    (dt : 2*ρ*δ T=(-2*(V-1+T)+(G+2*T))*T+E*x)
    (dg : 2*ρ*δ G=(-2*(V-1+T))*G+E*y) :
    let Q := G+2*T
    2*(ρ*δ (G*T*Q/E)) =
      (2-4*V-2*T+G)*(G*T*Q/E) + y*T*Q + x*G*Q + (y+2*x)*G*T := by
  intro Q
  have d2 : δ (2:K) = 0 := derivative_numeral δ 2
  have dq : 2*ρ*δ Q = (-2*(V-1+T)+2*T)*Q+E*(y+2*x) := by
    unfold Q
    rw [map_add,Derivation.leibniz,d2,smul_zero,add_zero,smul_eq_mul]
    linear_combination dg + 2*dt
  have prod : 2*ρ*δ (G*T*Q) =
      (6-6*V-2*T+G)*(G*T*Q)+E*(y*T*Q+x*G*Q+(y+2*x)*G*T) := by
    rw [Derivation.leibniz,Derivation.leibniz]
    simp only [smul_eq_mul]
    linear_combination T*Q*dg + G*Q*dt + G*T*dq
  rw [deriv_div δ _ _ ne,← mul_div_assoc,← mul_div_assoc,
    show 2*(ρ*(δ (G*T*Q)*E-G*T*Q*δ E)) =
      (2*ρ*δ (G*T*Q))*E-2*(G*T*Q)*(ρ*δ E) by ring,prod,rate]
  field_simp [ne]
  ring

theorem rateCubic111 (co : ConstantsIn O) (s : Seed110 O ρ E T V U F L G σ e t g)
    (j : Jets110 O ρ E T V U F L G σ e t g) {k : ResidueField O}
    (q : Reduces O ((G*T*(G+2*T)/E)/σ) k) :
    Reduces O (ρ*δ (G*T*(G+2*T)/E)/σ) k := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  letI : CharZero (ResidueField O) := co.characteristic
  let M := 2*(V+T+G)+G*T+2*T*(T+1)
  let x₀ := (ρ*δ T-(-(1+T)*(V+T+G)+T*G))/E
  let y₀ := (ρ*δ G-(-(V-1+T)*G))/E
  let x := 2*x₀-M/E
  let y := 2*y₀
  obtain ⟨rx₀,_,ry₀,_⟩ := s.sol
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have four : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  have rx : Reduces O x 1 := by
    convert (two.mul rx₀).sub j.m using 1
    ring
  have ry : Reduces O y 0 := by
    convert two.mul ry₀ using 1
    ring
  have dt : 2*ρ*δ T=(-2*(V-1+T)+(G+2*T))*T+E*x := by
    unfold x x₀ M
    rw [mul_sub E,mul_left_comm E (2:K),mul_div_cancel₀ _ s.ne,mul_div_cancel₀ _ s.ne]
    ring
  have dg : 2*ρ*δ G=(-2*(V-1+T))*G+E*y := by
    unfold y y₀
    rw [mul_left_comm E (2:K),mul_div_cancel₀ _ s.ne]
    ring
  have rc := ((two.sub (four.mul s.rv)).sub (two.mul s.rt)).add s.rg
  have rq := s.rg.add (two.mul s.rt)
  have tail₁ := (ry.mul s.st).mul rq
  have tail₂ := (rx.mul s.sg).mul rq
  have tail₃ := ((ry.add (two.mul rx)).mul s.sg).mul s.rt
  have twice : Reduces O (2*(ρ*δ (G*T*(G+2*T)/E)/σ)) (2*k) := by
    rw [← mul_div_assoc,cubic_rate111 s.ne s.rate dt dg]
    convert (((rc.mul q).add tail₁).add tail₂).add tail₃ using 1 <;> ring
  have out := twice.div two two_ne_zero
  rwa [mul_div_cancel_left₀ _ two_ne_zero,mul_div_cancel_left₀ _ two_ne_zero] at out

end QSR.Integration.Ord.AxisField.Lower

