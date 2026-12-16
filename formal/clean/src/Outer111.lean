import Data110
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 34000000
set_option maxRecDepth 16000

variable {O : ValuationSubring K} {ρ E T V U F L G N σ : K} {e t g : ResidueField O}
variable {C : K}

private theorem cubicFormula111 {B : K} (hb : B=V+T+G) (ne : E ≠ 0)
    (de : ρ*δ E=(1-(V-1))*E) (dt : ρ*δ T=U-T^2-(V-1)*T)
    (dg : ρ*δ G=(-(V-1+T)+E*C)*G) :
    let m := (2*B+G*T+2*T*(T+1))/E
    let p := (V+2*T+U+G)/E
    let y := (ρ*δ B+(1+T+2*(V-1))*B)/E
    G*T*(G+2*T)/E =
      G*m-2*(2*y+C*G*T+(G+4*T+2)*p-ρ*δ m-(2-V+2*B-2*G)*m) := by
  intro m p y
  have d2 : δ 2 = 0 := derivative_numeral δ 2
  have d1 : δ 1 = 0 := by simpa only [Nat.cast_one] using δ.map_natCast 1
  have h : ρ*δ m = (2*(ρ*δ B)+ρ*δ G*T+(G+4*T+2)*(ρ*δ T))/E-(2-V)*m := by
    unfold m
    rw [deriv_div δ _ _ ne]
    simp only [map_add,Derivation.leibniz,smul_eq_mul,d1,d2]
    field_simp [ne]
    linear_combination -(2*B+G*T+2*T*(T+1))*E*de
  rw [h,dt,dg]
  unfold m p y
  rw [hb]
  field_simp [ne]
  ring

theorem outer111 (co : ConstantsIn O) (s : Seed110 O ρ E T V U F L G σ e t g)
    (j : Jets110 O ρ E T V U F L G σ e t g) (c : Center110 O ρ E T V U F L G N σ e t g) (nc : Reduces O C 1)
    (dt : ρ*δ T=U-T^2-(V-1)*T) (dg : ρ*δ G=(-(V-1+T)+E*C)*G) :
    let B := V+T+G
    let m := (2*B+G*T+2*T*(T+1))/E
    let p := (V+2*T+U+G)/E
    let y := (ρ*δ B+(1+T+2*(V-1))*B)/E
    Reduces O (y/σ) (2*t+e+2*g) →
    Reduces O ((m-2*N+1)/σ) (-2*t+4*e) →
    Reduces O ((ρ*δ m+2*(N-1))/σ) (-2*t+6*e) →
    Reduces O ((G*T*(G+2*T)/E)/σ) (-11*g-32*t+26*e) := by
  intro B m p y sy sm dm
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have four : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  have sb : Reduces O (B/σ) (e-t) := by
    unfold B
    convert (j.sv.add s.st).add s.sg using 1 <;> ring
  have rm : Reduces O m 1 := j.m
  have rp : Reduces O p 1 := s.p
  have sp : Reduces O ((p-N)/σ) t := c.p
  have a := (two.mul sy).add ((nc.mul s.sg).mul s.rt)
  have b := ((s.sg.add (four.mul s.st)).mul rp).add (two.mul sp)
  have r := (((two.mul sb).sub j.sv).sub (two.mul s.sg)).mul rm
  have q := ((a.add b).sub dm).sub (r.add (two.mul sm))
  have eq := cubicFormula111 (B:=B) rfl s.ne s.rate dt dg
  change G*T*(G+2*T)/E=G*m-2*(2*y+C*G*T+(G+4*T+2)*p-ρ*δ m-(2-V+2*B-2*G)*m) at eq
  rw [eq]
  convert (s.sg.mul rm).sub (two.mul q) using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower

