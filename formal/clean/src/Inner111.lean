import Exact111
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16600000
set_option maxRecDepth 16000

variable {O : ValuationSubring K} {ρ E T V U F L G N σ : K} {e t g : ResidueField O}
variable {C : K}

theorem inner111 (co : ConstantsIn O) (s : Seed110 O ρ E T V U F L G σ e t g) 
    (j : Jets110 O ρ E T V U F L G σ e t g) (c : Center110 O ρ E T V U F L G N σ e t g) (nc : Reduces O C 1)
    (dt : ρ*δ T=U-T^2-(V-1)*T)
    (dv : ρ*δ V=F-(1+2*(V-1))*V)
    (du : ρ*δ U=L-(T+2*(V-1))*U)
    (dg : ρ*δ G=(-(V-1+T)+E*C)*G)
    (ns : σ ≠ 0) (ts : Reduces O σ 0)
    (dp : Reduces O ((ρ*δ ((V+2*T+U+G)/E)+N-1)/σ) (t+e)) :
    let B := V+T+G
    let M := 2*B+G*T+2*T*(T+1)
    let p := (V+2*T+U+G)/E
    let w := (F-L+V*T-U+G*V)/E
    let f := (T*F+2*V*U+L)/E
    let y := (ρ*δ B+(1+T+2*(V-1))*B)/E
    let x := ρ*δ p+(2-V)*p-C*G
    Reduces O (y/σ) (2*t+e+2*g) ∧
    Reduces O ((M/E-2*N+1)/σ) (-2*t+4*e) := by
  intro B M p w f y x
  letI : CharZero (ResidueField O) := co.characteristic
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have one := Reduces.one O
  have five : Reduces O 5 5 := by simpa only [map_ofNat] using co.specialize (5:ℂ)
  have six : Reduces O 6 6 := by simpa only [map_ofNat] using co.specialize (6:ℂ)
  have rp : Reduces O p 1 := s.p
  have rw1 : Reduces O w (-1) := s.h
  have sp : Reduces O ((p-N)/σ) t := c.p
  have sw : Reduces O ((w+1)/σ) (3*t+4*g) := c.h
  have sf : Reduces O (f/σ) (4*(e-2*t-g)+2*e) := c.f
  have z := nc.mul s.sg
  have rx : Reduces O x 2 := by
    have dq : Reduces O (ρ*δ p) 0 := by
      have zero := dp
      change Reduces O ((ρ*δ p+N-1)/σ) (t+e) at zero
      -- Use regularity of the direction scale.
      have r := zero.mul ts
      rw [div_mul_cancel₀ _ ns] at r
      convert (r.sub c.rn).add one using 1 <;> ring
    unfold x
    convert (dq.add ((two.sub s.rv).mul rp)).sub (nc.mul s.rg) using 1 <;> ring
  have sx : Reduces O ((x-1-N)/σ) (5*t) := by
    change Reduces O ((ρ*δ p+N-1)/σ) (t+e) at dp
    unfold x
    convert ((dp.add (two.mul sp)).sub (j.sv.mul rp)).sub z using 1 <;> ring
  obtain ⟨eq₁,eq₂⟩ := exact111 s dt dv du dg
  change 2*y=x+w+(T+2*V-1)*p+2*C*G at eq₁
  change 2*((V-1)*(M/E))=(1+T)*x+(T-1)*w+(T^2+2*T*V-2*T+6*V-5)*p-2*f at eq₂
  constructor
  · have a := ((sx.add sw).add (((s.st.add (two.mul j.sv)).mul rp).sub sp)).add (two.mul z)
    rw [show y/σ=2*y/σ/2 by ring,eq₁]
    convert a.div two two_ne_zero using 1 <;> ring
  · have l := (((s.rt.mul s.st).add ((two.mul s.st).mul s.rv)).sub
        (two.mul s.st)).add (six.mul j.sv)
    have a := ((((sx.add (s.st.mul rx)).add ((s.st.mul rw1).sub sw)).add
      ((l.mul rp).sub (five.mul sp))).sub (two.mul sf))
    have jm : Reduces O (M/E) 1 := j.m
    have r := (j.sv.mul jm).sub (a.div two two_ne_zero)
    rw [show (M/E-2*N+1)/σ =
      V/σ*(M/E)-(2*((V-1)*(M/E))-2+4*N)/σ/2 by ring,eq₂]
    convert r using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower

