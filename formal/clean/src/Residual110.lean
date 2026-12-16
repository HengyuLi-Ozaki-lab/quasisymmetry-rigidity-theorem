import Data110
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16600000
set_option maxRecDepth 16000

variable {O : ValuationSubring K} {ρ E T V U F L G N σ : K} {e t g : ResidueField O}

theorem residual110 (co : ConstantsIn O) (s : Seed110 O ρ E T V U F L G σ e t g)
    (j : Jets110 O ρ E T V U F L G σ e t g) {c n Y w h₂ h₅ g₃ g₅ g₉ I a Z : K}
    (rc : Reduces O c 0) (rn : Reduces O n 0) (ry : Reduces O Y 0)
    (rw0 : Reduces O w 0)
    (h2 : Reduces O (I*a/Z*h₂) 0) (h5 : Reduces O (a/Z*h₅) 0)
    (g3 : Reduces O (a/Z*g₃) 0) (g5 : Reduces O (a/Z*g₅) 0)
    (g9 : Reduces O (a/Z*(I*g₉)) 0)
    (nz : Reduces O (1+Y-w+c) 1)
    (dn : Reduces O ((ρ*δ (1+Y-w+c)+(1+Y-w+c)-1)/σ) 0)
    (p : Reduces O (((V+2*T+U+G)/E+n*T-(1+Y-w)*(1+T)-c*(1-T))/σ) 0)
    (h : Reduces O (((F-L+V*T-U+G*V)/E-n*U+(4*V+5*T+2*U+1)-Y*(4*U+5*T+2*V+T^2)-
      I*a/Z*(h₂*(V+U+2*T))-4*c*T-a/Z*(h₅*(V-U)))/σ) (3*(2*e)))
    (q : Reduces O (((T*F+2*V*U+L)/E-(4+3*T)*V-Y*((4*T+3)*U)+
      a/Z*(g₃*(F+L)+g₅*(U+V*T)-I*g₉*(F-L+V*T-U))+c*(F-L))/σ) (2*e)) :
    Center110 O ρ E T V U F L G (1+Y-w+c) σ e t g := by
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have three : Reduces O 3 3 := by simpa only [map_ofNat] using co.specialize (3:ℂ)
  have four : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  have five : Reduces O 5 5 := by simpa only [map_ofNat] using co.specialize (5:ℂ)
  refine ⟨nz,dn,?_,?_,?_⟩
  · have k := (((Reduces.one O).add ry).sub rw0).sub (rn.add rc)
    convert p.add (k.mul s.st) using 1 <;> ring
  · have y := ry.mul ((((four.mul j.su).add (five.mul s.st)).add (two.mul j.sv)).add
      (s.rt.mul s.st))
    have k := h2.mul ((j.sv.add j.su).add (two.mul s.st))
    have r := h5.mul (j.sv.sub j.su)
    have d := ((four.mul j.sv).add (five.mul s.st)).add (two.mul j.su)
    have a1 := ((h.add (rn.mul j.su)).sub d).add y
    convert ((a1.add k).add ((four.mul rc).mul s.st)).add r using 1 <;> ring
  · have d := (four.add (three.mul s.rt)).mul j.sv
    have y := ry.mul (((four.mul s.rt).add three).mul j.su)
    have vt := j.sv.mul s.rt
    have s3 := g3.mul (j.sf.add j.sl)
    have s5 := g5.mul (j.su.add vt)
    have s9 := g9.mul (((j.sf.sub j.sl).add vt).sub j.su)
    have r := rc.mul (j.sf.sub j.sl)
    convert (((((q.add d).add y).sub s3).sub s5).add s9).sub r using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower

