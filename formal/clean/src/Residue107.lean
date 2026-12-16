import Est106
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16600000
set_option maxRecDepth 16000

variable {O : ValuationSubring K} {σ T V U F L c n Y q : K} {z g : ResidueField O}

theorem residueP107 (e : Est106 O σ T V U F L c n Y z g) {w : K}
    (rw0 : Reduces O w 0)
    (eq : Reduces O ((q+n*T-(1+Y-w)*(1+T)-c*(1-T))/σ) 0) :
    Reduces O ((q-(2*c+n))/σ) z := by
  have k := (((Reduces.one O).add e.ry).sub rw0).sub (e.rn.add e.rc)
  convert eq.add (k.mul e.st) using 1 <;> ring

theorem residueH107 (co : ConstantsIn O) (e : Est106 O σ T V U F L c n Y z g)
    {I a Z h₂ h₅ : K} (h2 : Reduces O (I*a/Z*h₂) 0) (h5 : Reduces O (a/Z*h₅) 0)
    (eq : Reduces O ((q-n*U+(4*V+5*T+2*U+1)-Y*(4*U+5*T+2*V+T^2)-
      I*a/Z*(h₂*(V+U+2*T))-4*c*T-a/Z*(h₅*(V-U)))/σ) 0) :
    Reduces O ((q-(-2-4*c+n))/σ) (-z+2*g) := by
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
  have four : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  have five : Reduces O 5 5 := by simpa only [map_ofNat] using co.specialize (5:ℂ)
  have j := e.sy.mul ((((four.mul e.u).add (five.mul e.t)).add (two.mul e.v)).add (e.t.pow 2))
  have k := h2.mul ((e.sv.add e.su).add (two.mul e.st))
  have r := h5.mul (e.sv.sub e.su)
  have d := ((four.mul e.sv).add (five.mul e.st)).add (two.mul e.su)
  have a1 := ((eq.add (e.rn.mul e.su)).sub d).add j
  convert ((a1.add k).add ((four.mul e.rc).mul e.st)).add r using 1 <;> ring

theorem residueG107 (co : ConstantsIn O) (e : Est106 O σ T V U F L c n Y z g)
    {I a Z g₃ g₅ g₉ : K} (g3 : Reduces O (a/Z*g₃) 0) (g5 : Reduces O (a/Z*g₅) 0)
    (g9 : Reduces O (a/Z*(I*g₉)) 0)
    (eq : Reduces O ((q-(4+3*T)*V-Y*((4*T+3)*U)+
      a/Z*(g₃*(F+L)+g₅*(U+V*T)-I*g₉*(F-L+V*T-U))+c*(F-L))/σ) 0) :
    Reduces O ((q-(1-2*c))/σ) (3*z) := by
  have three : Reduces O 3 3 := by simpa only [map_ofNat] using co.specialize (3:ℂ)
  have four : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  have d := ((four.add (three.mul e.t)).mul e.sv).add (three.mul e.st)
  have y := e.sy.mul (((four.mul e.t).add three).mul e.u)
  have vt := (e.sv.mul e.t).add e.st
  have s3 := g3.mul (e.sf.add e.sl)
  have s5 := g5.mul (e.su.add vt)
  have s9 := g9.mul (((e.sf.sub e.sl).add vt).sub e.su)
  have r := e.rc.mul (e.sf.sub e.sl)
  convert (((((eq.add d).add y).sub s3).sub s5).add s9).sub r using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower

