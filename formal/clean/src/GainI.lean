import LinI
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.ScaleI
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 45000000
set_option maxRecDepth 110000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}


variable {x y d z : K}

def Gains (O : ValuationSubring K) (η z x y d : K) : Prop :=
  Span O η d x ∧ Span O η d y ∧ Span O η (d^2) (2*z*x+3*d) ∧
    Span O η (d^2) (z*y+3*d)

theorem gains (co : ConstantsIn O) (g : Tangent69 h O η)
    (mx : x∈intrinsic h) (my : y∈intrinsic h) (md : d∈intrinsic h) (mz : z∈intrinsic h)
    (sx : Reduces O x 0) (sy : Reduces O y 0) (sd : Reduces O d 0)
    (rz : Reduces O z n) (nn : n≠0) (np : n+1≠0)
    (dx : η*δ x=y) (de : η*δ d=(2-z)*(d+4*z)-4*(η*δ z))
    (hm : eqM2g (x-2) z (d+4*z) (η*δ z)/η∈O)
    (hq : eqQ2g (x-2) z (d+4*z) y (η*δ y)/η∈O)
    (hb : eqB2g (x-2) z (d+4*z) y/η∈O) : Gains O η z x y d := by
  classical
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨r,mem,nr,dom⟩ := scale138 (O:=O) ({x,y,d,η}:Finset K) ⟨η,by simp,g.ne⟩
  have rx := dom x (by simp)
  have ry := dom y (by simp)
  have rd := dom d (by simp)
  obtain ⟨Xb,Yb⟩ := first co g mx my md mz (as_member sx) (as_member sy) rz nn np
    rx ry rd nr dx de hm hq hb
  have sr : Span O η d r := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at mem
    rcases mem with he|he|he|he <;> subst r
    · have two : Reduces O 2 2 := by simpa only [map_ofNat] using co.specialize (2:ℂ)
      exact reduce_scale Xb (two.mul rz) (mul_ne_zero (by norm_num) nn) sx
        (ofNat_mem O.toSubring 3)
    · exact reduce_scale Yb rz nn sy (ofNat_mem O.toSubring 3)
    · exact ⟨0,1,O.zero_mem,O.one_mem,by ring⟩
    · exact ⟨1,0,O.one_mem,O.zero_mem,by ring⟩
  have ax := sr.mul rx
  have ay := sr.mul ry
  rw [mul_div_cancel₀ _ nr] at ax ay
  exact ⟨ax,ay,Xb.restrict (as_member g.tiny) (as_member sd) sr,
    Yb.restrict (as_member g.tiny) (as_member sd) sr⟩

end QSR.Integration.Ord.AxisField.Lower.ScaleI
