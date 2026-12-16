import EntryBB
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f

open OriginAG
set_option maxHeartbeats 3200000000
set_option maxRecDepth 235000
namespace ZeroBE

open CutBB
variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η ρ R S T : K} {σ : ℕ → K}

variable {s : ℂ} {co : ConstantsIn O}

theorem convert8 {x : K} (q : Reduces O (x/(originE h s)^2) 0)
    (e : ρ=originE h s/8) :
    Reduces O (x/ρ^2) 0 := by
  rw [e,div_pow,div_div_eq_mul_div,←div_mul_eq_mul_div]
  exact smulW1f q (O.pow_mem (show (8:K)∈O from natCast_mem O.toSubring 8) _)

structure Initial (h : Ready u m) (s : ℂ) (O : ValuationSubring K) (ρ : K) : Prop where
  np : ρ≠0
  sp : Reduces O ρ 0
  zz : Reduces O (ρ^2) 0
  sx : Reduces O (originX h/ρ) 0
  sy : Reduces O (originY h/ρ^2) 0
  sa : Reduces O (originA h s/ρ^2) 0
  sh : Reduces O (shift h s/ρ^2) 0
  xx : (originX h)^2/ρ^2∈O
  xe : originX h*originE h s/ρ^2∈O
  ee : (originE h s)^2/ρ^2∈O

theorem initial (co : ConstantsIn O) (v : Chart h O s)
    (hx : Reduces O (originX h/originE h s) 0)
    (ha : Tiny134 O ((originE h s)^2) (originA h s))
    (hh : Tiny134 O ((originE h s)^2) (shift h s))
    (e : ρ=originE h s/8) : Initial h s O ρ := by
  letI : CharZero (ResidueField O) := co.characteristic
  have np : ρ≠0 := by rw [e];exact div_ne_zero v.nzE (by norm_num)
  have sp : Reduces O ρ 0 := by
    rw [e]
    simpa only [zero_div,Nat.cast_ofNat] using v.redE.div (CubicI.num O 8) (by norm_num)
  have z := sp.pow 2
  rw [zero_pow (by decide : 2≠0)] at z
  have x : Reduces O (originX h/ρ) 0 := by
    rw [e,div_div_eq_mul_div,←div_mul_eq_mul_div]
    exact smulW1f hx (show (8:K)∈O from natCast_mem O.toSubring 8)
  have eu : Reduces O (originE h s/ρ) 8 := by
    rw [e,div_div_eq_mul_div,mul_div_cancel_left₀ _ v.nzE]
    exact CubicI.num O 8
  have xe := x.mul eu
  have xx := x.pow 2
  have ee := eu.pow 2
  rw [div_pow,zero_pow (by decide : 2≠0)] at xx
  rw [div_pow] at ee
  rw [div_mul_div_comm,←pow_two,zero_mul] at xe
  have aa := convert8 ha e
  have sh := convert8 hh e
  have x3 := smulW1f xx (as_member v.redX)
  rw [div_mul_eq_mul_div,←pow_succ] at x3
  have p := (project co v (ρ^2) (as_member aa) (as_member sh)
    (as_member x3) (as_member xe)).2.1
  have hs : Tiny134 O (ρ^2) (shift h s) := sh
  have hx3 : Tiny134 O (ρ^2) ((originX h)^3) := x3
  have hxe : Tiny134 O (ρ^2) (originX h*originE h s) := xe
  have y := ((p.sub (hx3.mul (show (4:K)∈O from natCast_mem O.toSubring 4))).sub hxe).sub
    (hs.mul (show (6:K)∈O from natCast_mem O.toSubring 6))
  rw [add_sub_cancel_right,add_sub_cancel_right,add_sub_cancel_right] at y
  exact ⟨np,sp,z,x,y.cancel (CubicI.num O 4) (by norm_num),aa,sh,
    as_member xx,as_member xe,as_member ee⟩

end ZeroBE
end QSR.Integration.Ord.AxisField.Lower.OriginAS
