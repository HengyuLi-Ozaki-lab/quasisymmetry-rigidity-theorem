import DataW1c
import PivotW1c
import JetsW1c
import BasisW1c
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 18000000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K} {ε : K} {e : O}

theorem glowW1c (rows : FieldRows h r) (co : ConstantsIn O)
    {κ : ResidueField O} (rk : Reduces O (k h) κ) (nk : κ ≠ 0)
    (se : Reduces O ε 0) (b4 : Basis59 O ε e (symbol55 h r) 4 0) :
    Reduces O (ε^6*(e:K)^4*read55 h r GW1c) 0 := by
  have a : Reduces O (realInclusion m.a) (putConstant co (m.a:ℂ)) := co.specialize _
  have u : Reduces O (Pack.basis (symbol55 h r)) (κ*putConstant co (m.a:ℂ)) := rk.mul a
  have nz : κ*putConstant co (m.a:ℂ) ≠ 0 :=
    mul_ne_zero nk ((map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne))
  have f := (data_band co (as_member se) b4 u nz (runCode_spec h r _) part_G59 (by decide)).neg
  have gz : read55 h r originalG59 = 0 := by
    change read55 h r g57 / (3*(realInclusion m.a)^2*(k h)^8) = 0
    rw [g57_vanish h r rows,zero_div]
  change Band O ε e 0 5 3 (-(read55 h r originalG59-read55 h r principalG59)) at f
  rw [gz,zero_sub,neg_neg] at f
  have s := se.mul ((((a.mul (rk.pow 4)).mul (Reduces.self e)).mul
    (Reduces.self (⟨_,f.mem⟩:O))))
  rw [zero_mul] at s
  change Reduces O (ε*(realInclusion m.a*(k h)^4*(e:K)*(ε^5*(e:K)^3*read55 h r principalG59))) 0 at s
  change Reduces O (ε^6*(e:K)^4*(realInclusion m.a*(k h)^4*read55 h r principalG59)) 0
  convert s using 1
  ring

theorem accelerationW1c (rows : FieldRows h r) (curve : CurveFastW1b h)
    (inc : ∀ z ∈ Positions h, z ∈ O) (out : X h ∉ O) : δ^[2] (k h) / (δ (k h))^2 ∈ O := by
  obtain ⟨closed,cent⟩ := curve
  obtain ⟨bad,_,κ,c,rk,rq,nk,_,non⟩ := cent O inc out
  have co : ConstantsIn O := fun z => inc _ ((Positions h).algebraMap_mem z)
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨mk,mw⟩ := positions_mem h
  have mj := (shear_first h mk mw).1
  have rj := Reduces.self (⟨_,inc _ mj⟩:O)
  obtain ⟨ε,one,_,zero⟩ := pole_inverse bad
  have se : Reduces O (ε:K) 0 := ⟨ε,rfl,zero⟩
  have rx : Reduces O ((ε:K)*δ (k h)) 1 := by rw [one]; exact Reduces.one O
  by_contra not_mem
  obtain ⟨e,eh,_,ez⟩ := pole_inverse not_mem
  have ze : Reduces O (e:K) 0 := ⟨e,rfl,ez⟩
  have ry : Reduces O ((ε:K)^2*(e:K)^1*δ^[2] (k h)) 1 := by
    rw [pow_one,eq_inv_of_mul_eq_one_left one,inv_pow]
    convert Reduces.one O using 1
    rw [← eh,div_eq_mul_inv]
    ring
  let q := δ (j h)/δ (k h)
  have rel := relatedW1c co inc mj closed one ze (as_member ry)
  have rX : Reduces O ((ε:K)*δ (j h)) c := by rw [rel.j1]; exact rq
  have rY : Reduces O ((ε:K)^2*(e:K)^1*δ^[2] (j h)) c := by
    simpa only [sub_add_cancel,zero_add,mul_one] using rel.j2.add (rq.mul ry)
  let a := realInclusion m.a
  let b := realInclusion m.b
  have ra : Reduces O a (putConstant co (m.a:ℂ)) := co.specialize _
  have rb : Reduces O b (putConstant co (m.b:ℂ)) := co.specialize _
  have rA : Reduces O ((ε:K)*read55 h r pkW1c) 1 := by
    have s := rx.sub (se.mul ((ra.mul rk).mul rj))
    rw [zero_mul,sub_zero,← mul_sub] at s
    exact s
  have rB : Reduces O ((ε:K)*read55 h r pjW1c) (κ^6*c) := by
    have s := ((rk.pow 6).mul ((rX.add (se.mul rb)).add (se.mul (ra.mul (rj.pow 2))))).sub
      (se.mul (ra.mul (rk.pow 2)))
    simp only [zero_mul,add_zero,sub_zero] at s
    change Reduces O ((ε:K)*((k h)^6*(δ (j h)+b+a*(j h)^2)-a*(k h)^2)) _
    change Reduces O ((k h)^6*((ε:K)*δ (j h)+(ε:K)*b+(ε:K)*(a*(j h)^2))-(ε:K)*(a*(k h)^2)) _ at s
    convert s using 1;ring
  have jets1 : (ε:K)^1*(e:K)^(1-1)*δ^[1] (k h) ∈ O ∧ (ε:K)^1*(e:K)^(1-1)*δ^[1] (j h) ∈ O := by
    simp only [pow_one,Nat.sub_self,pow_zero,mul_one,Function.iterate_one]
    exact ⟨as_member rx,as_member rX⟩
  have jets2 := And.intro (as_member ry) (as_member rY)
  have base (l : ℕ) := basisW1c h r co (as_member rk) (as_member rj) (ε:=(ε:K)) (e:=e) (l:=l)
  have b2 := base (l:=2) (by decide) (by
    intro n hn hl;interval_cases n;exact jets1;exact jets2)
  have p0 : read55 h r originalP59 = 0 := rowP_zero h r rows
  have zp : Reduces O ((ε:K)^4*(e:K)^2*read55 h r PW1c) 0 := by
    change Reduces O ((ε:K)^4*(e:K)^2*(a*(k h)^2*read55 h r originalP59)) 0
    rw [p0,mul_zero,mul_zero]; exact Reduces.zero O
  have p := lowW1c h r co rk nk se ze b2 (n:=4) (b:=1) (by decide) PW1c pW1c zp checkPW1c
  obtain ⟨rz,rZ⟩ := thirdW1c co non rk rq rA rB ry rY rel.j3 p
  have jets3 := And.intro (as_member rz) (as_member rZ)
  have b3 := base (l:=3) (by decide) (by
    intro n hn hl;interval_cases n;exact jets1;exact jets2;exact jets3)
  have zr : Reduces O ((ε:K)^5*(e:K)^3*read55 h r RW1c) 0 := by
    change Reduces O ((ε:K)^5*(e:K)^3*(a*(k h)^2*δ (read55 h r originalP59))) 0
    rw [p0,map_zero,mul_zero,mul_zero];exact Reduces.zero O
  have d := lowW1c h r co rk nk se ze b3 (n:=5) (b:=2) (by decide) RW1c rW1c zr checkRW1c
  obtain ⟨rt,rT⟩ := fourthW1c co non rk rq rA rB ry rY rz rZ (rel.j4 (as_member rz)) d
  have jets4 := And.intro (as_member rt) (as_member rT)
  have b4 := base (l:=4) (by decide) (by
    intro n hn hl;interval_cases n;exact jets1;exact jets2;exact jets3;exact jets4)
  have zg := glowW1c h r rows co rk nk se b4
  have g := lowW1c h r co rk nk se ze b4 (n:=6) (b:=3) (by decide) GW1c gW1c zg checkGW1c
  exact contradictionW1c co non rk ry rY rz rZ rt rT g

end QSR.Integration.Ord.AxisField.Lower
