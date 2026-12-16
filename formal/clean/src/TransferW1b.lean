import BasisW1b
import FinalW1b
import DataW1b
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 18000000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K}

theorem rawW1b (rows : FieldRows h r) :
    read55 h r PW1b = 0 ∧ read55 h r RW1b = 0 ∧
    read55 h r HW1b = 0 ∧ read55 h r GW1b = 3*(realInclusion m.a)^2*(k h)^8*read55 h r principalG59 := by
  have p : read55 h r originalP59 = 0 := rowP_zero h r rows
  have q : read55 h r originalH59 = 0 := hstar_read h r rows
  have sub (x y : Term55) : read55 h r (.sub x y) = read55 h r x - read55 h r y := rfl
  have mul (x y : Term55) : read55 h r (.mul x y) = read55 h r x * read55 h r y := rfl
  have div (x y : Term55) : read55 h r (.div x y) = read55 h r x / read55 h r y := rfl
  have der (x : Term55) : read55 h r (.der x) = δ (read55 h r x) := rfl
  simp only [PW1b,RW1b,HW1b,GW1b,sub,mul,div,der,p,q,map_zero,mul_zero,zero_mul,
    add_zero,sub_zero,zero_div,and_self,true_and]
  rfl

theorem glowW1b (rows : FieldRows h r) (co : ConstantsIn O) (dj : δ (j h) = 0)
    {κ : ResidueField O} (rk : Reduces O (k h) κ) (nk : κ ≠ 0)
    {ε : K} {e : O} (se : Reduces O ε 0) (b4 : Basis59 O ε e (symbol55 h r) 4 0) :
    Reduces O (ε^6*(e:K)^4*read55 h r gW1b) 0 := by
  have a : Reduces O (realInclusion m.a) (putConstant co (m.a:ℂ)) := co.specialize _
  have u : Reduces O (Pack.basis (symbol55 h r)) (κ*putConstant co (m.a:ℂ)) := rk.mul a
  have nz : κ*putConstant co (m.a:ℂ) ≠ 0 :=
    mul_ne_zero nk ((map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne))
  have d := data_band co (as_member se) b4 u nz (code_specW1b h r dj _) checkGW1b (by decide)
  have f := (data_band co (as_member se) b4 u nz (runCode_spec h r _) part_G59 (by decide)).neg
  have gz : read55 h r originalG59 = 0 := by
    change read55 h r g57 / (3*(realInclusion m.a)^2*(k h)^8) = 0
    rw [g57_vanish h r rows,zero_div]
  change Band O ε e 0 5 3 (-(read55 h r originalG59-read55 h r principalG59)) at f
  rw [gz,zero_sub,neg_neg] at f
  have three : Reduces O 3 3 := by simpa only [map_ofNat] using co.specialize (3:ℂ)
  have c := ((((three.mul (a.pow 2)).mul (rk.pow 8)).mul (Reduces.self e)).mul
    (Reduces.self (⟨_,f.mem⟩:O))).sub (Reduces.self (⟨_,d.mem⟩:O))
  have s := se.mul c
  rw [zero_mul] at s
  change Reduces O (ε*(3*(realInclusion m.a)^2*(k h)^8*(e:K)*(ε^5*(e:K)^3*read55 h r principalG59)-
    ε^5*(e:K)^4*(read55 h r GW1b-read55 h r gW1b))) 0 at s
  rw [(rawW1b h r rows).2.2.2] at s
  convert s using 1
  ring

theorem transferW1b (rows : FieldRows h r) (dj : δ (j h)=0) (co : ConstantsIn O)
    {κ J : ResidueField O} (rk : Reduces O (k h) κ) (nk : κ ≠ 0)
    (rj : Reduces O (j h) J) {ε : K} (se : Reduces O ε 0)
    (one : ε * δ (k h) = k h) :
    ∃ v : ResidueField O, 4*v^4-17*v^3+27*v^2+3*v-25=0 ∧
      (3*v^3-15*v^2+5*v-9)*κ^4*(putConstant co (m.b:ℂ)+putConstant co (m.a:ℂ)*J^2)+
      putConstant co (m.a:ℂ)*(-3*v^3+13*v^2+4*v-40)=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  let a := realInclusion m.a
  have ra : Reduces O a (putConstant co (m.a:ℂ)) := co.specialize _
  have na : putConstant co (m.a:ℂ) ≠ 0 :=
    (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have rx : Reduces O (ε * δ (k h)) κ := one.symm ▸ rk
  let c := read55 h r pivotW1b
  have rc : Reduces O (ε*c) κ := by
    have q := rx.sub (se.mul ((ra.mul rj).mul rk))
    rw [zero_mul,sub_zero,← mul_sub] at q
    exact q
  obtain ⟨p0,r0,h0,g0⟩ := rawW1b h r rows
  obtain ⟨e,E,Y,re,ry,non⟩ : ∃ (e : O) (E Y : ResidueField O),
      Reduces O (e:K) E ∧ Reduces O (ε^2*(e:K)^1*δ^[2] (k h)) (κ*Y) ∧ (E = 1 ∨ Y = 1) := by
    by_cases hy : ε^2*δ^[2] (k h) ∈ O
    · refine ⟨1,1,residue O ⟨_,hy⟩/κ,Reduces.one O,?_,Or.inl rfl⟩
      change Reduces O (ε^2*(1:K)^1*δ^[2] (k h)) _
      rw [one_pow,mul_one,mul_div_cancel₀ _ nk]
      exact Reduces.self (⟨_,hy⟩ : O)
    obtain ⟨e,em,_,_⟩ := pole_inverse hy
    let l : O := ⟨k h,as_member rk⟩
    refine ⟨l*e,_,1,Reduces.self _,?_,Or.inr rfl⟩
    change Reduces O (ε^2*(k h * (e:K))^1*δ^[2] (k h)) (κ*1)
    rw [pow_one,mul_one]
    convert rk using 1
    linear_combination k h * em
  have jet1 : ε^1*(e:K)^(1-1)*δ^[1] (k h) ∈ O := by
    rw [Function.iterate_one,pow_one,Nat.sub_self,pow_zero,mul_one,one]
    exact as_member rk
  have basis (l : ℕ) := basisW1b h r (l:=l) co dj (as_member rk) (as_member rj) (ε:=ε) (e:=e)
  have b2 := basis (l:=2) (by decide) (by
    intro n hn hl; interval_cases n; exact jet1; exact as_member ry)
  have p := lowW1b h r co dj rk nk se b2 (n:=3) (b:=2) (by decide) PW1b pW1b p0 checkPW1b
  have rz := zW1b (z:=δ^[3] (k h)) co nk rk rx re rc ry p
  have b3 := basis (l:=3) (by decide) (by
    intro n hn hl; interval_cases n; exact jet1; exact as_member ry; exact as_member rz)
  have q := lowW1b h r co dj rk nk se b3 (n:=4) (b:=3) (by decide) RW1b rW1b r0 checkRW1b
  have rt := tW1b (t:=δ^[4] (k h)) co nk rk rx re rc ry rz q
  have b4 := basis (l:=4) (by decide) (by
    intro n hn hl; interval_cases n
    exact jet1
    exact as_member ry
    exact as_member rz
    exact as_member rt)
  have hh := lowW1b h r co dj rk nk se b4 (n:=3) (b:=3) (by decide) HW1b hW1b h0 checkHW1b
  have gg := glowW1b h r rows co dj rk nk se b4
  exact finalW1b co rk nk rj ra na (co.specialize (m.b:ℂ)) re non rx ry rz rt hh gg

end QSR.Integration.Ord.AxisField.Lower
