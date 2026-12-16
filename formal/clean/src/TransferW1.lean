import BasisW1
import RatiosW1
import DataW1
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 18000000
set_option maxRecDepth 12000

variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable (h : Ready u m) (r : Remaining) {O : ValuationSubring K}

theorem rawW1 (rows : FieldRows h r) :
    read55 h r PW1 = 0 ∧ read55 h r RW1 = 0 ∧
    read55 h r HW1 = 0 ∧ read55 h r GW1 = 0 := by
  have p : read55 h r originalP59 = 0 := rowP_zero h r rows
  have q : read55 h r originalH59 = 0 := hstar_read h r rows
  have g : read55 h r originalG59 = 0 := by
    change read55 h r g57 / (3*(realInclusion m.a)^2*(k h)^8) = 0
    rw [g57_vanish h r rows,zero_div]
  have add (x y : Term55) : read55 h r (.add x y) = read55 h r x + read55 h r y := rfl
  have sub (x y : Term55) : read55 h r (.sub x y) = read55 h r x - read55 h r y := rfl
  have mul (x y : Term55) : read55 h r (.mul x y) = read55 h r x * read55 h r y := rfl
  have der (x : Term55) : read55 h r (.der x) = δ (read55 h r x) := rfl
  simp only [PW1,RW1,HW1,GW1,add,sub,mul,der,p,q,g,map_zero,mul_zero,zero_mul,
    add_zero,sub_zero,and_self]

theorem transferW1 (rows : FieldRows h r) (dk : δ (k h)=0) (co : ConstantsIn O)
    {κ J : ResidueField O} (rk : Reduces O (k h) κ) (nk : κ ≠ 0)
    (rj : Reduces O (j h) J) {ε : K} (se : Reduces O ε 0)
    (one : ε * δ (j h) = 1) : 121*κ^4*J^2+81=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  let a := realInclusion m.a
  have ra : Reduces O a (putConstant co (m.a:ℂ)) := co.specialize _
  have na : putConstant co (m.a:ℂ) ≠ 0 :=
    (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  let c := read55 h r pivotW1
  have rc : Reduces O (ε*c) (κ^4) := by
    have q := se.mul (((rk.pow 4).mul
      ((co.specialize (m.b:ℂ)).add (ra.mul (rj.pow 2)))).sub ra)
    rw [zero_mul] at q
    have s := q.add (rk.pow 4)
    rw [zero_add] at s
    change Reduces O (ε*((k h)^4*(δ (j h)+realInclusion m.b+a*j h^2)-a)) _
    change Reduces O (ε*((k h)^4*(realInclusion m.b+a*j h^2)-a)+(k h)^4) _ at s
    convert s using 1
    linear_combination (k h)^4*one
  obtain ⟨p0,r0,h0,g0⟩ := rawW1 h r rows
  obtain ⟨e,E,Y,re,ry,non⟩ : ∃ (e : O) (E Y : ResidueField O),
      Reduces O (e:K) E ∧ Reduces O (ε^2*(e:K)^1*δ^[2] (j h)) Y ∧ (E = 1 ∨ Y = 1) := by
    by_cases hy : ε^2*δ^[2] (j h) ∈ O
    · refine ⟨1,1,residue O ⟨_,hy⟩,Reduces.one O,?_,Or.inl rfl⟩
      change Reduces O (ε^2*(1:K)^1*δ^[2] (j h)) _
      rw [one_pow,mul_one]
      exact Reduces.self (⟨_,hy⟩ : O)
    obtain ⟨e,em,_,_⟩ := pole_inverse hy
    refine ⟨e,_,1,Reduces.self e,?_,Or.inr rfl⟩
    rw [pow_one,mul_comm _ (e:K),mul_assoc,em]
    exact Reduces.one _
  have jet1 : ε^1*(e:K)^(1-1)*δ^[1] (j h) ∈ O := by
    rw [Function.iterate_one,pow_one,Nat.sub_self,pow_zero,mul_one,one]
    exact O.one_mem
  have basis (l : ℕ) := basisW1 h r (l:=l) co dk (as_member rk) (as_member rj) (ε:=ε) (e:=e)
  have b2 := basis (l:=2) (by decide) (by
    intro n hn hl; interval_cases n; exact jet1; exact as_member ry)
  have p := lowW1 h r co dk rk nk se b2 (n:=3) (b:=2) (by decide) PW1 pW1 p0 checkPW1
  have rz := zW1 (z:=δ^[3] (j h)) co nk rk rc ry p
  have b3 := basis (l:=3) (by decide) (by
    intro n hn hl; interval_cases n; exact jet1; exact as_member ry; exact as_member rz)
  have q := lowW1 h r co dk rk nk se b3 (n:=4) (b:=3) (by decide) RW1 rW1 r0 checkRW1
  have rt := tW1 (t:=δ^[4] (j h)) co nk rk rc ry rz q
  have b4 := basis (l:=4) (by decide) (by
    intro n hn hl; interval_cases n
    exact jet1
    exact as_member ry
    exact as_member rz
    exact as_member rt)
  have hh := lowW1 h r co dk rk nk se b4 (n:=3) (b:=3) (by decide) HW1 hW1 h0 checkHW1
  have gg := lowW1 h r co dk rk nk se b4 (n:=5) (b:=4) (by decide) GW1 gW1 g0 checkGW1
  exact finalW1 co rk nk rj ra na re non one ry rz rt hh gg

end QSR.Integration.Ord.AxisField.Lower
