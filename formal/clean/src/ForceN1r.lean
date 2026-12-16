import ReadN1r
import PrincipalN1r
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}
variable {e : K}

def EquationN1r (h : Ready u m) (r : Remaining) (co : ConstantsIn O) (w v : ResidueField O) : Prop :=
  quadN1r (putConstant co (m.a:ℂ)) (putConstant co (m.b:ℂ)) (putConstant co (m.lam:ℂ))
    (putConstant co (r.p₂ 0:ℂ)) (putConstant co (r.p₂ 1:ℂ)) (putConstant co (r.p₂ 2:ℂ)) w v=0

theorem forceN1r (r : Remaining) (rows : FieldRows h r)
    (g : MovingW0j h O e 1) (mv : V76 h∈O)
    {w v : ResidueField O} (hw : Reduces O (W h) w)
    (rb : Reduces O (bendN1q h e/e) (16*v)) (rx : Reduces O (corrN1q h e/e) (-2*v))
    (mz : (bendN1q h e+8*corrN1q h e)/e^2∈O) :
    EquationN1r h r g.co w v := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  let co := g.co
  let b := bendN1q h e
  let x := corrN1q h e
  let z := b+8*x
  have l : L h 1 ≤ intrinsic h := layer_le δ _ _ (fun i _ => seeds δ _ _ i)
  have mx : x∈intrinsic h := sub_mem (mul_mem (pow_mem g.me 2)
    (intrinsic_stable h _ (l (first_coords h).2.2.2))) (intrinsic h).one_mem
  have mb : b∈intrinsic h := add_mem (mul_mem (pow_mem g.me 2) (pow_mem (intrinsic_jets h 0).1 2))
    (natCast_mem (intrinsic h) 4)
  have mZ : z∈intrinsic h := add_mem mb (mul_mem (natCast_mem (intrinsic h) 8) mx)
  obtain ⟨j,rj⟩ : ∃ j, Reduces O (z/e^2) j := ⟨_,Reduces.self (⟨_,mz⟩:O)⟩
  have dZ := scaledN1q g (pow_mem g.me 2) (pow_ne_zero 2 g.ne) (ratesN1q g).2 mZ rj
  have dx := scaledN1q g g.me g.ne (ratesN1q g).1 mx rx
  have sb := smulW1f g.te (as_member rb)
  have sx := smulW1f g.te (as_member rx)
  rw [mul_div_cancel₀ _ g.ne] at sb sx
  have num (n : ℕ) : Reduces O (n:K) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have two : Reduces O 2 2 := by simpa only [Nat.cast_ofNat] using num 2
  have four : Reduces O 4 4 := by simpa only [Nat.cast_ofNat] using num 4
  have ra := co.specialize (m.a:ℂ)
  have ij : (16:ResidueField O)*v= -8*(-2*v) := by ring
  rw [ij] at rb
  have at0 := (((four.mul rx).sub ((num 8).mul dx)).sub (((num 16).mul sx).mul rx)).add ((num 6).mul rb)
  have main := (two.mul (ra.pow 2)).mul (((((dZ.add (two.mul rj)).add ((four.mul rb).mul rx))).add
    ((num 24).mul (rx.pow 2))).add (hw.mul at0))
  simp only [Nat.cast_ofNat] at main
  have jr := sb.sub four
  rw [bendN1q,add_sub_cancel_right,zero_sub] at jr
  have ex : Reduces O (e*X h) 1 := by rw [g.one]; exact Reduces.one O
  have md := (xjetsW1i h g.still g.me g.ne g.one g.de).1
  obtain ⟨t,rt⟩ : ∃ t, Reduces O (V76 h) t := ⟨_,Reduces.self (⟨_,mv⟩:O)⟩
  obtain ⟨p,q⟩ := jet2W1i h g.still g.me g.ne (one_mem (intrinsic h)) one_ne_zero
    vmemW1i g.de (y:=0) (w:=t)
    (by rw [show δ (1:K)=0 by simpa using derivative_numeral δ 1,mul_zero,zero_div,neg_zero];exact Reduces.zero O)
    (by rw [one_mul];exact rt)
  simp only [one_mul,zero_mul,mul_zero] at p q
  have tail := readN1r ra (ra.mul (co.specialize (m.b:ℂ))) (co.specialize (m.lam:ℂ)) hw
    (co.specialize (r.K₀:ℂ)) (co.specialize (r.p₂ 0:ℂ)) (co.specialize (r.p₂ 1:ℂ))
    (co.specialize (r.p₂ 2:ℂ)) g.st rt g.te jr ex md p q
  have all := main.add tail
  have na : putConstant co (m.a:ℂ)≠0 := (map_ne_zero _).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have van := principalExactN1r r rows g
  have rel := all.unique (show Reduces O _ 0 from van.symm ▸ Reduces.zero O)
  exact clearN1r na rel rfl

end QSR.Integration.Ord.AxisField.Lower
