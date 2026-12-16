import RatioN1q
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

variable {b x C : K}
theorem firstN1q (g : MovingW0j h O e 1)
    (mb : b∈intrinsic h) (mx : x∈intrinsic h)
    (sb : Reduces O b 0) (sx : Reduces O x 0) (db : e*δ b=(8-2*b)*x)
    (mc : C∈O)
    (eq : e*δ (b+8*x)+2*(b+8*x)+4*b*x+24*x^2+
      e*W h*(4*x-8*(e*δ x)-16*x^2+6*b)=e^2*C) :
    b/e∈O ∧ x/e∈O := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  obtain ⟨v,lv⟩ : ∃ v, Reduces O (e*δ b/b) v := ⟨_,Reduces.self (⟨_,g.log _ mb⟩:O)⟩
  have rd := ratioN1q g sb db lv
  have num (n : ℕ) : Reduces O (n:K) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have two : Reduces O 2 2 := by simpa only [Nat.cast_ofNat] using num 2
  have four : Reduces O 4 4 := by simpa only [Nat.cast_ofNat] using num 4
  have eight : Reduces O 8 8 := by simpa only [Nat.cast_ofNat] using num 8
  have c24 : Reduces O 24 24 := by simpa only [Nat.cast_ofNat] using num 24
  by_cases nb : b=0
  · subst b
    have zx : x=0 := by norm_num at db;exact db
    rw [zx,zero_div]
    exact ⟨O.zero_mem,O.zero_mem⟩
  have one : Reduces O (b/b) 1 := by rw [div_self nb];exact Reduces.one O
  have rg := one.add (eight.mul rd)
  rw [←mul_div_assoc,←add_div] at rg
  have mg : b+8*x∈intrinsic h := add_mem mb (mul_mem (natCast_mem (intrinsic h) 8) mx)
  have dg := scaledN1q g mb nb lv mg rg
  have m : b/e∈O := by
    apply Classical.byContradiction
    intro bad
    obtain ⟨c,t,_,s⟩ := pole_inverse bad
    have se : Reduces O (e/b) 0 := by rw [←inv_div];exact ⟨c,eq_inv_of_mul_eq_one_left t,s⟩
    have prod := scaledN1q g mb nb lv mx rd
    have ew := smulW1f g.te g.iw
    have i := as_member rd
    have m₂ := O.toSubring.mul_mem (as_member sx) i
    have tail := O.toSubring.add_mem (O.toSubring.sub_mem
      (O.toSubring.sub_mem (O.toSubring.mul_mem (as_member four) i)
        (O.toSubring.mul_mem (as_member eight) (as_member prod)))
        (O.toSubring.mul_mem (show (16:K)∈O from natCast_mem O.toSubring 16) m₂)) (show (6:K)∈O from natCast_mem O.toSubring 6)
    have u := (((dg.add (two.mul rg)).add (four.mul sx)).add (c24.mul (sx.mul rd))).add
      (smulW1f ew tail)
    have l := smulW1f se (O.toSubring.mul_mem (as_member g.te) mc)
    have out : Reduces O (e/b*(e*C)) ((v+2)*(1+8*(v/8))) := by
      convert u using 1
      · rw [show e/b*(e*C)=e^2*C/b by ring,←eq]
        field_simp
        ring
      · ring
    exact resonanceN1q g mb bad lv (out.unique l)
  refine ⟨m,?_⟩
  convert O.toSubring.mul_mem (as_member rd) m using 1
  field_simp <;> ring

end QSR.Integration.Ord.AxisField.Lower
