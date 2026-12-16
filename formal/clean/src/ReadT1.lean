import FormT1
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 3600000
set_option maxRecDepth 250000
attribute [local instance] czW1f
namespace PackT
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}

variable {e : K}

noncomputable def valT1 (h : Ready u m) (r : Remaining) (e : K) :=
  headT1 e 1 (e^2*k h^2) (e^2*δ (X h)) (W h) (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam)
    (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2))
    (realInclusion r.K₀) (inc (torsion h))

noncomputable def atT1 {F : Type} [Field F] (a b l p q r w : F) :=
  quadN1r a b l p q r w 0 + a*b+2*w^2

theorem residueT1 {a b l p q r w : K} {A B L P Q R W : ResidueField O}
    (ra : Reduces O a A) (rb : Reduces O b B) (rl : Reduces O l L)
    (rp : Reduces O p P) (rq : Reduces O q Q) (rr : Reduces O r R)
    (rw : Reduces O w W) (na : A≠0) :
    Reduces O (atT1 a b l p q r w) (atT1 A B L P Q R W) := by
  have num (n : ℕ) : Reduces O (n:K) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have t1 := ((num 12).sub ((((num 4).mul rp).sub ((((num 2).mul rb).mul rr).div ra na)).sub
    (rb.mul rl))).mul (rw.pow 2)
  have t2 := (((num 6).mul rb).mul rq).mul rw
  have t3 := (ra.mul rb).mul (((((num 2).mul rp).sub ((((num 4).mul rb).mul rr).div ra na)).add
    (rb.mul rl)).sub (num 5))
  have z := ((((t1.sub t2).add t3).add (ra.mul rb)).add ((num 2).mul (rw.pow 2)))
  simpa only [atT1,quadN1r,Nat.cast_ofNat,zero_pow (by decide : 2≠0),mul_zero,zero_mul,
    sub_zero,zero_add] using z

def ExpansionT1 : Prop :=
  ∀ {O : ValuationSubring K} {e f i j w a b l p q r u t : K},
    e∈O → f∈O → i∈O → j∈O → w∈O → a∈O → b∈O → l∈O → p∈O → q∈O → r∈O →
    u∈O → t∈O → a⁻¹∈O → a≠0 → ∃ c ∈ O,
    headT1 e 1 (e*f*i-4) (1+e*f*j) w a b l p q r u t =
      e*f*(-11520*(i+4*j)+e*c)+e^2*(-9216*(quadN1r a b l p q r w 0+a*b+2*w^2))

theorem readT1 (expansion : ExpansionT1) (r : Remaining) (g : MovingW0j h O e 1) {w : ResidueField O}
    (hw : Reduces O (W h) w) (mt : inc (torsion h)∈O)
    {f d : K} {i j y : ResidueField O} (mf : f∈O) (nf : f≠0)
    (fd : f*d=e) (rd : Reduces O d y)
    (rb : Reduces O (bendN1q h e/(e*f)) i)
    (rx : Reduces O (corrN1q h e/(e*f)) j) :
    Reduces O (valT1 h r e/(e*f))
      (-11520*(i+4*j)+y*(-9216*(quadN1r (putConstant g.co (m.a:ℂ)) (putConstant g.co (m.b:ℂ))
        (putConstant g.co (m.lam:ℂ)) (putConstant g.co (r.p₂ 0:ℂ))
        (putConstant g.co (r.p₂ 1:ℂ)) (putConstant g.co (r.p₂ 2:ℂ)) w 0+
        putConstant g.co ((m.a:ℂ)*(m.b:ℂ))+2*w^2))) := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  have re (z : ℝ) : realInclusion z∈O := g.co (z:ℂ)
  have ia : (realInclusion m.a)⁻¹ ∈ O := by simpa only [map_inv₀] using g.co ((m.a:ℂ)⁻¹)
  have na := (map_ne_zero (putConstant g.co)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have ct := residueT1 (g.co.specialize (m.a:ℂ)) (g.co.specialize (m.b:ℂ))
    (g.co.specialize (m.lam:ℂ)) (g.co.specialize (r.p₂ 0:ℂ)) (g.co.specialize (r.p₂ 1:ℂ))
    (g.co.specialize (r.p₂ 2:ℂ)) hw na
  unfold atT1 at ct
  rw [← map_mul (putConstant g.co) (m.a:ℂ) (m.b:ℂ)] at ct
  obtain ⟨c,err,sp⟩ := expansion (as_member g.te) mf (as_member rb) (as_member rx) g.iw (re m.a)
    (re m.b) (re m.lam) (re (r.p₂ 0)) (re (r.p₂ 1)) (re (r.p₂ 2)) (re r.K₀) mt ia
    ((map_ne_zero realInclusion).mpr m.a_ne)
  have num (n : ℕ) : Reduces O (n:K) n := ⟨(n:O),map_natCast O.subtype _,map_natCast _ _⟩
  have lead := (((num 11520).neg.mul (rb.add ((num 4).mul rx))).add (smulW1f g.te err)).add
    (rd.mul ((num 9216).neg.mul ct))
  simp only [Nat.cast_ofNat,add_zero] at lead
  have ne := mul_ne_zero g.ne nf
  rw [mul_div_cancel₀ _ ne,mul_div_cancel₀ _ ne,bendN1q,add_sub_cancel_right,
    corrN1q,add_comm 1,sub_add_cancel] at sp
  unfold valT1
  have collapse (v : K) : e^2*v/(e*f)=d*v := by
    rw [show e^2=e*f*d by rw [mul_assoc,fd,sq],mul_assoc (e*f) d,mul_div_cancel_left₀ _ ne]
  rw [sp,add_div,mul_div_cancel_left₀ _ ne,collapse]
  exact lead

end PackT
end QSR.Integration.Ord.AxisField.Lower
