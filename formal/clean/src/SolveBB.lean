import OctPBB
import OctHBB
import OctGBB
import ShearBB
import SixCoreAS
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f

open OriginAG
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000
variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η R : K}
variable {σ : ℕ → K}


structure OctBounds (O : ValuationSubring K) (R : K) (σ : ℕ → K) : Prop where
  p : Tiny134 O (σ 9*R^4) ((mapForm substJet deepRawP).eval σ)
  h : Tiny134 O (σ 9*R^4) ((mapForm substJet deepRawH).eval σ)
  g : Tiny134 O (σ 9*R^4) ((mapForm substJet deepRawG).eval σ)
  sh : Shear8 σ
  square : ∃ ρ, R=ρ^2 ∧ ρ≠0 ∧ Reduces O ρ 0

theorem unscale8 (c : Stage O R σ) {y f z : K} {b : ResidueField O}
    (p : Tiny134 O (σ 9*R^4) (2*(f*y))) (fac : f=σ 9*z)
    (r : Reduces O z b) (nz : b≠0) : Tiny134 O (R^4) y := by
  have t := cancelNat c.co 2 (x:=f*y) (η:=σ 9*R^4) (by simpa only [Nat.cast_ofNat] using p)
  rw [fac,mul_assoc] at t
  unfold Tiny134 at t
  rw [mul_div_mul_left _ _ c.nz] at t
  exact Tiny134.cancel t r nz



theorem octPullP (c : Stage O R σ) (b : OctBounds O R σ) :
    Tiny134 O (R^4) (sum8P.eval σ) := by
  letI : CharZero (ResidueField O) := c.co.characteristic
  have v := c.frame.sound test8P
  rw [pow_one,pow_succ,mul_comm (R^4),←mul_assoc,div_mul_cancel₀ _ c.frame.nr,
    res8P,subHW1j_eval,mul_evalHW1j,lit_evalHW1j,Int.cast_one,
    mul_evalHW1j,lit_evalHW1j,Int.cast_ofNat,mul_evalHW1j] at v
  have t := (b.p.mul O.one_mem).sub v
  rw [sub_sub_cancel] at t
  obtain ⟨_,ri,ni⟩ := c.i
  obtain ⟨_,ra,na⟩ := c.a
  obtain ⟨_,rt,nt⟩ := c.t
  have fac : factorP.eval σ=σ 9*((4:K)*σ 0^2*σ 2^2*σ 14^2) := by
    simp only [factorP,mul_evalHW1j,powHW1j_eval,lit_evalHW1j,atom_evalHW1j,Int.cast_ofNat]
    ring
  have out := unscale8 c t fac ((((CubicI.num O 4).mul (ri.pow 2)).mul (ra.pow 2)).mul (rt.pow 2))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ni))
      (pow_ne_zero _ na)) (pow_ne_zero _ nt))
  rwa [combo8P,add_evalHW1j,b.sh.zP,add_zero] at out

theorem octPullH (c : Stage O R σ) (b : OctBounds O R σ) :
    Tiny134 O (R^4) (sum8H.eval σ) := by
  letI : CharZero (ResidueField O) := c.co.characteristic
  have v := c.frame.sound test8H
  rw [pow_one,pow_succ,mul_comm (R^4),←mul_assoc,div_mul_cancel₀ _ c.frame.nr,
    res8H,subHW1j_eval,mul_evalHW1j,lit_evalHW1j,Int.cast_ofNat,
    mul_evalHW1j,lit_evalHW1j,Int.cast_ofNat,mul_evalHW1j] at v
  have t := (b.h.mul (show (6:K)∈O from natCast_mem O.toSubring 6)).sub v
  rw [sub_sub_cancel] at t
  obtain ⟨_,ri,ni⟩ := c.i
  obtain ⟨_,ra,na⟩ := c.a
  obtain ⟨_,rt,nt⟩ := c.t
  have fac : factorH.eval σ=σ 9*((12:K)*σ 0^1*σ 2^3*σ 14^2) := by
    simp only [factorH,mul_evalHW1j,powHW1j_eval,lit_evalHW1j,atom_evalHW1j,Int.cast_ofNat]
    ring
  have out := unscale8 c t fac ((((CubicI.num O 12).mul (ri.pow 1)).mul (ra.pow 3)).mul (rt.pow 2))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ni))
      (pow_ne_zero _ na)) (pow_ne_zero _ nt))
  rwa [combo8H,add_evalHW1j,b.sh.zH,add_zero] at out

theorem octPullG (c : Stage O R σ) (b : OctBounds O R σ) :
    Tiny134 O (R^4) (sum8G.eval σ) := by
  letI : CharZero (ResidueField O) := c.co.characteristic
  obtain ⟨ρ,rfl,nr,sr⟩ := b.square
  have atρ := CutBB.frame_at (squareFrame c nr sr)
  obtain ⟨z,v,eq⟩ := test8G atρ c
  have t := (b.g.mul (show (34992:K)∈O from natCast_mem O.toSubring 34992)).sub v
  rw [sub_sub_cancel] at t
  obtain ⟨_,ri,ni⟩ := c.i
  obtain ⟨_,ra,na⟩ := c.a
  obtain ⟨_,rt,nt⟩ := c.t
  have fac : factorG.eval σ=σ 9*((8:K)*σ 0^2*σ 2^4*σ 14^2) := by
    simp only [factorG,mul_evalHW1j,powHW1j_eval,lit_evalHW1j,atom_evalHW1j,Int.cast_ofNat]
    ring
  have out := unscale8 c t fac ((((CubicI.num O 8).mul (ri.pow 2)).mul (ra.pow 4)).mul (rt.pow 2))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ni))
      (pow_ne_zero _ na)) (pow_ne_zero _ nt))
  have a := eq.add out
  rwa [sub_add_cancel,combo8G,add_evalHW1j,b.sh.zG,add_zero] at a

theorem pivot8MP (c : Stage O R σ) :
    Reduces O (octMP.eval σ) (-4) := by
  simpa only [Int.cast_neg,Int.cast_ofNat] using
    constant6 c (f:=octMP) (-4) (by decide +kernel)

theorem pivot8HQ (c : Stage O R σ) :
    Reduces O (octHQ.eval σ) (24) := by
  simpa only [Int.cast_neg,Int.cast_ofNat] using
    constant6 c (f:=octHQ) (24) (by decide +kernel)

theorem pivot8GY (c : Stage O R σ) :
    Reduces O (octGY.eval σ) (2592) := by
  simpa only [Int.cast_neg,Int.cast_ofNat] using
    constant6 c (f:=octGY) (2592) (by decide +kernel)
theorem dm8 (q : DeepMotion h O η σ) (g : Tangent69 h O η)
    (p : Tiny134 O R (gap8M.eval σ)) :
    Tiny134 O R (gap8D.eval σ) := by
  have ok : goodAS octmSol=true := by decide +kernel
  rw [gap8M,subHW1j_eval,atom_evalHW1j] at p
  have d := p.rate g one_ne_zero (show Reduces O (η/η) 1 from by rw[div_self g.ne];exact Reduces.one O)
    (sub_mem q.old.ih (prefixMem q.old.inside ok))
  rw [map_sub,mul_sub,q.old.dh,diff_specAS q.drive _ ok] at d
  rw [gap8D,subHW1j_eval,atom_evalHW1j]
  exact d

theorem dy8 (q : DeepMotion h O η σ) (g : Tangent69 h O η)
    (p : Tiny134 O R (gap8Y.eval σ)) :
    Tiny134 O R (3888*σ 15-(D6 octySol).eval σ) := by
  have ok : goodAS octySol=true := by decide +kernel
  rw [gap8Y,subHW1j_eval,mul_evalHW1j,atom_evalHW1j,lit_evalHW1j,Int.cast_ofNat] at p
  have d := p.rate g one_ne_zero (show Reduces O (η/η) 1 from by rw[div_self g.ne];exact Reduces.one O)
    (sub_mem (mul_mem (ofNat_mem (intrinsic h) 3888) (q.old.inside 11 (by decide))) (prefixMem q.old.inside ok))
  have n : δ (3888:K)=0 := by simpa only [map_ofNat] using δ.map_algebraMap (3888:ℂ)
  rw [map_sub,mul_sub,diff_specAS q.drive _ ok,Derivation.leibniz,smul_eq_mul,smul_eq_mul,n,
    mul_zero,add_zero,mul_left_comm η (3888:K),q.old.drive 11 (by decide),velocitySlot11] at d
  exact d


theorem triangular8 {μ : ResidueField O} {q : K} {a b f d j k : Form65}
    (z : Tiny134 O q ((Form65.add (.mul a b) (.add (.mul f d) (.mul j k))).eval σ))
    (ha : a.eval σ∈O) (hb : Tiny134 O q (b.eval σ))
    (hf : f.eval σ∈O) (hd : Tiny134 O q (d.eval σ))
    (p : Reduces O (j.eval σ) μ) (n : μ≠0) : Tiny134 O q (k.eval σ) := by
  rw [add_evalHW1j,add_evalHW1j,mul_evalHW1j,mul_evalHW1j,mul_evalHW1j,←add_assoc] at z
  have v := z.sub ((hb.mul ha).add (hd.mul hf))
  rw [add_sub_cancel_left] at v
  exact v.cancel p n

theorem triangular8last {μ : ResidueField O} {q : K} {a b f d j k l m : Form65}
    (z : Tiny134 O q ((Form65.add (.add (.mul a b) (.mul f d))
      (.add (.mul j k) (.mul l m))).eval σ))
    (ha : a.eval σ∈O) (hb : Tiny134 O q (b.eval σ))
    (hf : f.eval σ∈O) (hd : Tiny134 O q (d.eval σ))
    (hj : j.eval σ∈O) (hk : Tiny134 O q (k.eval σ))
    (p : Reduces O (l.eval σ) μ) (n : μ≠0) : Tiny134 O q (m.eval σ) := by
  simp only [add_evalHW1j,mul_evalHW1j] at z
  have v := z.sub (((hb.mul ha).add (hd.mul hf)).add (hk.mul hj))
  rw [←add_assoc,add_sub_cancel_left] at v
  exact v.cancel p n

theorem solve8M (c : Stage O R σ) (b : OctBounds O R σ) :
    Tiny134 O (R^4) (gap8M.eval σ) := by
  letI : CharZero (ResidueField O) := c.co.characteristic
  have p := octPullP c b
  rw [sum8P,mul_evalHW1j] at p
  exact p.cancel (pivot8MP c) (by norm_num)

theorem solve8Q (c : Stage O R σ) (b : OctBounds O R σ)
    (md : Tiny134 O (R^4) (gap8D.eval σ)) (mm : Tiny134 O (R^4) (gap8M.eval σ)) :
    Tiny134 O (R^4) (gap8Q.eval σ) := by
  letI : CharZero (ResidueField O) := c.co.characteristic
  exact triangular8 (a:=octHD) (b:=gap8D) (f:=octHM) (d:=gap8M)
    (j:=octHQ) (k:=gap8Q) (octPullH c b) (member131 c.mem octHD) md
      (member131 c.mem octHM) mm (pivot8HQ c) (by norm_num)

theorem solve8Y (c : Stage O R σ) (b : OctBounds O R σ)
    (md : Tiny134 O (R^4) (gap8D.eval σ)) (mm : Tiny134 O (R^4) (gap8M.eval σ))
    (mq : Tiny134 O (R^4) (gap8Q.eval σ)) :
    Tiny134 O (R^4) (gap8Y.eval σ) := by
  letI : CharZero (ResidueField O) := c.co.characteristic
  exact triangular8last (a:=octGD) (b:=gap8D) (f:=octGM) (d:=gap8M)
    (j:=octGQ) (k:=gap8Q) (l:=octGY) (m:=gap8Y) (octPullG c b) (member131 c.mem octGD) md
      (member131 c.mem octGM) mm (member131 c.mem octGQ) mq (pivot8GY c) (by norm_num)

theorem solve8 (c : Stage O R σ) (l : DeepMotion h O η σ) (g : Tangent69 h O η)
    (b : OctBounds O R σ) :
    Tiny134 O (R^4) (gap8M.eval σ) ∧ Tiny134 O (R^4) (gap8Y.eval σ) ∧
      Tiny134 O (R^4) (gap8Q.eval σ) := by
  have cm := solve8M c b
  have cd := dm8 l g cm
  have cq := solve8Q c b cd cm
  exact ⟨cm,solve8Y c b cd cm cq,cq⟩

end QSR.Integration.Ord.AxisField.Lower.OriginAS
