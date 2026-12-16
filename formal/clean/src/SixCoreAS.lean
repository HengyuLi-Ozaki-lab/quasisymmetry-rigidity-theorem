import SixPAS
import SixHAS
import SixGAS
import SixBAS
import SixCAS
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f

open OriginAG
set_option maxHeartbeats 4200000000
set_option maxRecDepth 195000

variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η R : K}
variable {σ : ℕ → K}

structure DeepMotion (h : Ready u m) (O : ValuationSubring K) (η : K) (σ : ℕ → K) : Prop where
  old : Motion h O η σ
  drive : ∀ j, j<15 → η*δ (σ j)=(speed j).eval σ

structure DeepBounds (O : ValuationSubring K) (R : K) (σ : ℕ → K) : Prop where
  p : Tiny134 O (σ 9*R^3) ((mapForm substJet deepRawP).eval σ)
  h : Tiny134 O (σ 9*R^3) ((mapForm substJet deepRawH).eval σ)
  g : Tiny134 O (σ 9*R^3) ((mapForm substJet deepRawG).eval σ)
  gapP : Tiny134 O (R^3) (block.eval σ * adjP.eval σ)
  gapH : Tiny134 O (R^3) (block.eval σ * adjH.eval σ)
  gapG : Tiny134 O (R^3) (block.eval σ * adjG.eval σ)

theorem unscale6 (c : Stage O R σ) {y f z : K} {b : ResidueField O}
    (p : Tiny134 O (σ 9*R^3) (2*(f*y))) (fac : f=σ 9*z)
    (r : Reduces O z b) (nz : b≠0) : Tiny134 O (R^3) y := by
  have t := cancelNat c.co 2 (x:=f*y) (η:=σ 9*R^3) (by simpa only [Nat.cast_ofNat] using p)
  rw [fac,mul_assoc] at t
  unfold Tiny134 at t
  rw [mul_div_mul_left _ _ c.nz] at t
  exact Tiny134.cancel t r nz


theorem sixPullP (c : Stage O R σ) (b : DeepBounds O R σ) :
    Tiny134 O (R^3) (sum6P.eval σ) := by
  letI : CharZero (ResidueField O) := c.co.characteristic
  have v := c.frame.sound testSixP
  rw [pow_one,pow_succ,mul_comm (R^3),←mul_assoc,div_mul_cancel₀ _ c.frame.nr,
    cutP,subHW1j_eval,mul_evalHW1j,lit_evalHW1j,Int.cast_ofNat,
    mul_evalHW1j] at v
  have t := b.p.sub v
  rw [sub_sub_cancel] at t
  obtain ⟨_,ri,ni⟩ := c.i
  obtain ⟨_,ra,na⟩ := c.a
  obtain ⟨_,rt,nt⟩ := c.t
  have fac : factorP.eval σ=σ 9*((4:K)*σ 0^2*σ 2^2*σ 14^2) := by
    simp only [factorP,mul_evalHW1j,powHW1j_eval,lit_evalHW1j,atom_evalHW1j,Int.cast_ofNat]
    ring
  have out := unscale6 c t fac ((((CubicI.num O 4).mul (ri.pow 2)).mul (ra.pow 2)).mul (rt.pow 2))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ni))
      (pow_ne_zero _ na)) (pow_ne_zero _ nt))
  rw [combo6P,add_evalHW1j,mul_evalHW1j] at out
  simpa only [add_sub_cancel_right] using out.sub b.gapP

theorem sixPullH (c : Stage O R σ) (b : DeepBounds O R σ) :
    Tiny134 O (R^3) (sum6H.eval σ) := by
  letI : CharZero (ResidueField O) := c.co.characteristic
  have v := c.frame.sound testSixH
  rw [pow_one,pow_succ,mul_comm (R^3),←mul_assoc,div_mul_cancel₀ _ c.frame.nr,
    cutH,subHW1j_eval,mul_evalHW1j,lit_evalHW1j,Int.cast_ofNat,
    mul_evalHW1j] at v
  have t := b.h.sub v
  rw [sub_sub_cancel] at t
  obtain ⟨_,ri,ni⟩ := c.i
  obtain ⟨_,ra,na⟩ := c.a
  obtain ⟨_,rt,nt⟩ := c.t
  have fac : factorH.eval σ=σ 9*((12:K)*σ 0^1*σ 2^3*σ 14^2) := by
    simp only [factorH,mul_evalHW1j,powHW1j_eval,lit_evalHW1j,atom_evalHW1j,Int.cast_ofNat]
    ring
  have out := unscale6 c t fac ((((CubicI.num O 12).mul (ri.pow 1)).mul (ra.pow 3)).mul (rt.pow 2))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ni))
      (pow_ne_zero _ na)) (pow_ne_zero _ nt))
  rw [combo6H,add_evalHW1j,mul_evalHW1j] at out
  simpa only [add_sub_cancel_right] using out.sub b.gapH

theorem sixPullG (c : Stage O R σ) (b : DeepBounds O R σ) :
    Tiny134 O (R^3) (sum6G.eval σ) := by
  letI : CharZero (ResidueField O) := c.co.characteristic
  have v := c.frame.sound testSixG
  rw [pow_one,pow_succ,mul_comm (R^3),←mul_assoc,div_mul_cancel₀ _ c.frame.nr,
    cutG,subHW1j_eval,mul_evalHW1j,lit_evalHW1j,Int.cast_ofNat,
    mul_evalHW1j,lit_evalHW1j,Int.cast_ofNat,mul_evalHW1j] at v
  have t := (b.g.mul (show (108:K)∈O from natCast_mem O.toSubring 108)).sub v
  rw [sub_sub_cancel] at t
  obtain ⟨_,ri,ni⟩ := c.i
  obtain ⟨_,ra,na⟩ := c.a
  obtain ⟨_,rt,nt⟩ := c.t
  have fac : factorG.eval σ=σ 9*((8:K)*σ 0^2*σ 2^4*σ 14^2) := by
    simp only [factorG,mul_evalHW1j,powHW1j_eval,lit_evalHW1j,atom_evalHW1j,Int.cast_ofNat]
    ring
  have out := unscale6 c t fac ((((CubicI.num O 8).mul (ri.pow 2)).mul (ra.pow 4)).mul (rt.pow 2))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ni))
      (pow_ne_zero _ na)) (pow_ne_zero _ nt))
  rw [combo6G,add_evalHW1j,mul_evalHW1j] at out
  simpa only [add_sub_cancel_right] using out.sub b.gapG

theorem constant6 (c : Stage O R σ) {f : Form65} (z : ℤ)
    (test : check wt 9 0 0 (subHW1j f (.lit z))=true) :
    Reduces O (f.eval σ) (z:ResidueField O) := by
  have l := c.frame.sound test
  unfold Tiny134 at l
  rw [pow_zero,pow_zero,one_mul,div_one,subHW1j_eval,lit_evalHW1j] at l
  have k : Reduces O (z:K) (z:ResidueField O) := by
    simpa only [map_intCast] using c.co.specialize (z:ℂ)
  simpa only [sub_add_cancel,zero_add] using l.add k

theorem pivot6MP (c : Stage O R σ) :
    Reduces O (sixMP.eval σ) (-4) := by
  simpa only [Int.cast_neg,Int.cast_ofNat] using
    constant6 c (f:=sixMP) (-4) (by decide +kernel)

theorem pivot6HQ (c : Stage O R σ) :
    Reduces O (sixHQ.eval σ) (8) := by
  simpa only [Int.cast_neg,Int.cast_ofNat] using
    constant6 c (f:=sixHQ) (8) (by decide +kernel)

theorem pivot6GY (c : Stage O R σ) :
    Reduces O (sixGY.eval σ) (288) := by
  simpa only [Int.cast_neg,Int.cast_ofNat] using
    constant6 c (f:=sixGY) (288) (by decide +kernel)

theorem dm6 (q : DeepMotion h O η σ) (g : Tangent69 h O η)
    (p : Tiny134 O R (cutM.eval σ)) :
    Tiny134 O R (cutD.eval σ) := by
  have ok : goodAS sixmSol=true := by decide +kernel
  rw [cutM,subHW1j_eval,atom_evalHW1j] at p
  have d := p.rate g one_ne_zero (show Reduces O (η/η) 1 from by rw[div_self g.ne];exact Reduces.one O)
    (sub_mem q.old.ih (prefixMem q.old.inside ok))
  rw [map_sub,mul_sub,q.old.dh,diff_specAS q.drive _ ok] at d
  rw [cutD,subHW1j_eval,atom_evalHW1j]
  exact d

theorem dy6 (q : DeepMotion h O η σ) (g : Tangent69 h O η)
    (p : Tiny134 O R (cutY.eval σ)) :
    Tiny134 O R (108*σ 15-(D6 sixySol).eval σ) := by
  have ok : goodAS sixySol=true := by decide +kernel
  rw [cutY,subHW1j_eval,mul_evalHW1j,atom_evalHW1j,lit_evalHW1j,Int.cast_ofNat] at p
  have d := p.rate g one_ne_zero (show Reduces O (η/η) 1 from by rw[div_self g.ne];exact Reduces.one O)
    (sub_mem (mul_mem (ofNat_mem (intrinsic h) 108) (q.old.inside 11 (by decide))) (prefixMem q.old.inside ok))
  have n : δ (108:K)=0 := by simpa only [map_ofNat] using δ.map_algebraMap (108:ℂ)
  rw [map_sub,mul_sub,diff_specAS q.drive _ ok,Derivation.leibniz,smul_eq_mul,smul_eq_mul,n,
    mul_zero,add_zero,mul_left_comm η (108:K),q.old.drive 11 (by decide),velocitySlot11] at d
  exact d

theorem solve6 (c : Stage O R σ) (l : DeepMotion h O η σ) (g : Tangent69 h O η)
    (b : DeepBounds O R σ) :
    Tiny134 O (R^3) (cutM.eval σ) ∧ Tiny134 O (R^3) (cutY.eval σ) ∧
      Tiny134 O (R^3) (cutQ.eval σ) := by
  letI : CharZero (ResidueField O) := c.co.characteristic
  have P := sixPullP c b
  have H := sixPullH c b
  have G := sixPullG c b
  rw [sum6P,mul_evalHW1j] at P
  have cm := P.cancel (pivot6MP c) (by norm_num)
  have cd := dm6 l g cm
  simp only [sum6H,mul_evalHW1j,add_evalHW1j] at H
  have hh := H.sub ((cd.mul (member131 c.mem sixHD)).add
    (cm.mul (member131 c.mem sixHM)))
  rw [←add_assoc,add_sub_cancel_left] at hh
  have cq := hh.cancel (pivot6HQ c) (by norm_num)
  simp only [sum6G,mul_evalHW1j,add_evalHW1j] at G
  have gg := G.sub (((cd.mul (member131 c.mem sixGD)).add
    (cm.mul (member131 c.mem sixGM))).add (cq.mul (member131 c.mem sixGQ)))
  rw [←add_assoc,add_sub_cancel_left] at gg
  have cy := gg.cancel (pivot6GY c) (by norm_num)
  exact ⟨cm,cy,cq⟩

theorem project6 (c : Stage O R σ) (l : DeepMotion h O η σ) (g : Tangent69 h O η)
    (b : DeepBounds O R σ) : Tiny134 O (R^3) (sixC.eval σ) := by
  obtain ⟨cm,cy,cq⟩ := solve6 c l g b
  have yy := dy6 l g cy
  rw [cutQ,subHW1j_eval,atom_evalHW1j] at cq
  have cl := ((cq.mul (show (108:K)∈O from natCast_mem O.toSubring 108)).sub yy)
  rw [mul_sub,sub_sub_sub_cancel_left] at cl
  have cu := (((cl.mul (show (18:K)∈O from natCast_mem O.toSubring 18)).sub
    (cm.mul (member131 c.mem sixBM))).sub (cy.mul (member131 c.mem sixBY)))
  have J := c.frame.sound testSixB
  simp only [pow_zero,one_mul,cutB,subHW1j_eval,mul_evalHW1j,lit_evalHW1j,Int.cast_ofNat] at J
  have pred := cu.sub J
  rw [sub_sub_cancel] at pred
  have cb := cancelNat c.co 18 (x:=sixB.eval σ) (η:=R^3) (by simpa only [Nat.cast_ofNat] using pred)
  have ok : goodAS sixB=true := by decide +kernel
  have d := cb.rate g one_ne_zero (show Reduces O (η/η) 1 from by rw[div_self g.ne];exact Reduces.one O)
    (prefixMem l.old.inside ok)
  rw [diff_specAS l.drive _ ok] at d
  have w := (d.add (cb.mul (member131 c.mem combC))).mul
    (show (3:K)∈O from natCast_mem O.toSubring 3)
  have e := (w.sub (cm.mul (member131 c.mem sixCM))).sub (cy.mul (member131 c.mem sixCY))
  have ch := c.frame.sound testSixC
  simp only [pow_zero,one_mul,cutC,subHW1j_eval,add_evalHW1j,mul_evalHW1j,lit_evalHW1j,Int.cast_ofNat] at ch
  unfold D6 at ch
  have out := e.sub ch
  rw [sub_sub_cancel] at out
  exact out

end QSR.Integration.Ord.AxisField.Lower.OriginAS
