import UseBI
import SolveBB
import RelativeBF
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 180000000
set_option maxRecDepth 85000
attribute [local instance] czW1f
set_option maxHeartbeats 6200000000
set_option maxRecDepth 255000
namespace CornerBF
open OriginAG
variable {Ω : Set QSR.LocalJet.V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η R ρ θ : K}
variable {σ : ℕ → K}


structure Force (O : ValuationSubring K) (R : K) (σ : ℕ → K) : Prop where
  p : Tiny134 O (σ 9*R) ((mapForm substJet deepRawP).eval σ)
  h : Tiny134 O (σ 9*R) ((mapForm substJet deepRawH).eval σ)
  g : Tiny134 O (σ 9*R) ((mapForm substJet deepRawG).eval σ)
  sh : Shear8 σ

theorem unscale {T : K} (c : Stage O (ρ^2) σ) {y f z : K} {b : ResidueField O}
    (p : Tiny134 O (σ 9*T) (2*(f*y))) (fac : f=σ 9*z)
    (r : Reduces O z b) (nz : b≠0) : Tiny134 O T y := by
  have t := cancelNat c.co 2 (x:=f*y) (η:=σ 9*T) (by simpa only [Nat.cast_ofNat] using p)
  rw [fac,mul_assoc] at t
  unfold Tiny134 at t
  rw [mul_div_mul_left _ _ c.nz] at t
  exact Tiny134.cancel t r nz



theorem pullP (c : Stage O (ρ^2) σ) (b : Force O (θ*ρ^8) σ)
    (w : Window O σ (anchorVal true σ) (σ 9/ρ^2) ρ θ) (e : Error O σ ρ θ) :
    Tiny134 O ((θ*ρ^8)) (sum8P.eval σ) := by
  letI : CharZero (ResidueField O) := c.co.characteristic
  have df := w.compare test8P
  rw [pow_one] at df
  have v := back c e w.nr anchorP df
  rw [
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
  have out := unscale c t fac ((((CubicI.num O 4).mul (ri.pow 2)).mul (ra.pow 2)).mul (rt.pow 2))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ni))
      (pow_ne_zero _ na)) (pow_ne_zero _ nt))
  rwa [combo8P,add_evalHW1j,b.sh.zP,add_zero] at out

theorem pullH (c : Stage O (ρ^2) σ) (b : Force O (θ*ρ^8) σ)
    (w : Window O σ (anchorVal true σ) (σ 9/ρ^2) ρ θ) (e : Error O σ ρ θ) :
    Tiny134 O ((θ*ρ^8)) (sum8H.eval σ) := by
  letI : CharZero (ResidueField O) := c.co.characteristic
  have df := w.compare test8H
  rw [pow_one] at df
  have v := back c e w.nr anchorH df
  rw [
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
  have out := unscale c t fac ((((CubicI.num O 12).mul (ri.pow 1)).mul (ra.pow 3)).mul (rt.pow 2))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ni))
      (pow_ne_zero _ na)) (pow_ne_zero _ nt))
  rwa [combo8H,add_evalHW1j,b.sh.zH,add_zero] at out

theorem pullG (c : Stage O (ρ^2) σ) (b : Force O (θ*ρ^8) σ)
    (w : Window O σ (anchorVal true σ) (σ 9/ρ^2) ρ θ) (e : Error O σ ρ θ) :
    Tiny134 O ((θ*ρ^8)) (sum8G.eval σ) := by
  letI : CharZero (ResidueField O) := c.co.characteristic
  have v := back c e w.nr anchorG w.compareGlocal
  rw [res8Glocal,subHW1j_eval,mul_evalHW1j,lit_evalHW1j,Int.cast_ofNat,
    mul_evalHW1j,lit_evalHW1j,Int.cast_ofNat,mul_evalHW1j] at v
  have t := (b.g.mul (show (34992:K)∈O from natCast_mem O.toSubring 34992)).sub v
  rw [sub_sub_cancel] at t
  obtain ⟨_,ri,ni⟩ := c.i
  obtain ⟨_,ra,na⟩ := c.a
  obtain ⟨_,rt,nt⟩ := c.t
  have fac : factorG.eval σ=σ 9*((8:K)*σ 0^2*σ 2^4*σ 14^2) := by
    simp only [factorG,mul_evalHW1j,powHW1j_eval,lit_evalHW1j,atom_evalHW1j,Int.cast_ofNat]
    ring
  have out := unscale c t fac ((((CubicI.num O 8).mul (ri.pow 2)).mul (ra.pow 4)).mul (rt.pow 2))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ni))
      (pow_ne_zero _ na)) (pow_ne_zero _ nt))
  rwa [combo8G,add_evalHW1j,b.sh.zG,add_zero] at out

end CornerBF
end QSR.Integration.Ord.AxisField.Lower.OriginAS
