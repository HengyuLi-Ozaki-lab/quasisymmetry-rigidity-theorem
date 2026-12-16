import SourceBH
import CheckPBE
import CheckHBE
import CheckGBE
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.OriginAS
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa OriginAG
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 185000
attribute [local instance] czW1f
namespace ExactBH
open CornerBF ZeroBE
variable {O : ValuationSubring K} {ρ θ : K} {σ τ : ℕ → K}


variable {p : Form65}
theorem Coupled.reflect (a : Coupled O ρ θ σ τ) :
    Frame O σ dblBB 9 1 ρ := by
  refine ⟨a.close.nr,one_ne_zero,O.one_mem,a.close.sr,a.close.sq,?_⟩
  intro i hi
  rw [one_pow,one_mul,dblBB,Nat.mul_comm,pow_mul,←div_pow]
  exact O.pow_mem (a.close.first.val i hi) _

theorem findConstant (co : ConstantsIn O) (a : Frame O σ dblBB 9 1 ρ) (z : ℤ)
    (test : check dblBB 9 0 0 (subHW1j p (.lit z))=true) :
    Reduces O (p.eval σ) (z:ResidueField O) := by
  have l := a.sound test
  unfold Tiny134 at l
  rw [pow_zero,pow_zero,one_mul,div_one,subHW1j_eval,lit_evalHW1j] at l
  have k : Reduces O (z:K) (z:ResidueField O) := by
    simpa only [map_intCast] using co.specialize (z:ℂ)
  simpa only [sub_add_cancel,zero_add] using l.add k

theorem Source.fixed (s : Source O ρ θ σ τ) (z : ℤ) (nz : z≠0)
    (test : check dblBB 9 0 0 (subHW1j p (.lit z))=true) :
    Common O θ (p.eval σ) (p.eval τ) := by
  letI : CharZero (ResidueField O) := s.co.characteristic
  exact ⟨s.toCoupled.bound _,_,findConstant s.co s.toCoupled.reflect z test,
    findConstant s.co s.toCoupled.frame z test, Int.cast_ne_zero.mpr nz⟩

theorem Source.numeral (s : Source O ρ θ σ τ) (n : ℕ) (z : n≠0) :
    Common O θ ((Form65.lit n).eval σ) ((Form65.lit n).eval τ) := by
  rw [lit_evalHW1j,lit_evalHW1j,Int.cast_natCast]
  exact Common.lit O θ s.co n z


theorem Source.facPpair (s : Source O ρ θ σ τ) : Common O θ (facP.eval σ/ρ^2) (facP.eval τ/ρ^2) := by
  rw [factorP_val,factorP_val,←div_mul_eq_mul_div,←div_mul_eq_mul_div]
  have e : Common O θ (8:K) (8:K) := Common.lit O θ s.co 8 (by decide)
  exact s.amp.mul (((e.mul (s.i.pow 2)).mul (s.a.pow 2)).mul (s.t.pow 2))

theorem Source.readP (s : Source O ρ θ σ τ) :
    Matched O θ (ρ^9) (tapeP.exact.eval σ) (tapeP.exact.eval τ) :=
  s.response verifyP (s.initial s.phg.p (n:=1) okRawP) s.facPpair

theorem Source.adjustP (s : Source O ρ θ σ τ) :
    Matched O θ (ρ^9) (ZeroBE.adjP.eval σ) (ZeroBE.adjP.eval τ) := by
  have ok : exactBF (mapForm aux ZeroBE.adjP)=true := by decide +kernel
  obtain ⟨ω,hω,i,_⟩ := s.image
  have z := exact_eval i ok
  rw [evalMap] at z
  change ZeroBE.adjP.eval (pointAt ω)=0 at z
  rw [adjP_zero s.phg.sh,hω,z]
  exact Matched.zero _ _ _

theorem Source.facHpair (s : Source O ρ θ σ τ) : Common O θ (facH.eval σ/ρ^2) (facH.eval τ/ρ^2) := by
  rw [factorH_val,factorH_val,←div_mul_eq_mul_div,←div_mul_eq_mul_div]
  have e : Common O θ (24:K) (24:K) := Common.lit O θ s.co 24 (by decide)
  exact s.amp.mul (((e.mul (s.i.pow 1)).mul (s.a.pow 3)).mul (s.t.pow 2))

theorem Source.readH (s : Source O ρ θ σ τ) :
    Matched O θ (ρ^9) (tapeH.exact.eval σ) (tapeH.exact.eval τ) :=
  s.response verifyH (s.initial s.phg.h (n:=12) okRawH) s.facHpair

theorem Source.adjustH (s : Source O ρ θ σ τ) :
    Matched O θ (ρ^9) (ZeroBE.adjH.eval σ) (ZeroBE.adjH.eval τ) := by
  have ok : exactBF (mapForm aux ZeroBE.adjH)=true := by decide +kernel
  obtain ⟨ω,hω,i,_⟩ := s.image
  have z := exact_eval i ok
  rw [evalMap] at z
  change ZeroBE.adjH.eval (pointAt ω)=0 at z
  rw [adjH_zero s.phg.sh,hω,z]
  exact Matched.zero _ _ _

theorem Source.facGpair (s : Source O ρ θ σ τ) : Common O θ (facG.eval σ/ρ^2) (facG.eval τ/ρ^2) := by
  rw [factorG_val,factorG_val,←div_mul_eq_mul_div,←div_mul_eq_mul_div]
  have e : Common O θ (16:K) (16:K) := Common.lit O θ s.co 16 (by decide)
  exact s.amp.mul (((e.mul (s.i.pow 2)).mul (s.a.pow 4)).mul (s.t.pow 2))

theorem Source.readG (s : Source O ρ θ σ τ) :
    Matched O θ (ρ^9) (tapeG.exact.eval σ) (tapeG.exact.eval τ) :=
  s.response verifyG (s.initial s.phg.g (n:=4) okRawG) s.facGpair

theorem Source.adjustG (s : Source O ρ θ σ τ) :
    Matched O θ (ρ^9) (ZeroBE.adjG.eval σ) (ZeroBE.adjG.eval τ) := by
  have ok : exactBF (mapForm aux ZeroBE.adjG)=true := by decide +kernel
  obtain ⟨ω,hω,i,_⟩ := s.image
  have z := exact_eval i ok
  rw [evalMap] at z
  change ZeroBE.adjG.eval (pointAt ω)=0 at z
  rw [adjG_zero s.phg.sh,hω,z]
  exact Matched.zero _ _ _

end ExactBH
end QSR.Integration.Ord.AxisField.Lower.OriginAS
