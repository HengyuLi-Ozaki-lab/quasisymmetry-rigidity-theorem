import Marked0as
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Normal0as
open IsLocalRing Fast
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 50000000
set_option maxRecDepth 90000
variable {F : Type} [_root_.Field F] [Algebra ℂ F]
variable {I : IntermediateField ℂ F} {O : ValuationSubring F} {D : Derivation ℂ F F}
variable {s x y z : F} {j : ℕ} {a b c d q : ResidueField O}

theorem Clock.euler_iter (p : Clock I O s D) (x : F) (n : ℕ) :
    D^[n] (s*D x) = s*D (D^[n] x) + n*D^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have d : D (n:F)=0 := by
      simpa only [map_natCast] using D.map_algebraMap (n:ℂ)
    rw [Function.iterate_succ_apply',ih,map_add,Derivation.leibniz,Derivation.leibniz,
      p.ds,d,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,Function.iterate_succ_apply',
      Nat.cast_succ]
    ring

theorem Marked.euler (px : Marked I O D j z x a b) (p : Probe I O s D j z q) :
    Marked I O D j z (s*D x) 0 (q*b) := by
  refine ⟨mul_mem p.ms (p.closed _ px.mx),?_,p.still x px.mx (as_member px.rx),?_⟩
  · intro n lt
    rw [p.toClock.euler_iter]
    exact O.add_mem _ _ (as_member (p.still _ (p.toClock.iter px.mx n) (px.reg _ lt)))
      (O.mul_mem _ _ (natCast_mem O.toSubring n) (px.reg _ lt))
  · have hit := p.still _ (div_mem (p.toClock.iter px.mx j) p.mz) (as_member px.top)
    have id : s*D (D^[j] x/z) =
        s*D (D^[j] x)/z - (s*D z/z)*(D^[j] x/z) := by
      rw [div_eq_mul_inv,Derivation.leibniz,Derivation.leibniz_inv,
        smul_eq_mul,smul_eq_mul,smul_eq_mul]
      ring
    rw [id] at hit
    rw [p.toClock.euler_iter]
    convert (hit.add (p.rate.mul px.top)).add ((p.num j).rx.mul px.top) using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower.Normal0as
