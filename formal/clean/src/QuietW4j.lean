import JointCases156
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack Transport4c
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 160000000
set_option maxRecDepth 74000
namespace Spectrum4j
variable {O : ValuationSubring K} {M : IntermediateField ℂ K} {r t x y z A E Y a b : K}
variable {q n m : ℤ}

def hop (r : K) (n : ℤ) (x : K) : K := r*δ x-(n:K)*x

theorem hop_add (r : K) (n : ℤ) (x y : K) :
    hop r n (x+y) = hop r n x + hop r n y := by
  unfold hop
  rw [map_add]
  ring

theorem hop_sub (r : K) (n : ℤ) (x y : K) :
    hop r n (x-y) = hop r n x - hop r n y := by
  unfold hop
  rw [map_sub]
  ring

theorem hop_mul (r : K) (n m : ℤ) (x y : K) :
    hop r (n+m) (x*y) = hop r n x*y + x*hop r m y := by
  unfold hop
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,Int.cast_add]
  ring

theorem hop_comm (r : K) (n m : ℤ) (x : K) :
    hop r n (hop r m x) = hop r m (hop r n x) := by
  unfold hop
  simp only [map_sub,Derivation.leibniz,Derivation.map_intCast,smul_eq_mul]
  ring

theorem hop_mem (c : Clock O M r) (n : ℤ) (mx : x ∈ M) :
    hop r n x ∈ M :=
  sub_mem (mul_mem c.mr (c.closed _ mx)) (mul_mem (intCast_mem _ n) mx)

theorem hop_tiny (c : Clock O M r) (n : ℤ) (mx : x ∈ M) (p : Tiny134 O t x) :
    Tiny134 O t (hop r n x) := (c.small _ mx t p).sub (p.num n)

inductive Quiet (O : ValuationSubring K) (M : IntermediateField ℂ K)
    (r t : K) (q : ℤ) : K → Prop
| small {x} (mx : x ∈ M) (p : Tiny134 O t x) : Quiet O M r t q x
| step {x} (mx : x ∈ M) {n : ℤ} (b : n < q) (p : Quiet O M r t q (hop r n x)) :
    Quiet O M r t q x

theorem Quiet.mem (a : Quiet O M r t q x) : x ∈ M := by
  cases a with
  | small mx _ => exact mx
  | step mx _ _ => exact mx

theorem Quiet.shift (p : Quiet O M r t q x) (c : Clock O M r) (n : ℤ) :
    Quiet O M r t q (hop r n x) := by
  induction p with
  | small mx a => exact .small (hop_mem c n mx) (hop_tiny c n mx a)
  | step mx b _ ih => exact .step (hop_mem c n mx) b (by rw [hop_comm]; exact ih)

theorem Quiet.add (p : Quiet O M r t q x) (c : Clock O M r)
    (a : Quiet O M r t q y) : Quiet O M r t q (x+y) := by
  induction p generalizing y with
  | @small x mx hx =>
    induction a generalizing x with
    | small my hy => exact .small (add_mem mx my) (hx.add hy)
    | @step y my n b _ ih =>
      apply Quiet.step (add_mem mx my) b
      rw [hop_add]
      exact ih (hop_mem c n mx) (hop_tiny c n mx hx)
  | @step x mx n b _ ih =>
    apply Quiet.step (add_mem mx a.mem) b
    rw [hop_add]
    exact ih (a.shift c n)

theorem Quiet.tiny (p : Quiet O M r t q x) (c : Clock O M r)
    (bound : q ≤ m) (rate : Tiny134 O t (hop r m x)) : Tiny134 O t x := by
  induction p with
  | small _ a => exact a
  | @step x mx n b _ ih =>
    have h := ih (by rw [hop_comm];exact hop_tiny c n (hop_mem c m mx) rate)
    apply Tiny134.unit138 c.co (m-n) (by omega)
    rw [show ((m-n:ℤ):K)*x=hop r n x-hop r m x by unfold hop;rw [Int.cast_sub];ring]
    exact h.sub rate

end Spectrum4j
end QSR.Integration.Ord.AxisField.Lower

