import RootW4j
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

variable {R : Subring K}

def Cleared (O : ValuationSubring K) (M : IntermediateField ℂ K)
    (r t : K) (q : ℤ) (R : Subring K) (x : K) : Prop :=
  ∀ z ∈ R, Quiet O M r t q (x*z)

theorem Regular.negligible (g : Regular O M r A E Y R)
    (rx : x∈R) (p : Tiny134 O t x) :
    Cleared O M r t q R x := by
  intro z hz
  rw [mul_comm]
  exact .small (mul_mem (g.inside _ hz) (g.inside _ rx)) (p.mul (g.bounded _ hz))

theorem Regular.advance (g : Regular O M r A E Y R)
    (c : Clock O M r) (rate : Rate R r A E n x) (lt : n < q)
    (ca : Cleared O M r t q R (x*A)) (ce : Cleared O M r t q R (x*E)) :
    Cleared O M r t q R x := by
  obtain ⟨rx,z,dz,dx⟩ := rate
  intro y ry
  have layer := g.layers _ ry
  clear ry
  have swept (v : K) (dv : Next R A E v) : Quiet O M r t q (x*v) := by
    obtain ⟨a,ha,b,hb,rfl⟩ := dv
    rw [mul_add,← mul_assoc,← mul_assoc]
    exact (ca _ ha).add c (ce _ hb)
  induction layer with
  | add _ _ i j => rw [mul_add];exact i.add c j
  | next _ d => exact swept _ d
  | @back v rv m le dv ih =>
    apply Quiet.step (g.inside _ (R.mul_mem rx rv)) (show n+m<q by omega)
    rw [hop_mul,dx,mul_assoc]
    exact (swept _ (dz.mul rv)).add c ih

theorem Regular.clear (g : Regular O M r A E Y R)
    (c : Clock O M r) {k l : ℕ} (rate : Rate R r A E n x)
    (limit : n + (l:ℤ) ≤ q)
    (ta : Tiny134 O t (x*A^k)) (te : Tiny134 O t (x*E^l)) :
    Cleared O M r t q R x := by
  have ba := g.bounded _ g.ra.1
  have be := g.bounded _ g.re.1
  induction k generalizing l n x with
  | zero =>
    rw [pow_zero,mul_one] at ta
    exact g.negligible rate.1 ta
  | succ k hk =>
    induction l generalizing n x with
    | zero =>
      rw [pow_zero,mul_one] at te
      exact g.negligible rate.1 te
    | succ l hl =>
      apply g.advance c rate (by omega)
      · apply hk (l:=l+1) (rate.mul g.ra) (by omega)
        · rwa [mul_assoc,← pow_succ']
        · rw [mul_right_comm,mul_comm _ A]
          exact te.mul ba
      · apply hl (rate.mul g.re) (by omega)
        · rw [mul_right_comm,mul_comm _ E]
          exact ta.mul be
        · rwa [mul_assoc,← pow_succ']

theorem Regular.remove (g : Regular O M r A E Y R)
    (c : Clock O M r) (cut : Drift4d.Cutoff O M r) (sa : Reduces O A 0)
    (nt : t≠0) (mt : t∈M) {l : ℕ} (rate : Rate R r A E n x)
    (limit : n + (l:ℤ) ≤ q) (te : Tiny134 O t (x*E^l)) :
    Cleared O M r t q R x := by
  obtain ⟨k,hk⟩ := cut _ (g.inside _ g.ra.1) sa _ mt nt
  apply g.clear c (k:=k) rate limit _ te
  rw [mul_comm]
  exact hk k le_rfl x (g.inside _ rate.1) (g.bounded _ rate.1) 0

end Spectrum4j
end QSR.Integration.Ord.AxisField.Lower

