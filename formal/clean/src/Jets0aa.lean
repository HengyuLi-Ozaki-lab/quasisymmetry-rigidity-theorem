import Labels0aa
import Rate0y
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Strong0aa
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 30000000
set_option maxRecDepth 90000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {e : K} {σ : ℕ → K}
open Bound0y

def bend (h : Ready u m) := k h^2 + 4*X h^2
def corr (h : Ready u m) := δ (X h) - X h^2
def dx2 (h : Ready u m) (e : K) := e*(δ (δ (X h))-2*X h^3)
def dx3 (h : Ready u m) (e : K) := e^2*(δ (δ (δ (X h)))-6*X h^4)
def dx4 (h : Ready u m) (e : K) := e^3*(δ (δ (δ (δ (X h))))-24*X h^5)

theorem step (g : MovingW0j h O e 1) {c v : ResidueField O}
    (rc : Reduces O (corr h) c) (n b : ℕ) {z : K} (mz : z∈intrinsic h)
    (rz : Reduces O (e^n*(z-b*X h^(n+2))) v) :
    Reduces O (e^(n+1)*(δ z-(b:K)*((n:K)+2)*X h^(n+3)))
      ((n:ResidueField O)*v+(b:ResidueField O)*(n+2)*c) := by
  have lg : Reduces O (e*δ (e^n)/e^n) (-(n:ResidueField O)) := by
    convert (num O n).mul g.de using 1
    · cases n with
      | zero =>
        have a : δ (1:K)=0 := by simpa only [map_one] using δ.map_algebraMap (1:ℂ)
        rw [pow_zero,a,Nat.cast_zero,zero_mul,mul_zero,zero_div]
      | succ n =>
        rw [Derivation.leibniz_pow,nsmul_eq_mul,smul_eq_mul,Nat.succ_sub_one,pow_succ]
        have ne := g.ne
        field_simp
        ring
    · ring
  have mm : z-b*X h^(n+2) ∈ intrinsic h :=
    sub_mem mz (mul_mem (natCast_mem (intrinsic h) b) (pow_mem (x_mem h) _))
  have j := jetW1i h g.still (pow_mem g.me n) (pow_ne_zero n g.ne) mm lg rz
  have db : δ (b:K) = 0 := by simpa only [map_natCast] using δ.map_algebraMap (b:ℂ)
  have val := j.add (((num O b).mul (num O (n+2))).mul rc)
  simp only [Nat.cast_add,Nat.cast_ofNat] at val
  convert val using 1
  rw [map_sub,Derivation.leibniz,smul_eq_mul,smul_eq_mul,db,mul_zero,add_zero,
      Derivation.leibniz_pow,nsmul_eq_mul,smul_eq_mul,Nat.cast_add,Nat.cast_ofNat,
      show n+2-1=n+1 by omega,← pow_succ]
  unfold corr
  have ey : e^(n+1)*X h^(n+1)=1 := by rw [← mul_pow,g.one,one_pow]
  rw [show n+3=n+1+2 by omega,pow_add (X h) (n+1) 2]
  linear_combination b*((n:K)+2)*(δ (X h)-X h^2)*ey

theorem jets (g : MovingW0j h O e 1)
    {c : ResidueField O} (rc : Reduces O (corr h) c) :
    Reduces O (dx2 h e) (2*c) ∧ Reduces O (dx3 h e) (8*c) ∧ Reduces O (dx4 h e) (40*c) := by
  have m1 := intrinsic_stable h _ (x_mem h)
  have m2 := intrinsic_stable h _ m1
  have m3 := intrinsic_stable h _ m2
  have r2 : Reduces O (dx2 h e) (2*c) := by
    have u := step (v:=c) g rc 0 1 m1 (by simpa only [pow_zero,Nat.cast_one,one_mul,corr] using rc)
    norm_num at u
    exact u
  have r3 : Reduces O (dx3 h e) (8*c) := by
    have u := step (v:=2*c) g rc 1 2 m2 (by simpa only [pow_one,Nat.cast_ofNat,dx2] using r2)
    norm_num at u
    convert u using 1
    ring
  refine ⟨r2,r3,?_⟩
  have u := step (v:=8*c) g rc 2 6 m3 (by simpa only [Nat.cast_ofNat,dx3] using r3)
  norm_num at u
  convert u using 1
  ring

theorem leading (g : MovingW0j h O (X h)⁻¹ 1) (gn : GainsN1s h O) :
    ∃ c, Reduces O (corr h) c ∧ Reduces O (bend h) (-4*c) := by
  have nx : X h≠0 := by intro u;have d := g.one;rw [u,mul_zero] at d;exact zero_ne_one d
  have c : corr h∈O := by
    convert gn.2.2.1 using 1
    unfold corr corrN1q
    field_simp
  have b : bend h∈O := by
    convert gn.2.1 using 1
    unfold bend bendN1q
    field_simp
  obtain ⟨i,rc⟩ : ∃ i, Reduces O (corr h) i := ⟨_,Reduces.self (⟨_,c⟩:O)⟩
  obtain ⟨j,rb⟩ : ∃ j, Reduces O (bend h) j := ⟨_,Reduces.self (⟨_,b⟩:O)⟩
  have dk : (X h)⁻¹ * δ (k h)=k h := by
    have nk := inc_ne (curvature_nonzero h)
    have z := g.one
    change (X h)⁻¹ * (δ (k h)/k h)=1 at z
    rw [← mul_div_assoc] at z
    exact (div_eq_one_iff_eq nk).mp z
  have db : (X h)⁻¹ * δ (bend h)=2*bend h+8*corr h := by
    have d4 : δ (4:K)=0 := by simpa only [map_ofNat] using δ.map_algebraMap (4:ℂ)
    unfold bend corr
    simp only [map_add,Derivation.leibniz,d4,Derivation.leibniz_pow,nsmul_eq_mul,smul_eq_mul,
      Nat.cast_ofNat,show 2-1=1 by decide,pow_one]
    linear_combination 2*k h*dk+8*δ (X h)*g.one
  have mb : bend h∈intrinsic h := add_mem (pow_mem (intrinsic_jets h 0).1 2)
    (mul_mem (natCast_mem (intrinsic h) 4) (pow_mem (x_mem h) 2))
  have z := g.still _ mb b
  rw [db] at z
  have red := ((num O 2).mul rb).add ((num O 8).mul rc)
  simp only [Nat.cast_ofNat] at red
  have eq := red.unique z
  letI : CharZero (ResidueField O) := g.co.characteristic
  refine ⟨i,rc,?_⟩
  rw [show -4*i=j by linear_combination -eq/2]
  exact rb
end QSR.Integration.Ord.AxisField.Lower.Strong0aa
