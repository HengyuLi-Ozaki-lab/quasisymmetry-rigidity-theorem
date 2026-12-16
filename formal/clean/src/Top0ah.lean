import Expose0ah
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Fiber0ah
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT FaceZ Triple0ac ShearGd Cone0ag
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 840000000
set_option maxRecDepth 170000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {e i s t : K} {ν : ℚ} {ι : ResidueField O}
variable {J d v C D : ResidueField O}

noncomputable def nilp : Weight := fun _ => 0
noncomputable def topMark (a b : ℤ) (m : PackT.Data) : Bool :=
  admitData (kp 0) ep nilp a b 0 m
noncomputable def topProject (a b : ℤ) (m : PackT.Data) : PackT.Data :=
  result deck (.lit 0) (kp 0) ep nilp a b 0 m
noncomputable def head (a b : ℤ) (m : ShearGd.Dual) :=
  (topProject a b m.re).plus ((PackT.Data.atom 17).mul (topProject a b m.im))

abbrev Wide (O : ValuationSubring K) (k e : K) (σ : ℕ → K) (ρ : ℕ → ResidueField O) :=
  Lens O k e e (kp 0) ep nilp σ ρ deck (.lit 0)

theorem Strip.top (g : Strip h O e i 1 0 ι 0 0 J d v C D) (r : Remaining) :
    Wide O (k h) e (mask (shifted h r i)) (values g r) := by
  let ρ := values g r
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have nz : basis ρ≠0 :=
    mul_ne_zero one_ne_zero ((map_ne_zero (putConstant g.co)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne))
  have m0 (j : ℕ) (hj : j<62) :
      Image O ρ (k h^kp 0 j*e^ep j*e^nilp j*mask (shifted h r i) j) (deck j) := by
    simpa only [one_zpow,nilp,zpow_zero] using g.lift r (by intro h;contradiction) j hj
  have fr : Frame O (k h) e e (kp 0) ep nilp (mask (shifted h r i)) := by
    refine ⟨g.co,g.hk,g.te,g.te,nk,g.ne,g.ne,basis_ne h r,?_,?_⟩
    · change (k h^((-1:ℤ)+0)*e^((0:ℤ)+0)*e^((0:ℤ)+0)*(k h*realInclusion m.a))⁻¹∈O
      rw [add_zero,add_zero,zpow_neg_one,zpow_zero,mul_one,mul_one,inv_mul_cancel_left₀ nk]
      simpa only [map_inv₀] using g.co ((m.a:ℂ)⁻¹)
    intro j hj
    obtain ⟨u,hu,_⟩ := m0 j hj
    exact as_member hu
  exact ⟨fr,nz,Image.zero g.bk,m0⟩

theorem routeWide {k : K} {σ : ℕ → K} {ρ : ℕ → ResidueField O}
    {m : ShearGd.Dual} {a b : ℤ}
    (g : Wide O k e σ ρ) (ri : Reduces O i (ρ 17)) (val : Dual.Valid σ i 0 m)
    (re : topMark a b m.re=true) (im : topMark a b m.im=true)
    (p : Term55) (test : zeroCheck ((runCode p).plus (head a b m).neg)=true) :
    Cone0ag.eval ρ p=0 := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  obtain ⟨u,v,hu,hv,eq⟩ := val
  have z1 := g.run hu re
  have z2 := g.run hv im
  have si : Image O ρ i (.atom 17) := ⟨_,ri,Correct.atom _ _⟩
  have total : Image O ρ 0 (head a b m) := by
    convert z1.add (si.mul z2) using 1
    calc
      (0:K) = (k^a*e^b*e^(0:ℤ))*0 := (mul_zero _).symm
      _ = _ := by rw [eq];ring
  exact total.zeroTest g.nzρ (eval_spec _ g.nzρ p) test

end QSR.Integration.Ord.AxisField.Lower.Fiber0ah
