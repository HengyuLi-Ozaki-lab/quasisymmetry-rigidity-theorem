import Core0an
import Final0ai
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Finite0an
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ Spectrum0x
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 50000000
set_option maxRecDepth 90000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {κ f y π : ResidueField O}
open Cone0ag Fiber0ah
variable {i e : K} {ι ξ d : ResidueField O}

theorem shifted (rot : Rotation h i) :
    Z₀ h=ShearGd.Z h i*(mass h-i*realInclusion m.a) := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  unfold Z₀ K₀ U₀ ShearGd.Z ShearGd.A mass
  field_simp
  linear_combination (realInclusion m.a)^2*rot.sq

theorem shifted_rate (rot : Rotation h i) :
    δ (P h)=q68 h*δ (U₀ h)+
      (δ (ShearGd.Z h i)*(mass h-i*realInclusion m.a)+ShearGd.Z h i*δ (mass h)) := by
  have da : δ (realInclusion m.a)=0 := Derivation.map_algebraMap δ (m.a:ℂ)
  rw [P,shifted rot,map_add,Derivation.leibniz,qzero,Derivation.leibniz δ (ShearGd.Z h i),
    map_sub,Derivation.leibniz δ i,rot.di,da]
  simp only [smul_eq_mul]
  ring

theorem shifted_mem (g : Flow h O f y) (ri : Reduces O i ι) (rot : Rotation h i)
    (eq : y+ι*label g.co m.a=0) (ip : Reduces O (P h) π) :
    ShearGd.Z h i∈O := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  have ny := (small_rates g ip).1
  have nz : y-ι*label g.co m.a≠0 := by
    rw [show y-ι*label g.co m.a=2*y by linear_combination -eq]
    exact mul_ne_zero two_ne_zero ny
  have y0 : Reduces O (mass h-i*realInclusion m.a) (y-ι*label g.co m.a) :=
    g.my.sub (ri.mul (g.co.specialize _))
  have z := (Z_iff g.co (as_member g.hk)).mp (as_member ip)
  rw [shifted rot] at z
  have m0 := O.toSubring.mul_mem z (as_member (y0.inv nz))
  rwa [mul_inv_cancel_right₀ (y0.nonzero nz)] at m0

theorem q_controls (g : Flow h O f y) (ri : Reduces O i ι) (rot : Rotation h i)
    (ip : Reduces O (P h) π) (iz : ShearGd.Z h i∈O) (iq : Q h i∈O) :
    δ (P h)∈O := by
  have a : realInclusion m.a∈O := g.co _
  have c := c_mem h g.co
  have dy := as_member (small_rates g ip).2.2
  have dz : δ (ShearGd.Z h i)∈O := by
    have t : (2:K)∈O := by simpa only [map_ofNat] using g.co (2:ℂ)
    rw [rot.der]
    exact O.toSubring.sub_mem (O.toSubring.sub_mem (O.toSubring.neg_mem (O.pow_mem iz 2)) c)
      (O.toSubring.mul_mem (O.toSubring.mul_mem t a) iq)
  rw [shifted_rate rot]
  exact O.toSubring.add_mem (O.toSubring.mul_mem c (as_member g.df))
    (O.toSubring.add_mem (O.toSubring.mul_mem dz (O.toSubring.sub_mem (as_member g.my)
      (O.toSubring.mul_mem (as_member ri) a))) (O.toSubring.mul_mem iz dy))

theorem quietQ {n : ℕ} {α : Fin n → K}
    (gen : intrinsic h=IntermediateField.adjoin ℂ (Set.range α))
    (rank : Algebra.trdeg ℂ (intrinsic h)≤1)
    (r : Remaining) (rows : FieldRows h r)
    (g : Locus h O e i ι ξ 1 d 0) (spec : d=1 ∨ ξ=0)
    (nz : -ξ+2*label g.co m.a*ι≠0) : Q h i∈O := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  by_contra bad
  obtain ⟨D,dq,hi⟩ := g.high (n:=0) (by rwa [pow_zero,div_one])
  obtain ⟨u,hu,eq⟩ := g.strict_pole gen rank g.mq bad dq
  have n1 : ((u+1:ℚ):ResidueField O) ≠ 0 := Rat.cast_ne_zero.mpr (by linarith)
  have n2 : ((u+2:ℚ):ResidueField O) ≠ 0 := Rat.cast_ne_zero.mpr (by linarith)
  push_cast at n1 n2
  subst D
  have p := hi.constraintsA r rows (g.faint (.inl rfl))
  unfold values at p
  exact high_quiet g.na g.ni spec nz (Rat.cast_ne_zero.mpr hu.ne') n1 n2 p

end QSR.Integration.Ord.AxisField.Lower.Finite0an
