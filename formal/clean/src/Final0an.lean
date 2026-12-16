import Inputs0an
import Algebra0an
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
open Double0aj (Z₂ N)
open Cone0ag Fiber0ah
variable {s t i : K} {ι : ResidueField O} {β : ℚ}

theorem Sample.small (q : Sample h O s i ι β) (r : Remaining) (rows : FieldRows h r) :
    Reduces O (X h-W h) 0 := by
  letI : CharZero (ResidueField O) := q.co.characteristic
  have hp : Reduces O (Double0aj.P h i) 0 := by
    by_contra bad
    obtain ⟨T,α,g⟩ := q.high bad
    have tab := g.table r
    have ni : ι≠0 := by
      intro z;have eq := q.sqi;rw [z] at eq;norm_num at eq
    have na : label g.co m.a ≠ 0 :=
      (map_ne_zero (putConstant g.co)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
    have x := observeA r rows q.toRotation tab q.ri
    have y := observeB r rows q.toRotation tab q.ri
    exact obstruct _ _ _ _ _ _ _ _ _ _ g.no na ni x y
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using q.co.specialize (2:ℂ)
  have v := (hp.add q.zz).div two (by norm_num)
  rw [zero_add,zero_div] at v
  convert v using 1
  unfold Double0aj.P Z₂ ShearGd.Z
  ring

theorem center_of_pole (r : Remaining) (rows : FieldRows h r)
    (closed : intrinsic h=L h 3) (rank : Algebra.trdeg ℂ (intrinsic h)≤1)
    (co : ConstantsIn O) (ik : k h∈O) (ip : P h∈O) (iu : δ (U₀ h)∈O)
    (out : δ (P h)∉O) :
    Reduces O (k h) 0 ∧ Reduces O (X h-W h) 0 ∧
      Reduces O (δ (mass h)-P h) 0 ∧ Reduces O (U₀ h*δ (P h)) 0 ∧
      ¬ Reduces O (mass h) 0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  obtain ⟨κ,k0⟩ : ∃ κ, Reduces O (k h) κ := ⟨_,Reduces.self (⟨_,ik⟩:O)⟩
  by_cases nk : κ≠0
  · exact (out (unit_rates r rows closed rank co k0 nk ip).2).elim
  rw [not_ne_iff.mp nk] at k0
  obtain ⟨_,gen⟩ := generator h closed
  have iy := mass_mem_of_regular co ik ip
  obtain ⟨f,r0⟩ : ∃ f, Reduces O (δ (U₀ h)) f := ⟨_,Reduces.self (⟨_,iu⟩:O)⟩
  obtain ⟨y,y0⟩ : ∃ y, Reduces O (mass h) y := ⟨_,Reduces.self (⟨_,iy⟩:O)⟩
  obtain ⟨π,p0⟩ : ∃ π, Reduces O (P h) π := ⟨_,Reduces.self (⟨_,ip⟩:O)⟩
  have g := Cone0ag.of_regular gen rank co k0 r0 y0
  obtain ⟨eq,nf,rg⟩ := resonance gen rank r rows g p0 out
  obtain ⟨i,ι,rot,ri,ys⟩ := root (h:=h) (m:=m) g.co (x:=y) (mass_identity r rows g)
  have iz := shifted_mem g ri rot ys p0
  obtain ⟨e,loc⟩ := unit_clock g nf rot ri (show y+ι*label g.co m.a=0*f by rw [ys,zero_mul])
  have z0 : -f=2*ι*label loc.co m.a := by
    change -f=2*ι*label g.co m.a
    linear_combination -eq-2*ys
  obtain ⟨β,q⟩ := sample_of_locus gen rank loc z0 iz
    (fun iq => out (q_controls g ri rot p0 iz iq))
  have rates := small_rates g p0
  exact ⟨k0,q.small r rows,by simpa only [sub_self] using rg.sub p0,rates.2.1,
    fun sm => rates.1 (y0.unique sm)⟩

theorem product_regular (r : Remaining) (rows : FieldRows h r)
    (closed : intrinsic h=L h 3) (rank : Algebra.trdeg ℂ (intrinsic h)≤1)
    (co : ConstantsIn O) (ik : k h∈O) (ip : P h∈O) (iu : δ (U₀ h)∈O) :
    (δ (U₀ h)-2*mass h)*δ (P h)∈O := by
  have two : (2:K)∈O := by simpa only [map_ofNat] using co (2:ℂ)
  by_cases dp : δ (P h)∈O
  · exact O.toSubring.mul_mem (O.toSubring.sub_mem iu (O.toSubring.mul_mem two
      (mass_mem_of_regular co ik ip))) dp
  obtain ⟨_,rw0,_,up,_⟩ := center_of_pole r rows closed rank co ik ip iu dp
  have reg := O.toSubring.mul_mem (O.toSubring.mul_mem two (as_member rw0)) (as_member up)
  convert reg using 1
  rw [du]
  unfold U₀ mass
  ring

end QSR.Integration.Ord.AxisField.Lower.Finite0an
