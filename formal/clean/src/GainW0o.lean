import SlopeN1q
import ClockN1q
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K}

variable {e : K}

theorem vanishJetsW0o (g : MovingW0j h O e 1) {v : K} (mv : v∈intrinsic h) (i : v∈O) :
    Reduces O (e*δ v) 0 ∧ Reduces O (e^2*δ (δ v)) 0 ∧ Reduces O (e^3*δ (δ (δ v))) 0 := by
  have z : Reduces O (e*δ 1/1) (-0) := by
    have d : δ (1:K)=0 := by simpa only [map_one] using δ.map_algebraMap (1:ℂ)
    rw [d,mul_zero,zero_div,neg_zero]; exact Reduces.zero O
  have rv : Reduces O (1*v) (residue O ⟨v,i⟩) := by rw [one_mul];exact Reduces.self (⟨v,i⟩:O)
  have t := jetThirdW0j g (one_mem (intrinsic h)) one_ne_zero mv z rv
  simpa only [one_mul,mul_zero,zero_mul] using t

theorem gainW0o (g : MovingW0j h O e 1) {v : K} (mv : v∈intrinsic h) {c : ResidueField O}
    (jet : Reduces O (e^2*δ (δ v)+2*(e*δ v)+2*v) c) : Reduces O v (c/2) := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using g.co.specialize (2:ℂ)
  have iv : v∈O := by
    by_contra bad
    have nv : v≠0 := by intro eq; rw [eq] at bad;exact bad O.zero_mem
    obtain ⟨a,one,_,small⟩ := pole_inverse bad
    have sg : Reduces O v⁻¹ 0 := ⟨a,eq_inv_of_mul_eq_one_left one,small⟩
    obtain ⟨y,dy⟩ : ∃ y, Reduces O (e*δ v/v) y := ⟨_,Reduces.self (⟨_,g.log _ mv⟩:O)⟩
    have pos := g.strict _ (inv_mem mv) (inv_ne_zero nv) sg _ (logInvW1jS nv dy)
    rw [neg_neg] at pos
    have unit : Reduces O (v⁻¹*v) 1 := by rw [inv_mul_cancel₀ nv];exact Reduces.one O
    obtain ⟨f,s⟩ := jet2W1i h g.still g.me g.ne (inv_mem mv) (inv_ne_zero nv) mv g.de
      (logInvW1jS nv dy) unit
    have p : Reduces O (v⁻¹*(e^2*δ (δ v)+2*(e*δ v)+2*v)) ((y+1)*(y+2)) := by
      convert (s.add (two.mul f)).add (two.mul unit) using 1 <;> ring
    have eq := p.unique (sg.mul jet)
    rw [zero_mul] at eq
    obtain ⟨q,hq,rfl⟩ := pos
    have nz : (↑((q+1)*(q+2)):ResidueField O)≠0 := Rat.cast_ne_zero.mpr (by positivity)
    push_cast at nz
    exact nz eq
  obtain ⟨p,q,_⟩ := vanishJetsW0o g mv iv
  have a := ((jet.sub (q.add (two.mul p))).div two two_ne_zero)
  rw [mul_zero,add_zero,sub_zero] at a
  convert a using 1
  ring_nf

end QSR.Integration.Ord.AxisField.Lower
