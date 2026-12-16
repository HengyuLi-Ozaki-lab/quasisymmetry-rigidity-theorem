import ClockTF
import FlightTF
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 720000000
set_option maxRecDepth 200000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace CommonTF
open FaceZ





open Time0s Time0t EndW0r CommonTB

variable {E s ρ x y z v : K} {d : ResidueField O}


variable {i χ : ℂ} {r : Remaining}


noncomputable def dx0 (h : Ready u m) (i : ℂ) :=
  eps h i*X h - turn (-1/2)
noncomputable def du0 (h : Ready u m) (i χ : ℂ) :=
  eps h i*k h^2 - turn χ
noncomputable def dv0 (h : Ready u m) (i χ : ℂ) :=
  shift h i - turn (v0 i χ)

theorem Frame.center (p : Frame h O E s ρ d) {x : K} {c : ℂ} {a : ResidueField O}
    (bound : (x-turn c)/s∈O) (r : Reduces O (gap E (x-turn c)/ρ) a) :
    Jet p x (putConstant p.co c) a := by
  refine ⟨c,rfl,bound,?_⟩
  have cx : δ (turn c)=0 := Derivation.map_algebraMap _ _
  rwa [gap,act,map_sub,cx,sub_zero] at r

theorem Local.invJet (g : Local h O i χ) (p : Frame h O (eps h i) s ρ d)
    (mx : dx0 h i/s∈O) : Jet p ((k h)⁻¹^2) 0 0 := by
  have is := LastAF.transRatio g.ik p.es g.clock.ne
  have t : turn 0=0 := map_zero _
  have nt : turn (-1/2)= -1/2 := by rw [turn,map_div₀,map_neg,map_one,map_ofNat]
  have two : (2:K) ∈ O := by
    simpa only [Nat.cast_ofNat] using natCast_mem O.toSubring 2
  have z := smulW1f p.st (O.toSubring.mul_mem (O.toSubring.neg_mem two) (O.toSubring.mul_mem mx is))
  have nk : k h ≠ 0 := inc_ne (curvature_nonzero h)
  have dk : δ (k h)=X h*k h := (div_mul_cancel₀ _ nk).symm
  have di : δ ((k h)⁻¹^2) = -2*X h*(k h)⁻¹^2 := by
    rw [pow_two,Derivation.leibniz,smul_eq_mul,Derivation.leibniz_inv,smul_eq_mul,dk]
    field_simp
    <;> ring
  refine ⟨0,(map_zero _).symm,by rw [t,sub_zero];exact is,?_⟩
  have eq : gamma (eps h i) ((k h)⁻¹^2) 0/ρ = s^2/ρ*(-2*(dx0 h i/s*(((k h)⁻¹^2)/s))) := by
    rw [gamma,act,t,sub_zero,di,dx0,nt]
    simp only [div_eq_mul_inv]
    symm
    calc
      _ = (s*s⁻¹)^2*((eps h i*(-2*X h*(k h)⁻¹^2) - (k h)⁻¹^2)*ρ⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ p.ns,one_pow,one_mul]
  rw [eq]
  exact z

theorem Local.order (g : Local h O i χ) (p : Frame h O (eps h i) s ρ d) :
    Reduces O ((δ (eps h i)-1)/ρ) 0 := by
  have r := smulW1f p.second g.rem
  rw [mul_comm,div_mul_div_cancel₀ (pow_ne_zero 2 g.clock.ne)] at r
  exact r

theorem Local.roots (g : Local h O i χ) (p : Frame h O (eps h i) s ρ d)
    (xx : dx0 h i/s∈O) (uu : du0 h i χ/s∈O) (vv : dv0 h i χ/s∈O)
    {A B C : ResidueField O}
    (rx : Reduces O (gap (eps h i) (dx0 h i)/ρ) A)
    (ru : Reduces O (gap (eps h i) (du0 h i χ)/ρ) B)
    (rv : Reduces O (gap (eps h i) (dv0 h i χ)/ρ) C) :
    Flight p i (putConstant p.co χ) A B C := by
  have je := g.order p
  refine ⟨g.hi,g.part,p.Ejet je,p.deltaJet je,g.invJet p xx,?_,p.center uu ru,?_⟩
  · have z := p.center (x:=eps h i*X h) (c:= -1/2) xx rx
    rwa [map_div₀,map_neg,map_one,map_ofNat] at z
  have z := p.center (x:=shift h i) (c:=v0 i χ) vv rv
  rwa [v0,map_div₀,map_mul,map_mul,map_neg,map_ofNat,map_ofNat] at z

end CommonTF
end QSR.Integration.Ord.AxisField.Lower
