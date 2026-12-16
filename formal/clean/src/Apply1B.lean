import Vanish1B
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Bounded1
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack EulerAV
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 680000000
set_option maxRecDepth 184000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {i j k : ℤ} {n p : ℕ} {x y a b c d f r s : ResidueField O}

variable {L M R S F z Q v w T : ResidueField O}
theorem scaleD (r : Reduces O η x) (b : Pair74 h O 1 1 y d) :
    Pair74 h O η 1 y (x*d) := by
  obtain ⟨α,i,s,t⟩ := b
  simp only [one_mul] at t
  exact ⟨α,i,s,by rw [one_mul];exact r.mul t⟩

theorem scaleConst (r : Reduces O η x) (b : Pair74 h O 1 1 y 0) :
    Pair74 h O η 1 y 0 := by simpa only [mul_zero] using scaleD r b

theorem scaleLog (g : LogW1e h O 1) (r : Reduces O η x) : LogW1e h O η := by
  intro a t
  have s := g a t
  rw [one_mul] at s
  rw [mul_div_assoc]
  exact O.toSubring.mul_mem (as_member r) s

theorem closed (co : ConstantsIn O)
    (_hc : Pair74 h O 1 1 c 0) (hF : Pair74 h O 1 1 F 0)
    (hw : Pair74 h O 1 1 w (-(w^2+c))) (hf : Pair74 h O 1 1 f (w*f+F*(w^2+c))) :
    Pair74 h O 1 1 (w*(f+F*w/2)) (-c*f) := by
  letI : CharZero (ResidueField O) := co.characteristic
  have a := hw.times (hf.add (divPair79 (hF.times hw) (int h O 1 2) (by norm_num)))
  convert a using 1
  ring

theorem firstIntegral (co : ConstantsIn O) (nc : c≠0)
    (hc : Pair74 h O 1 1 c 0) (hF : Pair74 h O 1 1 F 0)
    (hw : Pair74 h O 1 1 w (-(w^2+c))) (hf : Pair74 h O 1 1 f (w*f+F*(w^2+c)))
    (ht : Pair74 h O 1 1 T f) :
    Pair74 h O 1 1 (T+w*(f+F*w/2)/c) 0 := by
  convert ht.add (divPair79 (closed co hc hF hw hf) hc nc) using 1
  field_simp
  ring

theorem constant (co : ConstantsIn O) (g : LogW1e h O 1)
    (hc : Pair74 h O 1 1 c 0) (hF : Pair74 h O 1 1 F 0)
    (hL : Pair74 h O 1 1 L 0) (hM : Pair74 h O 1 1 M 0)
    (hR : Pair74 h O 1 1 R 0) (hS : Pair74 h O 1 1 S 0)
    (hw : Pair74 h O 1 1 w (-(w^2+c))) (hf : Pair74 h O 1 1 f (w*f+F*(w^2+c)))
    (nQ : w^2+c≠0) (nc : c≠0) (nw : w≠0)
    (eq : v=w*(f+F*w/2))
    (p : (18*w^2-6*c)*v^2+(-2*F*(w^2)^2+L*w^2)*v+(F*M*(w^2)^2+R*w^2+S)=0) :
    F=0 ∧ f=0 ∧ R=0 ∧ S=0 := by
  letI : CharZero (ResidueField O) := co.characteristic
  have copy := hw
  obtain ⟨a,_,u,_⟩ := copy
  rw [one_mul] at u
  have r : Reduces O (-2/a) (-2/w) := by
    have k := ((co.specialize 2).neg).div u nw
    simpa only [map_ofNat] using k
  have z : Pair74 h O (-2/a) 1 (w^2) (4*(w^2+c)) := by
    convert scaleD r (square hw) using 1
    field_simp
    ring
  have b := scaleD r (closed co hc hF hw hf)
  rw [←eq] at b
  have q : w^2*(-2/w*(-c*f))=2*c*v-c*F*w^2 := by rw [eq];field_simp;ring
  obtain ⟨e,y,t⟩ := finite co (scaleLog g r) (scaleConst r hc) (scaleConst r hF)
     (scaleConst r hL) (scaleConst r hM) (scaleConst r hR) (scaleConst r hS)
     z b q nQ nc (pow_ne_zero _ nw) rfl p
  simp only [eq,e,zero_mul,zero_div,add_zero] at y
  exact ⟨e,(mul_eq_zero.mp y).resolve_left nw,t⟩

end QSR.Integration.Ord.AxisField.Lower.Bounded1
