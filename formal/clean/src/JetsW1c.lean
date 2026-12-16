import SlopeW1b
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 18000000
set_option maxRecDepth 12000

structure RelationsW1c (O : ValuationSubring K) (ε e q k j : K) : Prop where
  j1 : ε*δ j=q
  j2 : Reduces O (ε^2*e^1*δ^[2] j-q*(ε^2*e^1*δ^[2] k)) 0
  j3 : Reduces O (ε^3*e^2*δ^[3] j-q*(ε^3*e^2*δ^[3] k)) 0
  j4 : ε^3*e^2*δ^[3] k ∈ O → Reduces O (ε^4*e^3*δ^[4] j-q*(ε^4*e^3*δ^[4] k)) 0

theorem relatedW1c {O : ValuationSubring K} {ε e k j : K} (co : ConstantsIn O)
    {M : IntermediateField ℂ K} (inc : ∀ z ∈ M, z ∈ O)
    (mj : j ∈ M) (closed : ∀ z ∈ M, δ z/δ k ∈ M)
    (unit : ε * δ k = 1) (ze : Reduces O e 0) (jet : ε^2*e^1*δ^[2] k ∈ O) :
    RelationsW1c O ε e (δ j / δ k) k j := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  let q := δ j/δ k
  let d := δ q/δ k
  let f := δ d/δ k
  let g := δ f/δ k
  have nk : δ k ≠ 0 := right_ne_zero_of_mul (unit.trans_ne one_ne_zero)
  have mq : q ∈ M := closed _ mj
  have md : d ∈ M := closed _ mq
  have mf : f ∈ M := closed _ md
  have mg : g ∈ M := closed _ mf
  have rD := Reduces.self (⟨d,inc _ md⟩:O)
  have rF := Reduces.self (⟨f,inc _ mf⟩:O)
  have rG := Reduces.self (⟨g,inc _ mg⟩:O)
  have rX : Reduces O (ε*δ k) 1 := by rw [unit];exact Reduces.one O
  have rY := Reduces.self (⟨_,jet⟩:O)
  have dj : δ j = q*δ k := (div_mul_cancel₀ _ nk).symm
  have dq : δ q = d*δ k := (div_mul_cancel₀ _ nk).symm
  have dd : δ d = f*δ k := (div_mul_cancel₀ _ nk).symm
  have df : δ f = g*δ k := (div_mul_cancel₀ _ nk).symm
  have a : δ (δ j)=q*δ (δ k)+d*δ k^2 := by
    rw [dj,Derivation.leibniz,dq,smul_eq_mul,smul_eq_mul]
    ring
  have b : δ (δ (δ j))=q*δ (δ (δ k))+3*d*δ k*δ (δ k)+f*δ k^3 := by
    rw [a,map_add,Derivation.leibniz,Derivation.leibniz,Derivation.leibniz_pow,dq,dd]
    simp only [smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,show 2-1=1 by decide]
    ring
  have c : δ (δ (δ (δ j)))=q*δ (δ (δ (δ k)))+4*d*δ k*δ (δ (δ k))+
      3*d*δ (δ k)^2+6*f*δ k^2*δ (δ k)+g*δ k^4 := by
    rw [b]
    simp only [map_add,Derivation.leibniz,Derivation.leibniz_pow,dq,dd,df,derivative_numeral δ 3,
      smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat,show 3-1=2 by decide]
    ring
  have n3 : Reduces O 3 3 := by simpa only [map_ofNat] using co.specialize (3:ℂ)
  have n4 : Reduces O 4 4 := by simpa only [map_ofNat] using co.specialize (4:ℂ)
  have n6 : Reduces O 6 6 := by simpa only [map_ofNat] using co.specialize (6:ℂ)
  constructor
  · exact (eq_inv_of_mul_eq_one_left unit ▸ (div_eq_inv_mul (δ j) (δ k)).symm : ε * δ j = δ j/δ k)
  · have w := ze.mul (rD.mul (rX.pow 2))
    rw [zero_mul] at w
    change Reduces O (ε^2*e^1*δ (δ j)-q*(ε^2*e^1*δ (δ k))) 0
    rw [a]
    convert w using 1
    ring
  · have w := ze.mul (((n3.mul rD).mul (rX.mul rY)).add ((ze.mul rF).mul (rX.pow 3)))
    rw [zero_mul] at w
    change Reduces O (ε^3*e^2*δ (δ (δ j))-q*(ε^3*e^2*δ (δ (δ k)))) 0
    rw [b]
    convert w using 1
    change _ = e*(3*d*(ε*δ k*(ε^2*e^1*δ (δ k)))+e*f*(ε*δ k)^3)
    ring
  · intro jet3
    have rZ := Reduces.self (⟨_,jet3⟩:O)
    have w := ze.mul (((((n4.mul rD).mul (rX.mul rZ)).add ((n3.mul rD).mul (rY.pow 2))).add
      (((ze.mul n6).mul rF).mul ((rX.pow 2).mul rY))).add (((ze.pow 2).mul rG).mul (rX.pow 4)))
    rw [zero_mul] at w
    change Reduces O (ε^4*e^3*δ (δ (δ (δ j)))-q*(ε^4*e^3*δ (δ (δ (δ k))))) 0
    rw [c]
    convert w using 1
    change _ = e*(4*d*(ε*δ k*(ε^3*e^2*δ (δ (δ k))))+3*d*(ε^2*e^1*δ (δ k))^2+
      e*6*f*((ε*δ k)^2*(ε^2*e^1*δ (δ k)))+e^2*g*(ε*δ k)^4)
    ring

end QSR.Integration.Ord.AxisField.Lower
