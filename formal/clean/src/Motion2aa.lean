import Final2aa
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Force2aa
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 50000000
set_option maxRecDepth 100000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}


theorem coordinates (η x z p n : K) (nz : z≠0) (hx : η^2*δ x=p)
    (hz : p+z⁻¹*η*δ z=n) (de : δ η= -p) :
    let q := η*δ p
    let Q := η*δ q
    let M := η*δ n
    let U := η*δ M
    η^3*δ (δ x) = q+2*p^2 ∧ η^4*δ (δ (δ x))=Q+7*p*q+6*p^3 ∧
    η*δ z=z*(n-p) ∧ η^2*δ (δ z)=z*(M-q+n*(n-p)) ∧
    η^3*δ (δ (δ z))=z*(U-Q+M*(n-p)+n*(M-q)+(p+n)*(M-q+n*(n-p))) := by
  intro q Q M U
  let a := η*δ p-v2k p
  let b := n-(p+2)
  have eq := hx.symm
  have eb : b=p+z⁻¹*η*δ z-(p+2) := by rw [hz]
  obtain ⟨x1,x2⟩ := actualX2k eq de (x:=a) rfl
  obtain ⟨u₁,u₂,u₃⟩ := actualZ2k nz de (x:=a) rfl eb
  have two : δ (2:K)=0 := by simpa only [map_ofNat] using δ.map_algebraMap (2:ℂ)
  have q1 : q2k p a=q := by dsimp only [a,q,q2k];ring
  have q2 : dq2k p a (η*δ a)=Q := by
    unfold dq2k
    rw [q1]
    unfold a v2k
    rw [map_sub,Derivation.leibniz δ (-p) (p+2),map_add,map_neg,two]
    simp only [smul_eq_mul,Q,q]
    ring
  have n1 : n2k p b=n := by dsimp only [n2k,b];ring
  have e1 : d2k p b=n-p := by dsimp only [d2k,b];ring
  have e2 : η*δ b=M-q := by
    unfold b
    rw [map_sub,map_add,two,add_zero,mul_sub]
  have e3 : η*δ (η*δ b)=U-Q := by rw [e2,map_sub,mul_sub]
  rw [x1,x2,u₁,u₂,u₃,f2k,j2k,i2k,g2k,e3,e2,e1,n1,q2,q1]
  have comb : q+(M-q)=M := by ring
  rw [comb]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem dscale (η z p n : K) (s : ℂ) (hx : η*X h=1)
    (hz : p+z⁻¹*η*δ z=n) (de : δ η= -p) :
    let e := algebraMap ℂ K s*(η*k h^2)*z⁻¹
    η*δ e=(2-n)*e := by
  intro e
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have dk : η*δ (k h) = k h := by
    unfold X at hx
    rw [←mul_div_assoc] at hx
    exact (div_eq_one_iff_eq nk).mp hx
  rw [←hz]
  dsimp only [e]
  simp only [sq, Derivation.leibniz,Derivation.leibniz_inv,smul_eq_mul,
    de,Derivation.map_algebraMap,zero_mul,mul_zero,zero_add,add_zero]
  linear_combination 2*(algebraMap ℂ K s)*η*k h*z⁻¹*dk

end QSR.Integration.Ord.AxisField.Lower.Force2aa
