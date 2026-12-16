import CalcW1f
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 440000000
set_option maxRecDepth 180000
attribute [local instance] czW1f
theorem ratesW1f (k j : K) (dk : δ k≠0) :
    let x := δ k
    let ε := x⁻¹
    let s := k*ε
    let u := ε*(k^3*δ j)
    let V := ε^2*(k^4*δ^[2] j)
    let W := ε^3*(k^5*δ^[3] j)
    let R := ε^4*(k^6*δ^[4] j)
    let y := ε^2*(k*δ^[2] k)
    let z := ε^3*(k^2*δ^[3] k)
    let t := ε^4*(k^3*δ^[4] k)
    Df s k=k ∧ Df s x=x*y ∧ Df s y=y+z-2*y^2 ∧ Df s z=2*z+t-3*y*z ∧
    Df s u=V+(3-y)*u ∧ Df s V=W+(4-2*y)*V ∧ Df s W=R+(5-3*y)*W := by
  intro x ε s u V W R y z t
  have un : ε*x=1 := inv_mul_cancel₀ dk
  have dk' : Df s k=k := by change k*ε*x=k; rw [mul_assoc,un,mul_one]
  have dx : Df s x=x*y := by
    change k*ε*δ (δ k)=x*(ε^2*(k*δ (δ k)))
    linear_combination -k*ε*δ (δ k)*un
  have de : Df s ε= -ε*y := by
    have h := dmul1f s ε x
    rw [un,done1f,dx] at h
    apply mul_right_cancel₀ dk
    change Df s ε*x= -ε*y*x
    linear_combination -h
  refine ⟨dk',dx,?_,?_,?_,?_,?_⟩
  all_goals
    dsimp only [u,V,W,R,y,z,t]
    simp only [dadd1f,dsub1f,dmul1f,dpow1f,done1f,dneg1f,dconst1f,dnum2f,dnum3f,dnum4f,dnum5f,dnum6f,dnum8f,dnum9f,dnum12f,dnum16f,dnum20f,dnum24f,dnum26f,dnum40f,dnum48f,dnum52f,dnum59f,dnum72f,dnum88f,dnum21f,dnum18f,ddiv2f,ddiv4f,ddiv8f,ddiv16f,Nat.cast_ofNat,show 2-1=1 by decide,show 3-1=2 by decide,show 4-1=3 by decide,show 5-1=4 by decide,pow_one,de,dk']
    dsimp only [Df,y,s,Function.iterate_succ_apply',Function.iterate_zero_apply]
    ring! <;> rfl

end QSR.Integration.Ord.AxisField.Lower
