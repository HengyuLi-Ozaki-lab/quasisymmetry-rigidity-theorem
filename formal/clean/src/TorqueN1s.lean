import WeightN1s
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

theorem torsionJetsN1s (g : MovingW0j h O e 1) (ok : X h/k h∈O)
    (mv : V76 h∈O) (dv : δ (V76 h)∈O) (ddv : δ (δ (V76 h))∈O) (n : ℕ) :
    e^(n-2)*δ^[n] (inc (torsion h))∈O := by
  letI : CharZero (ResidueField O) := g.co.characteristic
  let A := algebraMap ℂ K (m.a:ℂ)
  let τ := inc (torsion h)
  let t := (k h)⁻¹^2
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have s : V76 h+2*A*τ = A*algebraMap ℂ K (m.lam:ℂ) - A^2*t := by
    dsimp [V76,S74,q68,A,τ,t]
    have z := shear_law h
    unfold U at z
    dsimp only at z
    field_simp at z ⊢
    apply mul_left_cancel₀ (pow_ne_zero 4 nk)
    linear_combination z
  have fixed (x y : K) (hx : δ x=0) : δ (x*y)=x*δ y := by
    rw [Derivation.leibniz,hx,smul_eq_mul,smul_eq_mul,mul_zero,add_zero]
  have a : δ A=0 := δ.map_algebraMap _
  have a2 : δ (A^2)=0 := by rw [sq,fixed _ _ a,a,mul_zero]
  have ca : δ (2*A)=0 := by
    rw [fixed _ _ (show δ (2:K)=0 by simpa only [map_ofNat] using δ.map_algebraMap (2:ℂ)),a,mul_zero]
  have eq := congrArg δ s
  rw [map_add,map_sub,fixed _ _ ca,fixed _ _ a,fixed _ _ a2,Derivation.map_algebraMap,mul_zero,zero_sub] at eq
  have eq' := congrArg δ eq
  rw [map_add,map_neg,fixed _ _ ca,fixed _ _ a2] at eq'
  have ra := g.co.specialize (m.a:ℂ)
  have two : Reduces O 2 2 := by simpa only [map_ofNat] using g.co.specialize (2:ℂ)
  have na := (map_ne_zero (putConstant g.co)).mpr (Complex.ofReal_ne_zero.mpr m.a_ne)
  have un := two.mul ra
  have nn := mul_ne_zero (two_ne_zero : (2:ResidueField O)≠0) na
  have cut {f u v : K} (ef : f+2*A*u= -(A^2*v)) (mf : f∈O) (vv : v∈O) : u∈O := by
    have mem := O.toSubring.sub_mem (O.toSubring.neg_mem
      (O.toSubring.mul_mem (O.pow_mem (as_member ra) 2) vv)) mf
    change -(A^2*v)-f∈O at mem
    rw [←ef,add_sub_cancel_left] at mem
    have m := as_member ((Reduces.self (⟨_,mem⟩:O)).div un nn)
    change 2*A*u/(2*A)∈O at m
    rwa [mul_div_cancel_left₀ _ (un.nonzero nn)] at m
  obtain ⟨_,dt,ddt⟩ := smallKJetsN1s g ok
  match n with
  | 0 => rw [show 0-2=0 by decide,pow_zero,one_mul]; exact torsionN1p g.co g.st mv
  | 1 => rw [show 1-2=0 by decide,pow_zero,one_mul]; exact cut eq dv dt
  | j+2 =>
    rw [Nat.add_sub_cancel,Function.iterate_add_apply]
    have mem := intrinsic_stable h _ (intrinsic_stable h _ (torsion_mem h))
    have p := growN1s g mem (t:=1) (by rw [one_mul];exact cut eq' ddv ddt) j
    rw [one_mul] at p
    exact p

end QSR.Integration.Ord.AxisField.Lower
