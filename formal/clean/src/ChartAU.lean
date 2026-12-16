import WaveAU
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.RawAU
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack First2x First2z Force2aa
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 700000000
set_option maxRecDepth 172000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {η : K} {co : ConstantsIn O}
variable {v t p c q e Q w n b M : ResidueField O} {s : ℂ}

open CubicI ShiftedAH MixedAK RawAP


variable {x y z Z Z₀ S T E ρ xp yp mp qp up : K} {X Y Q M U Zr ξ α β M₂ Q₂ U₂ : ResidueField O}

theorem z_wave (ne : η ≠ 0)
    (hz : Reduces O z n) (nn : n≠0) (rρ : Reduces O ρ ξ)
    (hw : Wave O η Z (S*T/(4*z)) Zr (-n*ξ*Zr))
    (e : E=4*z+η*(4*z^2*ρ)) (eid : S*T=Z*E) :
    Wave2 O η Z (S*T/(4*z)) (-z*ρ*(S*T/(4*z))) Zr (-n*ξ*Zr) (n^2*ξ^2*Zr) := by
  have nz := hz.nonzero nn
  have eq : S*T/(4*z)=Z*(1+η*z*ρ) := by rw [eid,e];field_simp;ring
  refine ⟨hw,(hz.neg.mul rρ).mul hw.base,?_⟩
  rw [eq]
  convert ((hz.pow 2).mul (rρ.pow 2)).mul hw.term using 1
  field_simp
  ring

theorem chart (hz : Reduces O z n)
    (hx : Wave2 O η x (-2) xp (-2) X α)
    (hy : Wave2 O η y 0 yp 0 Y β)
    (dy : Wave2 O η (η*δ y) 0 qp 0 Q Q₂)
    (sz : Wave2 O η (η*δ z) (z*(2-z)) mp (n*(2-n)) M M₂)
    (ddz : Wave2 O η (η*δ (η*δ z)) ((2-2*z)*(z*(2-z))) up ((2-2*n)*(n*(2-n))) U U₂)
    (rz : Wave2 O η Z Z₀ (-z*ρ*Z₀) Zr (-n*ξ*Zr) (n^2*ξ^2*Zr)) :
    Wave2 O η (y+2*x^2) 8 (yp-8*xp)
      8 (Y-8*X)
      (β-8*α+2*X^2) ∧
    Wave2 O η (η*δ y+7*x*y+6*x^3) (-48) (qp-14*yp+72*xp)
      (-48) (Q-14*Y+72*X)
      (Q₂-14*β+72*α+7*X*Y-36*X^2) ∧
    Wave2 O η (Z*(z-x)) (Z₀*(z+2)) ((-z*ρ*Z₀)*(z+2)-Z₀*xp)
      (Zr*(n+2)) ((-n*ξ*Zr)*(n+2)-Zr*X)
      ((n^2*ξ^2*Zr)*(n+2)+n*ξ*Zr*X-Zr*α) ∧
    Wave2 O η (Z*(η*δ z-y+z*(z-x))) (4*z*Z₀) ((-z*ρ*Z₀)*(4*z)+Z₀*(mp-yp-z*xp))
      (4*n*Zr) ((-n*ξ*Zr)*(4*n)+Zr*(M-Y-n*X))
      ((n^2*ξ^2*Zr)*(4*n)-n*ξ*Zr*(M-Y-n*X)+Zr*(M₂-β-n*α)) ∧
    Wave2 O η (Z*(η*δ (η*δ z)-η*δ y+η*δ z*(z-x)+z*(η*δ z-y)+(x+z)*(η*δ z-y+z*(z-x)))) 0 (Z₀*(up-qp+mp*(z+2)-z*(2-z)*xp+z*(mp-yp)+xp*4*z+(z-2)*(mp-yp-z*xp)))
      0 (Zr*(U-Q+M*(n+2)-n*(2-n)*X+n*(M-Y)+X*4*n+(n-2)*(M-Y-n*X)))
      (-n*ξ*Zr*(U-Q+M*(n+2)-n*(2-n)*X+n*(M-Y)+X*4*n+(n-2)*(M-Y-n*X))+Zr*(U₂-Q₂+M₂*(n+2)-M*X-n*(2-n)*α+n*(M₂-β)+α*4*n+X*(M-Y-n*X)+(n-2)*(M₂-β-n*α))) := by
  have c := Wave2.nat O η
  have u := Wave2.zero η hz
  have m := u.sub hx
  have l := (sz.sub hy).add (u.mul m)
  refine ⟨?_,?_,?_,?_,?_⟩
  · convert hy.add ((c 2).mul hx.pow2) using 1 <;> norm_num <;> ring
  · convert (dy.add (((c 7).mul hx).mul hy)).add ((c 6).mul hx.pow3) using 1 <;> norm_num <;> ring
  · convert rz.mul m using 1 <;> ring
  · convert rz.mul l using 1 <;> ring
  · convert rz.mul ((((ddz.sub dy).add (sz.mul m)).add (u.mul (sz.sub hy))).add ((hx.add u).mul l))
      using 1 <;> ring

end QSR.Integration.Ord.AxisField.Lower.RawAU
