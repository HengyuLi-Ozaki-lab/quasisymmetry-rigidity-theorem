import JoinTC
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
namespace CommonTC
open FaceZ





variable {η : K} {R Z V₀ : ResidueField O}
noncomputable def face {F : Type} [Field F] (a c l w p5 p6 p7 p8 p9 p11 p12 p14 k t x d f g v p q r Z : F) : F :=
    (faceCore a c l w p6 p8 x d f v p q Z)+
    (faceDeep a w t x d f g v p q r Z)+
    (faceLo3 a w p6 p9 p12 k x d)+
    (faceLo4 a c l w p5 p6 k x)+
    (faceLo5 a c l w p6 p7 p8 p11 p14 k x d)+
    (faceLo6 c w p8 k)

noncomputable def level (m : Mark Ω B Ψ) (r : Remaining) (co : ConstantsIn O)
    (R Z V₀ : ResidueField O) :=
  face (putConstant co (m.a:ℂ)) (putConstant co (m.a:ℂ)*putConstant co (m.b:ℂ)) (putConstant co (m.lam:ℂ)) (-R) (putConstant co (r.K₀:ℂ)) (putConstant co (r.p₂ 0:ℂ)) (putConstant co (r.p₂ 1:ℂ)) (putConstant co (r.p₂ 2:ℂ)) (putConstant co (r.m₂ 0:ℂ)) (putConstant co (r.m₂ 2:ℂ)) (putConstant co (r.f₃ 0:ℂ)) (putConstant co (r.f₃ 2:ℂ)) 1 1 1 R (2*R^2) (6*R^3) V₀ V₀ ((1+R)*1*V₀) ((1+2*R)*(1+R)*1*V₀) Z

theorem fifth (r : Remaining) (rows : FieldRows h r) (g : ClockW0j h O η R)
    (rw : Reduces O (η*W h) (-R)) (rz : Reduces O (X h/k h) Z)
    (rv : Reduces O ((k h)⁻¹*V76 h) V₀) :
    Reduces O (η^(4:ℤ)*(X h/k h)^(2:ℤ)*
      (0-(k h)^2*(W h)^3*realInclusion (forceW0m m r))) (level m r g.co R Z V₀) := by
  have nk : k h≠0 := inc_ne (curvature_nonzero h)
  have ne := g.ne
  have nx := right_ne_zero_of_mul_eq_one g.one
  let z := X h/k h
  have eq : η*z=(k h)⁻¹ := by rw [show z=X h/k h from rfl,←mul_div_assoc,g.one,one_div]
  have nz : z≠0 := div_ne_zero nx nk
  have st : Zone O η z Z := ⟨ne,nz,g.te,rz⟩
  have yw : Gr O η z 1 0 (W h) (-R) := by
    unfold Gr
    rw [zpow_one,zpow_zero,mul_one];exact rw
  have yk : Gr O η z 1 1 (k h) 1 := by
    unfold Gr
    rw [zpow_one,zpow_one,eq,inv_mul_cancel₀ nk];exact Reduces.one O
  have yt : Gr O η z (-1) (-1) (k h)⁻¹ 1 := by
    unfold Gr
    rw [zpow_neg,zpow_neg,zpow_one,zpow_one,←mul_inv,eq,inv_inv,mul_inv_cancel₀ nk]
    exact Reduces.one O
  obtain ⟨rx,rd,rf,rg⟩ := CommonTA.dx g
  have yx : Gr O η z 1 0 (X h) 1 := by
    unfold Gr
    rw [zpow_one,zpow_zero,mul_one];exact rx
  have yd : Gr O η z 2 0 (δ (X h)) R := by
    unfold Gr
    rw [zpow_zero,mul_one,zpow_ofNat];exact rd
  have yf : Gr O η z 3 0 (δ (δ (X h))) (2*R^2) := by
    unfold Gr
    rw [zpow_zero,mul_one,zpow_ofNat];exact rf
  have yg : Gr O η z 4 0 (δ (δ (δ (X h)))) (6*R^3) := by
    unfold Gr
    rw [zpow_zero,mul_one,zpow_ofNat];exact rg
  have yv : Gr O η z 1 1 (V76 h) V₀ := by
    unfold Gr
    rw [zpow_one,zpow_one,eq];exact rv
  obtain ⟨rp,rq,rr⟩ := CommonTA.bundle (γ:=(k h)⁻¹) g (inv_mem (intrinsic_jets h 0).1)
    (inv_ne_zero nk) vmemW1i (CommonTA.logK g) rv
  rw [←eq,pow_one,one_mul] at rp
  rw [←eq] at rq rr
  have yp : Gr O η z 2 1 (δ (V76 h)) V₀ := by
    unfold Gr
    rw [zpow_one,zpow_ofNat]
    change Reduces O (η^2*z*δ (V76 h)) V₀
    convert rp using 1
    ring
  have yq : Gr O η z 3 1 (δ (δ (V76 h))) ((1+R)*1*V₀) := by
    unfold Gr
    rw [zpow_one,zpow_ofNat]
    change Reduces O (η^3*z*δ (δ (V76 h))) _
    convert rq using 1
    ring
  have yr : Gr O η z 4 1 (δ (δ (δ (V76 h)))) ((1+2*R)*(1+R)*1*V₀) := by
    unfold Gr
    rw [zpow_one,zpow_ofNat]
    change Reduces O (η^4*z*δ (δ (δ (V76 h)))) _
    convert rr using 1
    ring
  let s : Env O η z Z := ⟨st,
    (realInclusion (m.a)),(putConstant g.co (m.a:ℂ)),Gr.base (g.co.specialize (m.a:ℂ)),
    (q68 h),(putConstant g.co (m.a:ℂ)*putConstant g.co (m.b:ℂ)),Gr.base ((g.co.specialize (m.a:ℂ)).mul (g.co.specialize (m.b:ℂ))),
    (realInclusion (m.lam)),(putConstant g.co (m.lam:ℂ)),Gr.base (g.co.specialize (m.lam:ℂ)),
    (W h),(-R),yw,
    (realInclusion (r.K₀)),(putConstant g.co (r.K₀:ℂ)),Gr.base (g.co.specialize (r.K₀:ℂ)),
    (realInclusion (r.p₂ 0)),(putConstant g.co (r.p₂ 0:ℂ)),Gr.base (g.co.specialize (r.p₂ 0:ℂ)),
    (realInclusion (r.p₂ 1)),(putConstant g.co (r.p₂ 1:ℂ)),Gr.base (g.co.specialize (r.p₂ 1:ℂ)),
    (realInclusion (r.p₂ 2)),(putConstant g.co (r.p₂ 2:ℂ)),Gr.base (g.co.specialize (r.p₂ 2:ℂ)),
    (realInclusion (r.m₂ 0)),(putConstant g.co (r.m₂ 0:ℂ)),Gr.base (g.co.specialize (r.m₂ 0:ℂ)),
    (realInclusion (r.m₂ 1)),(putConstant g.co (r.m₂ 1:ℂ)),Gr.base (g.co.specialize (r.m₂ 1:ℂ)),
    (realInclusion (r.m₂ 2)),(putConstant g.co (r.m₂ 2:ℂ)),Gr.base (g.co.specialize (r.m₂ 2:ℂ)),
    (realInclusion (r.f₃ 0)),(putConstant g.co (r.f₃ 0:ℂ)),Gr.base (g.co.specialize (r.f₃ 0:ℂ)),
    (realInclusion (r.f₃ 1)),(putConstant g.co (r.f₃ 1:ℂ)),Gr.base (g.co.specialize (r.f₃ 1:ℂ)),
    (realInclusion (r.f₃ 2)),(putConstant g.co (r.f₃ 2:ℂ)),Gr.base (g.co.specialize (r.f₃ 2:ℂ)),
    (realInclusion (r.f₃ 3)),(putConstant g.co (r.f₃ 3:ℂ)),Gr.base (g.co.specialize (r.f₃ 3:ℂ)),
    (realInclusion (r.n₂)),(putConstant g.co (r.n₂:ℂ)),Gr.base (g.co.specialize (r.n₂:ℂ)),
    (k h),1,yk,
    (k h)⁻¹,1,yt,
    (X h),1,yx,
    (δ (X h)),R,yd,
    (δ (δ (X h))),(2*R^2),yf,
    (δ (δ (δ (X h)))),(6*R^3),yg,
    (V76 h),V₀,yv,
    (δ (V76 h)),V₀,yp,
    (δ (δ (V76 h))),((1+R)*1*V₀),yq,
    (δ (δ (δ (V76 h)))),((1+2*R)*(1+R)*1*V₀),yr⟩
  have eqG : gForceW0m (realInclusion (m.a)) (q68 h) (realInclusion (m.lam)) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 1)) (realInclusion (r.p₂ 2)) (realInclusion (r.m₂ 1)) (realInclusion (r.f₃ 1)) (realInclusion (r.f₃ 3))=realInclusion (forceW0m m r) := by
    unfold forceW0m gForceW0m q68 realInclusion
    simp only [map_add,map_sub,map_mul,map_ofNat,map_neg,map_pow,Complex.ofReal_add,
      Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_ofNat]
    rfl
  rw [←eqG,←exactW0m r rows]
  exact (join s).val

end CommonTC
end QSR.Integration.Ord.AxisField.Lower
