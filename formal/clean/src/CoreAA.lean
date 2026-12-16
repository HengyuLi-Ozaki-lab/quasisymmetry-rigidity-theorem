import CombAA
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 18000000
set_option maxRecDepth 35000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {e : K}
namespace LiftAA
open FaceZ



noncomputable def J (w c x d y v : K) :=
  -828*w^3*y+312*w^2*y^2+156*w^4+48*c*w*x+234*c*w^2-696*c*w*y+84*w^3*x+24*c^2+
  v*(-96*w*x+1020*w^2-2304*w*y+1536*y^2-1152*x*y+192*c-192*d+768*x^2)
noncomputable def G (w c x d y : K) :=
  -48*c-192*d+552*w^2-1056*w*x-720*w*y+768*x^2-1152*x*y+1536*y^2
noncomputable def LeadA (w c y v : K) :=
  26*w*y-(10*w^2+2*c)-20*v
noncomputable def LeadB (w c x y f v : K) :=
  4*w*x-4*w^2+2*c+8*(f+y^2)+(20*w-16*x)*y+8*y^2-12*v
noncomputable def LeadC (w c x y f v : K) :=
  26*(-w^2-c-2*v)*y+26*w*f-20*w*(-w^2-c-2*v)-20*v*(y-2*x)

theorem core (r : Remaining) (rows : FieldRows h r) (nt : torque h≠0) :
    Tiny h (J (W h) (q68 h) (X h) (δ (X h)) (speed h) (realInclusion m.a*uA h)) := by
  have q := readHead r nt 3 _ (totalCorrect r rows) checkJ
  rw [topRead] at q
  convert q using 1
  rw [show q68 h=realInclusion m.a*realInclusion m.b from rfl]
  apply (eq_div_iff (pow_ne_zero 3 nt)).mpr
  rw [show δ (torque h) = speed h * torque h from (div_mul_cancel₀ _ nt).symm]
  unfold J uA
  simp only [div_eq_mul_inv]
  ring

theorem tinyD {x : K} (nt : torque h≠0) (p : Tiny h x) : Tiny h (δ x) := by
  obtain ⟨r,hr,s,hs,rfl⟩ := p
  have m2 : (2:K)∈ringA h := natCast_mem _ 2
  rw [map_add,Derivation.leibniz,Derivation.leibniz,pow_two,Derivation.leibniz,du nt,dv nt]
  refine ⟨_,add_mem (stable nt _ hr) (mul_mem (mul_mem m2 hr) (sub_mem (memY h) (mul_mem m2 (memX h)))),
          _,add_mem (stable nt _ hs) (mul_mem hs (mul_mem m2 (sub_mem (memX h) (memY h)))),?_⟩
  simp only [smul_eq_mul]
  ring

theorem tinyW (nt : torque h≠0) :
    Tiny h (δ (W h)-(-(W h)^2-q68 h-2*(realInclusion m.a*uA h))) := by
  have ma := memC h (m.a:ℂ)
  have ml := memC h (m.lam:ℂ)
  have mv := memV h
  have mu := memU h
  refine ⟨_,sub_mem (mul_mem (mul_mem ma ml) mv)
      (mul_mem (mul_mem (pow_mem ma 2) (pow_mem mu 2)) (pow_mem mv 2)),0,zero_mem _,?_⟩
  rw [dw nt,show realInclusion m.a=algebraMap ℂ K (m.a:ℂ) from rfl,
    show realInclusion m.lam=algebraMap ℂ K (m.lam:ℂ) from rfl]
  ring

theorem abc (r : Remaining) (rows : FieldRows h r) (nt : torque h≠0) :
    let w := W h
    let c := q68 h
    let x := X h
    let y := speed h
    let v := realInclusion m.a * uA h
    Tiny h (LeadA w c y v) ∧ Tiny h (LeadB w c x y (δ y) v) ∧ Tiny h (LeadC w c x y (δ y) v) := by
  obtain ⟨p,q⟩ := heads r rows nt
  rw [mul_assoc 12] at p
  rw [mul_assoc 20] at q
  refine ⟨q,p,?_⟩
  have err := (tinyW nt).mul (sub_mem
    (mul_mem (show (26:K)∈ringA h from natCast_mem _ 26) (memY h))
    (mul_mem (show (20:K)∈ringA h from natCast_mem _ 20) (lo h _ (memW h))))
  have f := tinyD nt q
  have dn (n : ℕ) : δ n = 0 := by simpa only [map_natCast] using δ.map_algebraMap (n:ℂ)
  have da : δ (realInclusion m.a)=0 := δ.map_algebraMap _
  have dc : δ (q68 h)=0 := by
    simp only [q68,Derivation.leibniz,Derivation.map_algebraMap,smul_zero,add_zero]
  simp only [map_sub,map_add,pow_two,Derivation.leibniz,smul_eq_mul,
    dc,da,du nt,show δ (26:K)=0 from dn 26,show δ (20:K)=0 from dn 20,
    show δ (10:K)=0 from dn 10,show δ (2:K)=0 from dn 2] at f
  convert f.sub err using 1
  unfold LeadC
  ring

end LiftAA
end QSR.Integration.Ord.AxisField.Lower

