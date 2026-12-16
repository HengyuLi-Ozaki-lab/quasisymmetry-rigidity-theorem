import RingAA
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



variable {R : Subring K} {a b x y : K}

theorem Divides.zero (R : Subring K) (a b : K) : Divides R a b 0 :=
  ⟨0,zero_mem _,0,zero_mem _,by ring⟩
theorem Divides.left (R : Subring K) (a b : K) : Divides R a b a :=
  ⟨1,one_mem _,0,zero_mem _,by ring⟩
theorem Divides.right (R : Subring K) (a b : K) : Divides R a b b :=
  ⟨0,zero_mem _,1,one_mem _,by ring⟩

theorem Divides.mem (p : Divides R a b x) (ha : a ∈ R) (hb : b∈R) : x∈R := by
  obtain ⟨r,hr,s,hs,rfl⟩ := p
  exact add_mem (mul_mem ha hr) (mul_mem hb hs)

theorem Divides.add (p : Divides R a b x) (q : Divides R a b y) : Divides R a b (x+y) := by
  obtain ⟨r,hr,s,hs,rfl⟩ := p
  obtain ⟨t,ht,u,hu,rfl⟩ := q
  exact ⟨_,add_mem hr ht,_,add_mem hs hu,by ring⟩
theorem Divides.sub (p : Divides R a b x) (q : Divides R a b y) : Divides R a b (x-y) := by
  obtain ⟨r,hr,s,hs,rfl⟩ := p
  obtain ⟨t,ht,u,hu,rfl⟩ := q
  exact ⟨_,sub_mem hr ht,_,sub_mem hs hu,by ring⟩
theorem Divides.mul (p : Divides R a b x) (q : y∈R) : Divides R a b (x*y) := by
  obtain ⟨r,hr,s,hs,rfl⟩ := p
  exact ⟨_,mul_mem hr q,_,mul_mem hs q,by ring⟩
theorem Divides.smul (p : Divides R a b x) (q : y∈R) : Divides R a b (y*x) :=
  mul_comm x y ▸ p.mul q

abbrev Small (h : Ready u m) (x : K) := Divides (ringA h) (uA h) (vA h) x

theorem smallD (nt : torque h≠0) (p : Small h x) : Small h (δ x) := by
  obtain ⟨r,hr,s,hs,rfl⟩ := p
  have m2 : (2:K)∈ringA h := natCast_mem _ 2
  rw [map_add,Derivation.leibniz,Derivation.leibniz,du nt,dv nt]
  refine ⟨_,add_mem (stable nt _ hr) (mul_mem hr (sub_mem (memY h) (mul_mem m2 (memX h)))),
          _,add_mem (stable nt _ hs) (mul_mem hs (mul_mem m2 (sub_mem (memX h) (memY h)))),?_⟩
  simp only [smul_eq_mul]
  ring

def Lead (h : Ready u m) (z : K) := ∃ c∈FW1g h, Small h (z-c)
theorem Lead.coef (mx : x ∈ FW1g h) : Lead h x :=
  ⟨x,mx,by rw [sub_self];exact Divides.zero _ _ _⟩
theorem Lead.mem (p : Lead h x) : x∈ringA h := by
  obtain ⟨c,hc,p⟩ := p
  convert add_mem (p.mem (memU h) (memV h)) (lo h _ hc) using 1
  ring
theorem Lead.add (p : Lead h x) (q : Lead h y) : Lead h (x+y) := by
  obtain ⟨c,hc,p⟩ := p
  obtain ⟨d,hd,q⟩ := q
  exact ⟨_,add_mem hc hd,by convert p.add q using 1;ring⟩
theorem Lead.neg (p : Lead h x) : Lead h (-x) := by
  obtain ⟨c,hc,p⟩ := p
  exact ⟨_,neg_mem hc,by convert (Divides.zero _ _ _).sub p using 1;ring⟩
theorem Lead.mul (p : Lead h x) (q : Lead h y) : Lead h (x*y) := by
  have mx := p.mem
  obtain ⟨c,hc,p⟩ := p
  obtain ⟨d,hd,q⟩ := q
  exact ⟨_,mul_mem hc hd,by convert (p.mul (lo h _ hd)).add (q.smul mx) using 1;ring⟩
theorem of_small (p : Small h x) : Lead h x := ⟨0,zero_mem _,by rwa [sub_zero]⟩

theorem baseD (nt : torque h≠0) (mx : x∈FW1g h) : Lead h (δ x) := by
  refine IntermediateField.adjoin_induction ℂ (p:=fun z _ => Lead h (δ z)) ?_ ?_ ?_ ?_ ?_ mx
  · rintro _ ⟨i,rfl⟩
    fin_cases i
    change Lead h (δ (W h))
    rw [dw nt]
    exact (Lead.coef (sub_mem (neg_mem (memQ h)) (pow_mem (memW h) 2))).add
      (of_small ((Divides.left _ _ _).mul (dWtail h)))
  · intro a;rw [Derivation.map_algebraMap];exact Lead.coef (zero_mem _)
  · intro x y _ _ dx dy;rw [map_add];exact dx.add dy
  · intro x m dx
    rw [Derivation.leibniz_inv,smul_eq_mul,neg_mul]
    exact ((Lead.coef (pow_mem (inv_mem m) 2)).mul dx).neg
  · intro x y mx my dx dy
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact ((Lead.coef mx).mul dy).add ((Lead.coef my).mul dx)

theorem Lead.rate (p : Lead h x) (nt : torque h≠0) : Lead h (δ x) := by
  obtain ⟨c,hc,p⟩ := p
  have q := smallD nt p
  rw [map_sub] at q
  convert (of_small q).add (baseD nt hc) using 1
  ring

theorem split_of_heads (nt : torque h≠0) (mx : Lead h (X h)) (my : Lead h (speed h)) :
    Splits h (ringA h) := by
  have iter {z : K} (mz : Lead h z) (n : ℕ) : Lead h (δ^[n] z) := by
    induction n with
    | zero => exact mz
    | succ n ih => rw [Function.iterate_succ_apply'];exact ih.rate nt
  intro v mv
  change Built h v at mv
  induction mv with
  | coef c => exact Lead.coef c
  | u => exact of_small (Divides.left _ _ _)
  | v => exact of_small (Divides.right _ _ _)
  | x n => exact iter mx n
  | y n => exact iter my n
  | add _ _ a b => exact Lead.add a b
  | mul _ _ a b => exact Lead.mul a b
  | neg _ a => exact Lead.neg a

end LiftAA
end QSR.Integration.Ord.AxisField.Lower
