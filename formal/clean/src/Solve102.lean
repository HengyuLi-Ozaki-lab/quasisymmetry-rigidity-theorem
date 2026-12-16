import Transport102
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 16600000
set_option maxRecDepth 16000

variable {O : ValuationSubring K}

def Solved102 (O : ValuationSubring K) (ρ E T V G : K) (t v g : ResidueField O) :=
  let B := V+T+G
  let b := v+t+g
  let P := V-1
  let M := 2*B+G*T+2*T*(T+1)
  Reduces O ((ρ*δ T-(-(1+T)*B+T*G))/E) (1+t) ∧
  Reduces O ((ρ*δ B-(-(1+T+2*P)*B))/E) (-b+2*g+t) ∧
  Reduces O ((ρ*δ G-(-(P+T)*G))/E) g ∧
  Reduces O (P*M/E) (-2*b*t-b+2*g*t-g+t^2-t-1)

theorem solve102 [CharZero (ResidueField O)] {ρ E T V U G F L C : K}
    {t v u g : ResidueField O}
    (nt : Reduces O T t) (nv : Reduces O V v) (ng : Reduces O G g)
    (nc : Reduces O C 1) (ne : E ≠ 0)
    (dt : ρ*δ T=U-T^2-(V-1)*T) (dv : ρ*δ V=F-(1+2*(V-1))*V)
    (du : ρ*δ U=L-(T+2*(V-1))*U) (dg : ρ*δ G=(-(V-1+T)+E*C)*G)
    (p : Reduces O ((V+2*T+U+G)/E) (1+t))
    (s : Reduces O ((F-L+V*T-U+G*V)/E) (-(4*v+5*t+2*u+1)))
    (f : Reduces O ((T*F+2*V*U+L)/E) ((4+3*t)*v))
    (dp : Reduces O (ρ*δ (V+2*T+U+G)/E)
      ((-(1+t)*(v+t+g)+t*g)+(1-(v-1))*(1+t)))
    (p0 : v+2*t+u+g=0) : Solved102 O ρ E T V G t v g := by
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have two : Reduces O 2 2 := by
    simpa only [one_add_one_eq_two] using (Reduces.one O).add (Reduces.one O)
  have five : Reduces O 5 5 := by
    convert (two.add two).add (Reduces.one O) using 1 <;> norm_num
  have six : Reduces O 6 6 := by
    convert five.add (Reduces.one O) using 1
  have dc : Reduces O (C*G) g := by simpa only [one_mul] using nc.mul ng
  have d0 : Reduces O (((F-(1+2*(V-1))*V) + 2*(U-T^2-(V-1)*T) +
      (L-(T+2*(V-1))*U) - (V-1+T)*G)/E)
      ((-(1+t)*(v+t+g)+t*g)+(1-(v-1))*(1+t)-g) := by
    have aux := dp.sub dc
    rw [map_add,map_add,map_add,show δ (2*T)=2*δ T by
      rw [show (2:K)=1+1 by norm_num,add_mul,one_mul,map_add,add_mul,one_mul],
      mul_add ρ,mul_add ρ,mul_add ρ,mul_left_comm ρ 2,dt,dv,du,dg] at aux
    convert aux using 1
    field_simp [ne]
    ring
  refine ⟨?_,?_,?_,?_⟩
  · rw [dt]
    convert p using 1
    ring
  · have q := ((d0.add s).add (((nt.add (two.mul nv)).sub (Reduces.one O)).mul p))
    have q' := (q.div two two_ne_zero).add dc
    rw [map_add,map_add,mul_add ρ,mul_add ρ,dv,dt,dg]
    convert q' using 1
    · field_simp [ne]
      ring
    · linear_combination p0
  · rw [dg]
    convert dc using 1
    field_simp [ne]
    ring
  · have m := ((((nt.pow 2).add ((two.mul nt).mul nv)).sub (two.mul nt)).add
        (six.mul nv)).sub five
    have q := (((((Reduces.one O).add nt).mul d0).add
      ((nt.sub (Reduces.one O)).mul s)).add (m.mul p)).sub (two.mul f)
    convert q.div two two_ne_zero using 1
    · ring
    · linear_combination (t-1)*p0

end QSR.Integration.Ord.AxisField.Lower

