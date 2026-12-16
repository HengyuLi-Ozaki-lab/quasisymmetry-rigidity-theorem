import LiftJetsW1f
import TerminalW1f
import TransportW1f
import PenaltyW1f
import BoundW1f
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 440000000
set_option maxRecDepth 180000
attribute [local instance] czW1f
variable {O : ValuationSubring K} {E I : IntermediateField ℂ K}
variable {x s y z t u C a b k j V W R : K}

theorem jetmatchW1f (eq : u^2*(C^2+4*C+2)=8)
    (du : Df s u=u*C*(1+u^2/4)) (dc : Df s C= -C*(C+2))
    (dy : Df s y=y+z-2*y^2) (dz : Df s z=2*z+t-3*y*z)
    (d : Df s u=V+(3-y)*u) (dv : Df s V=W+(4-2*y)*V) (dw : Df s W=R+(5-3*y)*W) :
    V=vf1 u C y ∧ W=wf1 u C y z ∧ R=rf1 u C y z t := by
  obtain ⟨a,b,_⟩ := followW1f eq du dc dy dz
  have v : V=vf1 u C y := by unfold vf1;linear_combination du-d
  rw [v] at dv
  have w : W=wf1 u C y z := by linear_combination a-dv
  rw [w] at dw
  exact ⟨v,w,by linear_combination b-dw⟩

theorem normalW1f (inc : ∀ v∈E, v∈O) (lo : E ≤ I) (lg : ∀ v ∈ I, s * δ v / v ∈ O)
    (cl : ∀ v∈E, Df s v∈E)
    (ma : a∈E) (mb : b∈E) (mk : k∈E) (mj : j∈E) (mu : u∈E) (mc : C∈E)
    (mx : x∈I) (my : y∈I) (mz : z∈I) (oy : y∈O) (oz : z∈O) (ot : t∈O)
    (na : a≠0) (nk : k≠0) (nu : u≠0) (nc : C≠0) (np : C+2≠0) (n4 : 1+u^2/4≠0)
    (nx : x≠0) (se : Reduces O x⁻¹ 0)
    (eq : u^2*(C^2+4*C+2)=8) (da : Df s a=0) (db : Df s b=0) (dj : k^2*Df s j=u)
    (du : Df s u=u*C*(1+u^2/4)) (dc : Df s C= -C*(C+2)) (dk : Df s k=k)
    (dx : Df s x=x*y) (dy : Df s y=y+z-2*y^2) (dz : Df s z=2*z+t-3*y*z)
    (p : Reduces O (2*k*x*Pf1 u (vf1 u C y) (wf1 u C y z) y z+lf1 a b k j u C y z) 0)
    (g : Reduces O (12*a*k*x*Hf1 u (vf1 u C y) (wf1 u C y z) (rf1 u C y z t) y z t+
        Gf1 a b k j u (vf1 u C y) (wf1 u C y z) (rf1 u C y z t) y z t) 0) :
    C^2*b*k^4+a*(C+2)^2=0 := by
  have co : ConstantsIn O := fun z => inc _ (E.algebraMap_mem z)
  obtain ⟨mA,mF,mY,mZ,mT,mw,mq,mg⟩ := memW1f ma mb mk mj mu mc
  obtain ⟨_,_,dY,dZ⟩ := followW1f eq du dc dy dz
  have nA : Af1 a k u C≠0 := by
    unfold Af1
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) na) nk) nu) nc) n4
  have nq : 4*k*(4+u^2)≠0 := mul_ne_zero (mul_ne_zero (by norm_num) nk)
    (fun e => n4 (by linear_combination e/4))
  have tr := transportW1f co (inc _ ma) (inc _ mb) (inc _ mk) (inc _ mj) (inc _ mu) (inc _ mc)
    (NearW1f.same oy) (NearW1f.same oz) (NearW1f.same ot)
  obtain ⟨sy,mm,err,law⟩ := boundW1f inc eq dy dY mA nA mq nq (inc _ mg) oy
    (inc _ mY) se nx tr.1.l tr.2.l p g
  obtain ⟨py,pz,pt⟩ := liftJetsW1f lg my mz (lo mY) (lo mZ) oy oz ot
    (inc _ mY) (inc _ mZ) (inc _ mT) dy dz dY dZ sy
  have st := (transportW1f co (inc _ ma) (inc _ mb) (inc _ mk) (inc _ mj) (inc _ mu)
    (inc _ mc) py pz pt).2.d
  rw [responseW1f a b k j u C eq] at st
  have el := ssubW1f law st
  rw [add_sub_assoc,sub_sub_cancel] at el
  have dA : Df s (Af1 a k u C)=(3*(u^2/4*C)-1)*Af1 a k u C := by
    unfold Af1
    simp only [dmul1f,dadd1f,done1f,dnum72f,dpow1f,ddiv4f,du,dc,dk,da,Nat.cast_ofNat,
      show 2-1=1 by decide,pow_one]
    ring
  apply terminalW1f na nu np eq du dc dk da db dj
  exact penaltyW1f inc lo lg mA ma mF (cl _ mF) mw na mx my mY da dx dA
    (by unfold yf1;ring) sy mm err el

end QSR.Integration.Ord.AxisField.Lower
