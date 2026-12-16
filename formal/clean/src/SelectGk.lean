import WeightGk
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGk
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf FastGe
open FastGg.Taylor (Params Curve Frame Near Tilt Drift Small View point)
open FastGj (phase0 phase3 phase4 phase5 phase6 phase7 phase8 phase9 phase10 phase11 phase12 phase13 phase14 guide force fault2 fault3 fault4 fault5)
open FastGi (Run)
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 170000000
set_option maxRecDepth 155000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {s Z : K} {q : Params} {Xv Tv : ℕ → K} {p : Probe h O}
variable {d w U V J N A1 A2 A3 A4 A5 : ℂ}

open FastGh (SmallGap)

theorem choice (O : ValuationSubring K) (x : K) (nx : x≠0) (s : Finset K) :
    ∃ y : K, y≠0 ∧ x/y∈O ∧ (∀ z∈s, z/y∈O) ∧ (y=x ∨ y∈s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨x,nx,by rw [div_self nx];exact O.one_mem,by simp,Or.inl rfl⟩
  | @insert u s _ ih =>
    obtain ⟨y,ny,xy,all,eq⟩ := ih
    by_cases m : u/y∈O
    · refine ⟨y,ny,xy,?_,eq.imp_right Finset.mem_insert_of_mem⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl|t
      · exact m
      · exact all _ t
    · have nu : u≠0 := by
        intro z
        exact m (by rw [z,zero_div];exact O.zero_mem)
      have i := (O.mem_or_inv_mem (u/y)).resolve_left m
      rw [inv_div] at i
      have step (a : K) (h : a/y∈O) : a/u∈O := by
        have l := O.toSubring.mul_mem h i
        rwa [div_mul_div_cancel₀ ny] at l
      refine ⟨u,nu,step x xy,?_,Or.inr (Finset.mem_insert_self _ _)⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl|t
      · rw [div_self nu];exact O.one_mem
      · exact step _ (all _ t)


theorem gap (f : Run h O s w q Z Xv Tv) (a : K) (j : Curve) (b : ℂ)
    (mx : a∈intrinsic h) (r : Reduces O a (putConstant f.co b))
    (st : j.start q=b) : SmallGap h O (a-j.atK q s) := by
  have v := (j.near q f.co (as_member f.sm)).limit f.co f.sm
  rw [st] at v
  exact ⟨sub_mem mx (f.mem j),by simpa only [sub_self] using r.sub v⟩

theorem peak (f : Run h O s w q Z Xv Tv)
    {a b i j l m₀ n o : K} (ha : SmallGap h O a) (hb : SmallGap h O b) (hi : SmallGap h O i)
    (hj : SmallGap h O j) (hl : SmallGap h O l) (hm : SmallGap h O m₀)
    (hn : SmallGap h O n) (ho : SmallGap h O o) :
    ∃ (p : Probe h O) (d U V J A1 A2 A3 A4 A5 : ℂ), Weight p s w d ∧
      Drift p s a U ∧ Drift p s b V ∧ Drift p s i J ∧ Drift p s j A1 ∧ Drift p s l A2 ∧
      Drift p s m₀ A3 ∧ Drift p s n A4 ∧ Drift p s o A5 ∧
      (U=0 → V=0 → J=0 → A1=0 → A2=0 → A3=0 → A4=0 → A5=0 → p.M=(s^5)⁻¹) := by
  classical
  letI : CharZero (ResidueField O) := f.co.characteristic
  obtain ⟨y,ny,b5,dom,edge⟩ := choice O (s^5) (pow_ne_zero 5 f.sn) {a,b,i,j,l,m₀,n,o}
  simp only [Finset.mem_insert,Finset.mem_singleton] at edge dom
  have top : SmallGap h O y := by
    rcases edge with e|e|e|e|e|e|e|e|e <;> rw [e]
    · exact ⟨pow_mem f.ms _,by simpa only [zero_pow (by decide : 5≠0)] using f.sm.pow 5⟩
    · exact ha
    · exact hb
    · exact hi
    · exact hj
    · exact hl
    · exact hm
    · exact hn
    · exact ho
  have rz := f.base.tng.2.2.1 _ top.mem
  rw [one_mul] at rz
  have rv := Reduces.self (⟨_,rz⟩:O)
  obtain ⟨d0,pos,eq⟩ := f.base.strict top.mem ny top.red rv f.pole
  have nx : putConstant f.co (w/2)≠0 :=
    (map_ne_zero _).mpr (div_ne_zero f.nw (by norm_num))
  obtain ⟨Λ⟩ := projection f.base f.pole nx
  let d := (d0:ℂ)/2
  let p : Probe h O := ⟨f.co,f.base.tng.2.2.1,Λ,y⁻¹,inv_mem top.mem,d*w⟩
  have M : p.M=y⁻¹ := rfl
  have b0 := p.fraction M ny top.red (by
    change Reduces O (δ y/y) (putConstant f.co (-(d*w)))
    have u : -(d*w)= -(d0:ℂ)*(w/2) := by unfold d;ring
    rw [u,map_mul,map_neg,map_ratCast,←eq];exact rv)
  have tr (v : K) (m : v/y∈O) : Drift p s v (Λ.read (p.M*v)) := by
    refine ⟨b0.dominated ny m,?_,rfl⟩
    rw [M,mul_assoc,mul_comm _ v,←div_eq_mul_inv]
    exact smulW1f f.sm m
  have ne : Λ.read (p.M*y)≠0 := by rw [M,inv_mul_cancel₀ ny,Λ.norm];exact one_ne_zero
  have h5 : s^5*p.M∈O := by rwa [M,←div_eq_mul_inv]
  have nd : d≠0 := div_ne_zero (by exact_mod_cast pos.ne') (by norm_num)
  refine ⟨p,d,_,_,_,_,_,_,_,_,⟨h5,rfl,nd⟩,tr a (dom a (by tauto)),tr b (dom b (by tauto)),
     tr i (dom i (by tauto)),tr j (dom j (by tauto)),tr l (dom l (by tauto)),
     tr m₀ (dom m₀ (by tauto)),tr n (dom n (by tauto)),tr o (dom o (by tauto)),?_⟩
  intro u v w1 t x x1 x2 x3
  rcases edge with e|e|e|e|e|e|e|e|e
  · rw [M,e]
  all_goals rw [e] at ne;contradiction

theorem leading (f : Run h O s w q Z Xv Tv) (N : ℂ) :
    ∃ (p : Probe h O) (d U V J A1 A2 A3 A4 A5 : ℂ), Weight p s w d ∧
      Position p s q N Z Xv Tv U V J A1 A2 A3 A4 A5 := by
  have error (k : ℕ) (a : ℂ) (nz : k≠0) : SmallGap h O (mon s k a) := by
    have h := f.sm.pow k
    rw [zero_pow nz] at h
    exact ⟨mul_mem (pow_mem f.ms _) ((intrinsic _).algebraMap_mem _),smulW1f h (f.co _)⟩
  obtain ⟨p,d,U,V,J,A1,A2,A3,A4,A5,a,b,e,i,j,l,z,n,o,y⟩ := peak f
    (gap f _ _ _ (f.mx 0) f.rx (start5 q)) (gap f _ _ _ (f.mt 0) f.rt (start10 q))
    (gap f _ _ _ f.mz f.rz (start4 q)) (error 1 (error1 q N) (by decide))
    (error 2 (fault2.start q) (by decide)) (error 3 (fault3.start q) (by decide))
    (error 4 (fault4.start q) (by decide)) (error 5 (fault5.start q) (by decide))
  exact ⟨p,d,U,V,J,A1,A2,A3,A4,A5,a,b,e,i,j,l,z,n,o,y⟩

end QSR.Integration.Ord.AxisField.Lower.FastGk
