import DriftGh
import ClockGh


noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastGh
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf FastGe FastGg FastGg.Taylor
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 150000000
set_option maxRecDepth 130000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {w x t : ℂ} {r : Remaining}
variable {s Z : K} {q : Params} {Xv Tv : ℕ → K} {p : Probe h O}
variable {d U V J : ℂ}

structure SmallGap (h : Ready u m) (O : ValuationSubring K) (x : K) : Prop where
  mem : x∈intrinsic h
  red : Reduces O x 0

theorem Run.gap (f : Run h O s w q Z Xv Tv) (a : K) (j : Curve) (b : ℂ)
    (mx : a∈intrinsic h) (r : Reduces O a (putConstant f.co b))
    (st : j.start q=b) : SmallGap h O (a-j.atK q s) := by
  have v := (j.near q f.co (as_member f.sm)).limit f.co f.sm
  rw [st] at v
  exact ⟨sub_mem mx (f.mem j),by simpa only [sub_self] using r.sub v⟩

theorem Run.gaps (f : Run h O s w q Z Xv Tv) :
    SmallGap h O (Xv 0-phase5.atK q s) ∧
    SmallGap h O (Tv 0-phase10.atK q s) ∧
    SmallGap h O (Z-phase4.atK q s) :=
  ⟨f.gap _ _ _ (f.mx 0) f.rx (start5 q),f.gap _ _ _ (f.mt 0) f.rt (start10 q),
    f.gap _ _ _ f.mz f.rz (start4 q)⟩

structure FirstPass (p : Probe h O) (s : K) (w d : ℂ) : Prop extends Weight p s w d where
  hi : d≠3
  lo : 16*d+3≠0
  low : d=9/16 → Reduces O (s^2*p.M) 0

theorem lower (g : FastGf.Seven h r O w x t) (f : Run h O s w q Z Xv Tv)
    (ds : δ s/s= -X h) {A B C : K}
    (da : SmallGap h O A) (db : SmallGap h O B) (dc : SmallGap h O C)
    (neg : ¬(tiny4 O s A ∧ tiny4 O s B ∧ tiny4 O s C)) :
    ∃ (p : Probe h O) (d U V J : ℂ), FirstPass p s w d ∧
      Drift p s A U ∧ Drift p s B V ∧ Drift p s C J ∧ ¬(U=0 ∧ V=0 ∧ J=0) := by
  obtain ⟨z,edge,nz,ma,mb,mc,sz⟩ := leading O s A B C neg
  have top : SmallGap h O z := by rcases edge with rfl|rfl|rfl;exact da;exact db;exact dc
  obtain ⟨l,pos,lt,rv,k⟩ := slope4 g f.sn f.ms ds top.mem nz top.red sz
  obtain ⟨Λ⟩ := projection g.st.base g.st.rx g.nx
  let p : Probe h O := ⟨g.co,g.st.base.tng.2.2.1,Λ,z⁻¹,inv_mem top.mem,(l:ℂ)*x⟩
  have M : p.M=z⁻¹ := rfl
  have b := p.fraction M nz top.red (by rw [neg_mul] at rv;exact rv)
  have tr (i : K) (m : i/z∈O) : Drift p s i (Λ.read (p.M*i)) := by
    refine ⟨b.dominated nz m,?_,rfl⟩
    rw [M,mul_assoc,mul_comm _ i,←div_eq_mul_inv]
    exact smulW1f f.sm m
  have ne : Λ.read (p.M*z)≠0 := by rw [M,inv_mul_cancel₀ nz,Λ.norm];exact one_ne_zero
  let d := (l:ℂ)*(7/16)
  have d0 : d=(((l*(7/16)):ℚ):ℂ) := by unfold d;push_cast;rfl
  refine ⟨p,d,_,_,_,?_,tr A ma,tr B mb,tr C mc,?_⟩
  · refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩
    · rw [M,←div_eq_mul_inv,pow_succ, mul_comm (s^4),mul_div_assoc]
      exact O.toSubring.mul_mem (as_member f.sm) sz
    · change (l:ℂ)*x=(l:ℂ)*(7/16)*w
      rw [g.scale,mul_assoc]
    · rw [d0];exact_mod_cast (show l*(7/16)≠2 by linarith)
    · rw [d0];exact_mod_cast (show l*(7/16)≠3 by linarith)
    · rw [d0];exact_mod_cast (show 16*(l*(7/16))+3≠0 by linarith)
    · intro h
      rw [d0] at h
      have e : ((l*(7/16):ℚ):ℂ)=((9/16:ℚ):ℂ) := by rw [h];norm_num
      have u : l*(7/16)=9/16 := by exact_mod_cast e
      rw [M,←div_eq_mul_inv];exact k (by linarith)
  rintro ⟨a,b,c⟩
  rcases edge with rfl|rfl|rfl
  · exact ne a
  · exact ne b
  · exact ne c
end QSR.Integration.Ord.AxisField.Lower.FastGh
