import FlowAHg
import MovesAHg

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastHhA
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf FastGe FastHgA FastHgA.Taylor
open FastGg (coord row5R row5H row5J row5R_small row5H_small row5J_small value check check_eq
  axisS axisX axisZ axisT env gaugeB gaugeD gaugeN seriesVec entries chart_read tiny)
open FastGg.Taylor (Small Frame trim Valid program Params point point_frame Curve Near seed rigid Drift Tilt View
  xCoeff tCoeff driftT slots eps scheme rateT xView tView)
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 130000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {w x t : ℂ} {r : Remaining}

variable {s Z : K} {q : Params} {Xv Tv : ℕ → K} {p : Probe h O}
variable {d U V J : ℂ}

structure Weight (p : Probe h O) (s : K) (w d : ℂ) : Prop where
  M5 : s^5*p.M∈O
  slope : p.ν=d*w
  good : d≠2

theorem derivative {u : K} (f : Run h O s w q Z Xv Tv) (a : Weight p s w d)
    (D : Drift p s u J) (m : u∈intrinsic h) :
    Drift p s (δ u/c w) (-d*J) := by
  have v := (D.derive m).factor (as_member f.sm) (Near.fixed O s w⁻¹)
  rw [a.slope,show -(d*w)*J*w⁻¹= -d*J by have := f.nw;field_simp;ring,
    show c w⁻¹=(c w)⁻¹ from map_inv₀ _ _,←div_eq_mul_inv] at v
  exact v

theorem shift {u : K} (f : Run h O s w q Z Xv Tv) (a : Weight p s w d)
    (q' : Curve) (m : u∈intrinsic h)
    (D : Drift p s (u-q'.atK q s) J) (M : Drift p s (Xv 0-phase5.atK q s) U) :
    Drift p s (δ u/c w+phase5.atK q s*q'.rate.atK q s) (-d*J) := by
  have z := derivative f a D (sub_mem m (f.mem q'))
  have rm := q'.rate.near q f.co (as_member f.sm)
  rw [q'.flat] at rm
  have b := z.sub (M.factor (as_member f.sm) rm)
  rw [mul_zero,sub_zero,map_sub,q'.derivative q f.ds] at b
  have nw : c w≠0 := (map_ne_zero _).mpr f.nw
  convert b using 1
  field_simp
  ring

theorem xStep (f : Run h O s w q Z Xv Tv) (a : Weight p s w d)
    (M : Drift p s (Xv 0-phase5.atK q s) U) (i : ℕ) (z y : Curve)
    (e : Small O s (y.atK q s+phase5.atK q s*z.rate.atK q s))
    (D : Drift p s (Xv i-z.atK q s) J) :
    Drift p s (Xv (i+1)-y.atK q s) (-d*J) := by
  have v := (shift f a z (f.mx i) D M).sub
    (Drift.negligible p f.sn (as_member f.sm) a.M5 e)
  rw [f.dx i,mul_div_cancel_left₀ _ ((map_ne_zero _).mpr f.nw),sub_zero,
    add_sub_add_right_eq_sub] at v
  exact v

theorem tStep (f : Run h O s w q Z Xv Tv) (a : Weight p s w d)
    (M : Drift p s (Xv 0-phase5.atK q s) U) (i : ℕ) (z y : Curve)
    (e : Small O s (y.atK q s+phase5.atK q s*(z.rate.atK q s-z.atK q s)))
    (S : z.start q=(7/16)^i)
    (D : Drift p s (Tv i-z.atK q s) J) :
    Drift p s (Tv (i+1)-y.atK q s) ((7/16-d)*J+(7/16)^i*U) := by
  have ms := as_member f.sm
  have x0 : Tilt p s (Xv 0) (phase5.atK q s) (7/16) U :=
    ⟨by rw [←start5 q];exact phase5.near q f.co ms,M⟩
  have t0 : Tilt p s (Tv i) (z.atK q s) ((7/16)^i) J :=
    ⟨by rw [←S];exact z.near q f.co ms,D⟩
  have v := ((shift f a z (f.mt i) D M).add (x0.mul t0 ms).drift).sub
    (Drift.negligible p f.sn ms a.M5 e)
  rw [f.dt i,mul_div_cancel_left₀ _ ((map_ne_zero _).mpr f.nw)] at v
  convert v using 1 <;> ring

theorem zZero (f : Run h O s w q Z Xv Tv) (a : Weight p s w d)
    (M : Drift p s (Xv 0-phase5.atK q s) U)
    (T : Drift p s (Tv 0-phase10.atK q s) V)
    (D : Drift p s (Z-phase4.atK q s) J) : J=0 := by
  have ms := as_member f.sm
  have z0 : Tilt p s Z (phase4.atK q s) 1 J :=
    ⟨by rw [←start4 q];exact phase4.near q f.co ms,D⟩
  have nz : Near O s (2*s) 0 := ⟨2,by simpa only [map_ofNat] using f.co 2,by
    rw [show c 0=0 from map_zero _,zero_add,mul_comm]⟩
  have sh := ((shift f a phase4 f.mz D M).add (z0.mul z0 ms).drift).add (T.factor ms nz)
  rw [f.dz,mul_div_cancel_left₀ _ ((map_ne_zero _).mpr f.nw)] at sh
  have y := moveZ f.frame
  have e : phase0.atK q s=s := by
    change s/((1:ℕ):K)=s
    rw [Nat.cast_one,div_one]
  rw [e] at y
  have z := sh.sub (Drift.negligible p f.sn ms a.M5 y)
  have b : Drift p s 0 ((2-d)*J) := by convert z using 1 <;> ring
  have k := b.value
  rw [mul_zero,map_zero] at k
  exact (mul_eq_zero.mp k.symm).resolve_left (sub_ne_zero.mpr (Ne.symm a.good))

end QSR.Integration.Ord.AxisField.Lower.FastHhA
end

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastHhA
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf FastGe FastHgA FastHgA.Taylor
open FastGg (coord row5R row5H row5J row5R_small row5H_small row5J_small value check check_eq
  axisS axisX axisZ axisT env gaugeB gaugeD gaugeN seriesVec entries chart_read tiny)
open FastGg.Taylor (Small Frame trim Valid program Params point point_frame Curve Near seed rigid Drift Tilt View
  xCoeff tCoeff driftT slots eps scheme rateT xView tView)
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 130000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {w x t : ℂ} {r : Remaining}
variable {s Z : K} {q : Params} {Xv Tv : ℕ → K} {p : Probe h O}
variable {d U V J : ℂ}

noncomputable def readings (q : Params) (s Z : K) (Xv Tv : ℕ → K) :=
  seriesVec s (c q.B) (c q.D) (c q.N) Z Xv Tv

noncomputable def ideal (q : Params) (s : K) (i : ℕ) := (guide i).atK q s

theorem first (q : Params) (s : K) (d U V : ℂ) (p : Probe h O) (Z : K) (Xv Tv : ℕ → K)
    (i : ℕ) (hi : i<4) :
    View p s (slots q d U V) (readings q s Z Xv Tv i) (ideal q s i) (scheme i) := by
  have nz := FastGg.Taylor.nz q d U V
  have at1 (z : K) : z/((1:ℕ):K)=z := by rw [Nat.cast_one,div_one]
  interval_cases i
  · change View _ _ _ s (s/((1:ℕ):K)) (.lit 0)
    rw [at1]
    exact ⟨0,0,Tilt.exactBase p (Near.same _ _),
      by simpa only [Nat.cast_zero] using Correct.lit (slots q d U V) 0,
      by simpa only [Nat.cast_zero] using Correct.lit (slots q d U V) 0⟩
  · change View _ _ _ (c q.B) (c q.B/((1:ℕ):K)) (.ofTerms (.atom 3) (.lit 0))
    rw [at1]
    apply View.terms nz
    change Tilt _ _ _ _ q.B ((0:ℕ):ℂ)
    rw [Nat.cast_zero]
    exact Tilt.exactBase p (Near.fixed _ _ _)
  · change View _ _ _ (c q.D) (c q.D/((1:ℕ):K)) (.ofTerms (.atom 4) (.lit 0))
    rw [at1]
    apply View.terms nz
    change Tilt _ _ _ _ q.D ((0:ℕ):ℂ)
    rw [Nat.cast_zero]
    exact Tilt.exactBase p (Near.fixed _ _ _)
  · change View _ _ _ (c q.N) (c q.N/((1:ℕ):K)) (.ofTerms (.atom 5) (.lit 0))
    rw [at1]
    apply View.terms nz
    change Tilt _ _ _ _ q.N ((0:ℕ):ℂ)
    rw [Nat.cast_zero]
    exact Tilt.exactBase p (Near.fixed _ _ _)

theorem comparisons (f : Run h O s w q Z Xv Tv) (a : Weight p s w d)
    (M : Drift p s (Xv 0-phase5.atK q s) U)
    (T : Drift p s (Tv 0-phase10.atK q s) V)
    (D : Drift p s (Z-phase4.atK q s) 0) :
    ∀ i, View p s (slots q d U V) (readings q s Z Xv Tv i) (ideal q s i) (scheme i) := by
  intro i
  by_cases k : i<4
  · exact first _ _ _ _ _ _ _ _ _ i k
  have ms := as_member f.sm
  have neX (i : ℕ) (q' : Curve) (a0 : q'.start q=(if i=0 then 7/16 else 0))
      (D : Drift p s (Xv i-q'.atK q s) ((-d)^i*U)) :
      View p s (slots q d U V) (Xv i) (q'.atK q s) (xCoeff i) :=
    xView q V i ⟨by rw [←a0];exact q'.near q f.co ms,D⟩
  have neT (i : ℕ) (q' : Curve) (a0 : q'.start q=(7/16)^i)
      (D : Drift p s (Tv i-q'.atK q s) (rateT d U V i)) :
      View p s (slots q d U V) (Tv i) (q'.atK q s) (tCoeff i) :=
    tView q d U V i ⟨by rw [←a0];exact q'.near q f.co ms,D⟩
  have x1 := xStep f a M 0 phase5 phase6 (moveX0 f.frame) M
  have x2 := xStep f a M 1 phase6 phase7 (moveX1 f.frame) x1
  have x3 := xStep f a M 2 phase7 phase8 (moveX2 f.frame) x2
  have x4 := xStep f a M 3 phase8 phase9 (moveX3 f.frame) x3
  have h0 : phase10.start q=(7/16)^0 := by rw [pow_zero,start10]
  have h1 : phase11.start q=(7/16)^1 := by rw [pow_one,start11]
  have h2 : phase12.start q=(7/16)^2 := by rw [start12];norm_num
  have h3 : phase13.start q=(7/16)^3 := by rw [start13];norm_num
  have h4 : phase14.start q=(7/16)^4 := by rw [start14];norm_num
  have t1 := tStep f a M 0 phase10 phase11 (moveT0 f.frame) h0 T
  have t2 := tStep f a M 1 phase11 phase12 (moveT1 f.frame) h1 t1
  have t3 := tStep f a M 2 phase12 phase13 (moveT2 f.frame) h2 t2
  have t4 := tStep f a M 3 phase13 phase14 (moveT3 f.frame) h3 t3
  by_cases j : i≤13
  · have l : 4 ≤ i := by omega
    interval_cases i
    · change View _ _ _ Z (phase4.atK q s) (.lit 1)
      have t : Tilt p s Z (phase4.atK q s) 1 0 :=
        ⟨by rw [←start4 q];exact phase4.near q f.co ms,D⟩
      exact ⟨1,0,t,by simpa only [Nat.cast_one] using Correct.lit (slots q d U V) 1,
        by simpa only [Nat.cast_zero] using Correct.lit (slots q d U V) 0⟩
    · exact neX 0 phase5 (start5 q) (by simpa only [pow_zero,one_mul] using M)
    · exact neX 1 phase6 (start6 q) (by simpa only [pow_one] using x1)
    · exact neX 2 phase7 (start7 q) (by rw [show (-d)^2*U= -d*(-d*U) by ring];exact x2)
    · exact neX 3 phase8 (start8 q) (by rw [show (-d)^3*U= -d*(-d*(-d*U)) by ring];exact x3)
    · exact neX 4 phase9 (start9 q) (by rw [show (-d)^4*U= -d*(-d*(-d*(-d*U))) by ring];exact x4)
    · exact neT 0 phase10 h0 T
    · exact neT 1 phase11 h1 t1
    · exact neT 2 phase12 h2 t2
    · exact neT 3 phase13 h3 t3
  unfold readings seriesVec ideal guide scheme
  repeat' rw [if_neg (by omega)]
  exact neT 4 phase14 h4 t4

end QSR.Integration.Ord.AxisField.Lower.FastHhA
end

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastHhA
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf FastGe FastHgA FastHgA.Taylor
open FastGg (coord row5R row5H row5J row5R_small row5H_small row5J_small value check check_eq
  axisS axisX axisZ axisT env gaugeB gaugeD gaugeN seriesVec entries chart_read tiny)
open FastGg.Taylor (Small Frame trim Valid program Params point point_frame Curve Near seed rigid Drift Tilt View
  xCoeff tCoeff driftT slots eps scheme rateT xView tView)
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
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

theorem lower (g : FastTc.Seven h r O w x t) (f : Run h O s w q Z Xv Tv)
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
end QSR.Integration.Ord.AxisField.Lower.FastHhA
end

noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.FastHhA
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Time0s Time0t EndW0r FaceZ PackT FastGf FastGe FastHgA FastHgA.Taylor
open FastGg (coord row5R row5H row5J row5R_small row5H_small row5J_small value check check_eq
  axisS axisX axisZ axisT env gaugeB gaugeD gaugeN seriesVec entries chart_read tiny)
open FastGg.Taylor (Small Frame trim Valid program Params point point_frame Curve Near seed rigid Drift Tilt View
  xCoeff tCoeff driftT slots eps scheme rateT xView tView)
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 900000000
set_option maxRecDepth 130000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K}
variable {w x t : ℂ} {r : Remaining}
variable {s Z : K} {q : Params} {Xv Tv : ℕ → K} {p : Probe h O}
variable {d U V J : ℂ}

theorem fifth {u v : K} (sn : s≠0) (sm : s∈O) (m : p.M=(s^5)⁻¹)
    (dr : p.drift=v*(s*p.M)) (mv : v∈O) (a : tiny4 O s u) :
    Drift p s u (p.Λ.read (p.M*u)) := by
  have b : Reduces O (s*p.M*u) 0 := by
    unfold tiny4 at a
    convert a using 1
    rw [m];field_simp <;> ring
  have t : Reduces O u 0 := by
    convert smulW1f a (O.pow_mem sm 4) using 1
    rw [div_mul_cancel₀ _ (pow_ne_zero _ sn)]
  refine ⟨⟨t,?_,?_⟩,b,rfl⟩
  · convert smulW1f b (O.toSubring.mul_mem (O.pow_mem sm 3) (as_member a)) using 1
    rw [m];field_simp <;> ring
  · rw [dr,mul_assoc, mul_comm v];exact smulW1f b mv

theorem upperProbe (g : FastTc.Seven h r O w x t) (f : Run h O s w q Z Xv Tv)
    (ms : tiny4 O s (Xv 0-phase5.atK q s))
    (mt : tiny4 O s (Tv 0-phase10.atK q s))
    (mz : tiny4 O s (Z-phase4.atK q s)) :
    ∃ (p : Probe h O) (U V J : ℂ), Weight p s w (35/16) ∧ p.M=(s^5)⁻¹ ∧
      Drift p s (Xv 0-phase5.atK q s) U ∧
      Drift p s (Tv 0-phase10.atK q s) V ∧
      Drift p s (Z-phase4.atK q s) J := by
  obtain ⟨Λ⟩ := projection g.st.base g.st.rx g.nx
  let p : Probe h O := ⟨g.co,g.st.base.tng.2.2.1,Λ,(s^5)⁻¹,inv_mem (pow_mem f.ms 5),(35/16)*w⟩
  have m : p.M=(s^5)⁻¹ := rfl
  have mem := as_member f.sm
  have sn := f.sn
  have u : Near O s (Xv 0) (7/16) := by
    have a := phase5.near q f.co mem
    rw [start5] at a
    obtain ⟨v,nv,hv⟩ := a
    refine ⟨v+s^3*((Xv 0-phase5.atK q s)/s^4),
      O.toSubring.add_mem nv (O.toSubring.mul_mem (O.pow_mem mem 3) (as_member ms)),?_⟩
    rw [hv]
    field_simp
    ring
  obtain ⟨v,nv,hv⟩ := u
  have i : 5*c w*v∈O := O.toSubring.mul_mem (O.toSubring.mul_mem
    (by simpa only [map_ofNat] using f.co 5) (f.co w)) nv
  have d : p.drift=5*c w*v*(s*p.M) := by
    unfold Probe.drift
    have i : c p.ν=35/16*c w := by
      change c (35/16*w)=_
      unfold c;rw [map_mul,map_div₀,map_ofNat,map_ofNat]
    rw [m,Derivation.leibniz_inv,smul_eq_mul,Derivation.leibniz_pow,nsmul_eq_mul,
      smul_eq_mul,f.ds,i,hv,show c (7/16)=7/16 from by unfold c;rw [map_div₀,map_ofNat,map_ofNat]]
    norm_num
    field_simp
    ring
  refine ⟨p,_,_,_,⟨?_,rfl,by norm_num⟩,m,fifth sn mem m d i ms,
    fifth sn mem m d i mt,fifth sn mem m d i mz⟩
  rw [m,mul_inv_cancel₀ (pow_ne_zero _ sn)]
  exact O.one_mem

end QSR.Integration.Ord.AxisField.Lower.FastHhA
end
