import CoordSte
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.StationaryStrong
open QSR.Target QSR.LocalJet Third IsLocalRing Fast PackT
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1100000000
set_option maxRecDepth 148000
attribute [local instance] czW1f
variable {Ω : Set V} {B u : Target.Field} {Ψ : Scalar} {m : Mark Ω B Ψ}
variable {h : Ready u m} {O : ValuationSubring K} {co : ConstantsIn O}

open Time0s Time0t EndW0r FaceZ Spectrum0x TraceGa
namespace Flat
section

noncomputable def grid (x T t a b l k0 p r0 v : K) (i : ℕ) : K :=
  if i=1 then x else
  if i=3 then T else
  if i=4 then t else
  if i=5 then a else
  if i=6 then b else
  if i=7 then l else
  if i=8 then k0 else
  if i=9 then p else
  if i=10 then r0 else
  if i=11 then v else
  1

variable {x T t a b l k0 p r0 v : K}
noncomputable def readJet (x T t a b l k0 p r0 v : K) (i : ℕ) : K :=
  if i=0 then (((a*b)*(x^2))/2) else
  if i=1 then a else
  if i=2 then b else
  if i=3 then l else
  if i=4 then k0 else
  if i=5 then p else
  if i=6 then 0 else
  if i=7 then r0 else
  if i=8 then (((a*b)/2)*((x-t)*T)) else
  if i=9 then (((a*b)/2)*(H x t T)) else
  if i=10 then ((((a*b)/2)^2)*(xOne x t T (a*b))) else
  if i=11 then ((((a*b)/2)^3)*(xTwo x t T (a*b))) else
  if i=12 then (((a*b)/2)*((v*(x^2))+(tauAmp (a*b) b t))) else
  if i=13 then ((((a*b)/2)^2)*(((-2)*(tauAmp (a*b) b t))*(H x t T))) else
  if i=14 then ((((a*b)/2)^3)*(((((-2)*x)*(tauAmp (a*b) b t))*(H1 x t T (a*b)))+((8*(tauAmp (a*b) b t))*((H x t T)^2)))) else
  0

theorem jetAt (i : ℕ) : FastGg.value (grid x T t a b l k0 p r0 v) (modelCoord i) =
    readJet x T t a b l k0 p r0 v i := by
  by_cases n : i≤14
  · interval_cases i
    · change (((a*b)*(x^2))/((2:ℕ):K))=(((a*b)*(x^2))/2)
      simp only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
      <;> rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · change ((0:ℕ):K)=0
      simp only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
    · rfl
    · change (((a*b)/((2:ℕ):K))*((x-t)*T))=(((a*b)/2)*((x-t)*T))
      simp only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
      <;> rfl
    · change (((a*b)/((2:ℕ):K))*((((((x^2)+((((2:ℕ):K)-t)*x))+t)+((2:ℕ):K))*T)/((2:ℕ):K)))=(((a*b)/2)*(H x t T))
      simp only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
      <;> rfl
    · change ((((a*b)/((2:ℕ):K))^2)*((x*(((((((((2:ℕ):K)*x)+((2:ℕ):K))-t)*((((((x^2)+((((2:ℕ):K)-t)*x))+t)+((2:ℕ):K))*T)/((2:ℕ):K)))*T)+(((((x^2)+((((2:ℕ):K)-t)*x))+t)+((2:ℕ):K))*((((a*b)*((((-((2:ℕ):K))*x)+((4:ℕ):K))-(((2:ℕ):K)*t)))*((((x^2)+((((2:ℕ):K)-t)*x))+t)+((2:ℕ):K)))/((8:ℕ):K))))/((2:ℕ):K)))-(((2:ℕ):K)*(((((((x^2)+((((2:ℕ):K)-t)*x))+t)+((2:ℕ):K))*T)/((2:ℕ):K))^2))))=((((a*b)/2)^2)*(xOne x t T (a*b)))
      simp only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
      <;> rfl
    · change ((((a*b)/((2:ℕ):K))^3)*((((x^2)*((((((((2:ℕ):K)*(((((((x^2)+((((2:ℕ):K)-t)*x))+t)+((2:ℕ):K))*T)/((2:ℕ):K))^2))*T)+(((((((2:ℕ):K)*x)+((2:ℕ):K))-t)*(((((((((2:ℕ):K)*x)+((2:ℕ):K))-t)*((((((x^2)+((((2:ℕ):K)-t)*x))+t)+((2:ℕ):K))*T)/((2:ℕ):K)))*T)+(((((x^2)+((((2:ℕ):K)-t)*x))+t)+((2:ℕ):K))*((((a*b)*((((-((2:ℕ):K))*x)+((4:ℕ):K))-(((2:ℕ):K)*t)))*((((x^2)+((((2:ℕ):K)-t)*x))+t)+((2:ℕ):K)))/((8:ℕ):K))))/((2:ℕ):K)))*T))+(((((2:ℕ):K)*(((((2:ℕ):K)*x)+((2:ℕ):K))-t))*((((((x^2)+((((2:ℕ):K)-t)*x))+t)+((2:ℕ):K))*T)/((2:ℕ):K)))*((((a*b)*((((-((2:ℕ):K))*x)+((4:ℕ):K))-(((2:ℕ):K)*t)))*((((x^2)+((((2:ℕ):K)-t)*x))+t)+((2:ℕ):K)))/((8:ℕ):K))))+(((((x^2)+((((2:ℕ):K)-t)*x))+t)+((2:ℕ):K))*(((a*b)*(((-(((2:ℕ):K)*((((((x^2)+((((2:ℕ):K)-t)*x))+t)+((2:ℕ):K))*T)/((2:ℕ):K))))*((((x^2)+((((2:ℕ):K)-t)*x))+t)+((2:ℕ):K)))+(((((-((2:ℕ):K))*x)+((4:ℕ):K))-(((2:ℕ):K)*t))*((((((2:ℕ):K)*x)+((2:ℕ):K))-t)*((((((x^2)+((((2:ℕ):K)-t)*x))+t)+((2:ℕ):K))*T)/((2:ℕ):K))))))/((8:ℕ):K))))/((2:ℕ):K)))-(((((7:ℕ):K)*x)*((((((x^2)+((((2:ℕ):K)-t)*x))+t)+((2:ℕ):K))*T)/((2:ℕ):K)))*(((((((((2:ℕ):K)*x)+((2:ℕ):K))-t)*((((((x^2)+((((2:ℕ):K)-t)*x))+t)+((2:ℕ):K))*T)/((2:ℕ):K)))*T)+(((((x^2)+((((2:ℕ):K)-t)*x))+t)+((2:ℕ):K))*((((a*b)*((((-((2:ℕ):K))*x)+((4:ℕ):K))-(((2:ℕ):K)*t)))*((((x^2)+((((2:ℕ):K)-t)*x))+t)+((2:ℕ):K)))/((8:ℕ):K))))/((2:ℕ):K))))+(((8:ℕ):K)*(((((((x^2)+((((2:ℕ):K)-t)*x))+t)+((2:ℕ):K))*T)/((2:ℕ):K))^3))))=((((a*b)/2)^3)*(xTwo x t T (a*b)))
      simp only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
      <;> rfl
    · change (((a*b)/((2:ℕ):K))*((v*(x^2))+((((a*b)*b)*((((27:ℕ):K)*t)+((14:ℕ):K)))/((8:ℕ):K))))=(((a*b)/2)*((v*(x^2))+(tauAmp (a*b) b t)))
      simp only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
      <;> rfl
    · change ((((a*b)/((2:ℕ):K))^2)*(((-((2:ℕ):K))*((((a*b)*b)*((((27:ℕ):K)*t)+((14:ℕ):K)))/((8:ℕ):K)))*((((((x^2)+((((2:ℕ):K)-t)*x))+t)+((2:ℕ):K))*T)/((2:ℕ):K))))=((((a*b)/2)^2)*(((-2)*(tauAmp (a*b) b t))*(H x t T)))
      simp only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
      <;> rfl
    · change ((((a*b)/((2:ℕ):K))^3)*(((((-((2:ℕ):K))*x)*((((a*b)*b)*((((27:ℕ):K)*t)+((14:ℕ):K)))/((8:ℕ):K)))*(((((((((2:ℕ):K)*x)+((2:ℕ):K))-t)*((((((x^2)+((((2:ℕ):K)-t)*x))+t)+((2:ℕ):K))*T)/((2:ℕ):K)))*T)+(((((x^2)+((((2:ℕ):K)-t)*x))+t)+((2:ℕ):K))*((((a*b)*((((-((2:ℕ):K))*x)+((4:ℕ):K))-(((2:ℕ):K)*t)))*((((x^2)+((((2:ℕ):K)-t)*x))+t)+((2:ℕ):K)))/((8:ℕ):K))))/((2:ℕ):K)))+((((8:ℕ):K)*((((a*b)*b)*((((27:ℕ):K)*t)+((14:ℕ):K)))/((8:ℕ):K)))*(((((((x^2)+((((2:ℕ):K)-t)*x))+t)+((2:ℕ):K))*T)/((2:ℕ):K))^2))))=((((a*b)/2)^3)*(((((-2)*x)*(tauAmp (a*b) b t))*(H1 x t T (a*b)))+((8*(tauAmp (a*b) b t))*((H x t T)^2))))
      simp only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
      <;> rfl
  simp only [modelCoord,readJet,if_neg (show i≠0 by omega),if_neg (show i≠1 by omega),if_neg (show i≠2 by omega),if_neg (show i≠3 by omega),if_neg (show i≠4 by omega),if_neg (show i≠5 by omega),if_neg (show i≠6 by omega),if_neg (show i≠7 by omega),if_neg (show i≠8 by omega),if_neg (show i≠9 by omega),if_neg (show i≠10 by omega),if_neg (show i≠11 by omega),if_neg (show i≠12 by omega),if_neg (show i≠13 by omega),if_neg (show i≠14 by omega)]
  exact Nat.cast_zero

theorem item0 : FastGg.value (grid x T t a b l k0 p r0 v) eq0 = ((T^2)-(((a*b)/2)*(M x t))) := by
  change ((T^2)-(((a*b)/((2:ℕ):K))*((((-(x^2))+((((4:ℕ):K)-(((2:ℕ):K)*t))*x))-t)-((2:ℕ):K))))=((T^2)-(((a*b)/2)*(M x t)))
  simp only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  <;> rfl

theorem item1 : FastGg.value (grid x T t a b l k0 p r0 v) eq1 = (((t^2)-(3*t))-2) := by
  change (((t^2)-(((3:ℕ):K)*t))-((2:ℕ):K))=(((t^2)-(3*t))-2)
  simp only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  <;> rfl

theorem item2 : FastGg.value (grid x T t a b l k0 p r0 v) eq2 = (((a*(b^3))*((17*t)+10))-8) := by
  change (((a*(b^3))*((((17:ℕ):K)*t)+((10:ℕ):K)))-((8:ℕ):K))=(((a*(b^3))*((17*t)+10))-8)
  simp only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  <;> rfl

theorem item3 : FastGg.value (grid x T t a b l k0 p r0 v) eq3 = (((-b)*((a*b)^8))*((144743*t)+81286)) := by
  change (((-b)*((a*b)^8))*((((144743:ℕ):K)*t)+((81286:ℕ):K)))=(((-b)*((a*b)^8))*((144743*t)+81286))
  simp only [Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat]
  <;> rfl


end

section

variable {x T t a b l k0 p r0 v : K}

theorem Conic.relation (g : Conic h x t T) :
    realInclusion m.a * realInclusion m.b^3 * (17*t+10) - 8=0 := by
  let a := realInclusion m.a
  let b := realInclusion m.b
  have na : a≠0 := (map_ne_zero realInclusion).mpr m.a_ne
  have nc : a*b≠0 := nz h
  have e : 2*(4*a^2/(a*b)^3)=t^2*(t+2) := g.atn
  rw [←mul_div_assoc,div_eq_iff (pow_ne_zero _ nc)] at e
  change a*b^3*(17*t+10)-8=0
  apply mul_left_cancel₀ (pow_ne_zero 2 na)
  linear_combination -e-(a*b)^3*(t+5)*g.qt

theorem weigh (g : Conic h x t T) (i : ℕ) (y u : K)
    (e : x^(2*i)*y=u) : U₀ h^i*y=(q68 h/2)^i*u := by
  rw [g.k2,←e,pow_mul]
  rw [show q68 h*x^2/2=q68 h/2*x^2 by ring,mul_pow,mul_assoc]

theorem Conic.slot (g : Conic h x t T) (r : Remaining) (q : r.p₂ 1=0) :
    ∃ c : ℝ, readJet x T t (realInclusion m.a) (realInclusion m.b) (realInclusion m.lam)
      (realInclusion r.K₀) (realInclusion (r.p₂ 0)) (realInclusion (r.p₂ 2)) (realInclusion c)=
      fun i=>readW0q h r (regCoord i) := by
  obtain ⟨c,ec,fc,jc⟩ := g.torque
  refine ⟨c,?_⟩
  funext i
  by_cases u : i≤14
  · interval_cases i
    · exact g.k2.symm
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · change 0=realInclusion (r.p₂ 1)
      rw [q,map_zero]
    · rfl
    · have z := weigh g 1 _ _ g.we
      rw [pow_one (q68 h/2)] at z;exact z.symm
    · have z := weigh g 1 _ _ g.Xeq
      rw [pow_one (q68 h/2)] at z;exact z.symm
    · exact (weigh g 2 _ _ g.Xone).symm
    · exact (weigh g 3 _ _ g.Xtwo).symm
    · have z := weigh g 1 _ _ ec
      rw [pow_one (q68 h/2)] at z;exact z.symm
    · exact (weigh g 2 _ _ fc).symm
    · exact (weigh g 3 _ _ jc).symm
  simp only [regCoord,readJet,if_neg (show i≠0 by omega),if_neg (show i≠1 by omega),if_neg (show i≠2 by omega),if_neg (show i≠3 by omega),if_neg (show i≠4 by omega),if_neg (show i≠5 by omega),if_neg (show i≠6 by omega),if_neg (show i≠7 by omega),if_neg (show i≠8 by omega),if_neg (show i≠9 by omega),if_neg (show i≠10 by omega),if_neg (show i≠11 by omega),if_neg (show i≠12 by omega),if_neg (show i≠13 by omega),if_neg (show i≠14 by omega)]
  exact (Nat.cast_zero).symm

theorem Conic.realized (g : Conic h x t T) (r : Remaining) (rows : FieldRows h r)
    (q : r.p₂ 1=0) :
    ∃ c : ℝ, regR.read (readJet x T t (realInclusion m.a) (realInclusion m.b)
      (realInclusion m.lam) (realInclusion r.K₀) (realInclusion (r.p₂ 0))
      (realInclusion (r.p₂ 2)) (realInclusion c))=0 := by
  obtain ⟨c,e⟩ := g.slot r q
  exact ⟨c,by rw [e];exact fromR r rows⟩

end

section

variable {x u0 u1 u2 u3 p : K}
theorem c_mem (co : ConstantsIn O) (d : δ p=0) : p∈O := by
  obtain ⟨a,rfl⟩ := (constant_iff _).mp d
  exact co a

theorem peel (co : ConstantsIn O) (sm : Reduces O x 0) (nx : x≠0)
    (d : δ u0=0) (ip : p∈O) (e : u0+x*p=0) : u0=0 ∧ p=0 := by
  obtain ⟨a,rfl⟩ := (constant_iff _).mp d
  have v := (co.specialize a).add (smulW1f sm ip)
  rw [e,add_zero] at v
  have z := v.unique (Reduces.zero _)
  have k := (map_eq_zero_iff _ (putConstant co).injective).mp z
  rw [k,map_zero,zero_add] at e
  exact ⟨by rw [k,map_zero],(mul_eq_zero.mp e).resolve_left nx⟩

theorem cubic (co : ConstantsIn O) (sm : Reduces O x 0) (nx : x≠0)
    (d0 : δ u0=0) (d1 : δ u1=0) (d2 : δ u2=0) (d3 : δ u3=0)
    (ip : p∈O) (e : u0+x*(u1+x*(u2+x*(u3+x*p)))=0) : u3=0 := by
  have i := as_member sm
  have p2 := sum (c_mem co d3) (prod i ip)
  have p1 := sum (c_mem co d2) (prod i p2)
  have p0 := sum (c_mem co d1) (prod i p1)
  have e1 := (peel co sm nx d0 p0 e).2
  have e2 := (peel co sm nx d1 p1 e1).2
  have e3 := (peel co sm nx d2 p2 e2).2
  exact (peel co sm nx d3 ip e3).1

theorem readConst {σ : ℕ → K} (cd : ∀ i, δ (σ i)=0) (p : Expr68) :
    δ (p.read σ)=0 := by
  induction p with
  | atom i => exact cd i
  | lit i => exact Derivation.map_natCast δ i
  | neg a q =>
    change δ (-a.read σ)=0
    rw [map_neg,q,neg_zero]
  | add a b q y =>
    change δ (a.read σ+b.read σ)=0
    rw [map_add,q,y,add_zero]
  | mul a b q y =>
    change δ (a.read σ*b.read σ)=0
    rw [Derivation.leibniz,q,y,smul_zero,smul_zero,zero_add]
  | pow a n q =>
    change δ (a.read σ^n)=0
    rw [Derivation.leibniz_pow,q,smul_zero]
    <;>simp

theorem readIntegral {σ : ℕ → K} (co : ConstantsIn O) (im : ∀ i, σ i∈O) (p : Expr68) :
    p.read σ∈O := by
  induction p with
  | atom i => exact im i
  | lit n => simpa only [map_natCast] using co (n:ℂ)
  | neg _ a => exact minus a
  | add _ _ a b => exact sum a b
  | mul _ _ a b => exact prod a b
  | pow _ n a => exact pwr a

theorem noRoot {t : K} (q : t^2-3*t-2=0) (n : 144743*t+81286=0) : False := by
  have z : (144743:K)^2*(t^2-3*t-2) = 0 := by rw [q,mul_zero]
  have w : (81286:K)^2+3*144743*81286-2*144743^2=0 := by
    linear_combination z-(144743*t-81286-3*144743)*n
  norm_num at w

end

end Flat
end QSR.Integration.Ord.AxisField.Lower.StationaryStrong
