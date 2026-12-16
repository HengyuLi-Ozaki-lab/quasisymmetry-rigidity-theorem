import Constants28
import Series28

/-! The transfer uses precisely the complete magnetic layers. -/
noncomputable section
namespace QSR.Integration.Transport.Bridge
open QSR.Projection QSR.Projection.Gauged
set_option maxHeartbeats 1200000
variable {ι L : Type} [Field L] {T : Bridge ι L}
variable {c : Params ℝ ι} {b : Params L Unit}
    {P : ι → Series (Vec ℝ)} {Q : Unit → Series (Vec L)}

namespace Data
theorem num (a : T.Data c b) (z : T.VR P Q) (d : ℕ) :
    T.VR (numerator c d P) (numerator b d Q) :=
  (((z.arc a).restrict d).scale (x:=current c) (y:=current b) a.cur).add
    ((z.restrict d).jterm a)

theorem field (a : T.Data c b) (z : T.VR P Q) (d : ℕ) :
    T.VR (magnetic c d P) (magnetic b d Q) :=
  ((a.num z d).scale (x:=invM c) (y:=invM b) a.inv_den).restrict d

theorem fullField (a : T.Data c b) (z : T.VR P Q) (d : ℕ) :
    T.VR (divided c d P) (divided b d Q) :=
  ((a.num z d).scale (x:=invM4 c) (y:=invM4 b) a.inv_complete).restrict (d+1)

theorem axis (a : T.Data c b) : T.FrameRel (frame c) (frame b) := by
  have v := a.field (pos_rel a (empty_rel T 2) (empty_rel T 3)) 2
  exact ⟨a.k,a.S,a.τ,a.a,a.b,a.D,v 1 0,v 1 1,a.ha,a.hk⟩

theorem layer (a : T.Data c b) (z : T.VR P Q) (d : ℕ) :
    T.LowRel (completeLower c d P) (completeLower b d Q) := by
  have f := z.restrict d
  have v := (z.arc a).restrict d
  have n := a.num z d
  have l := a.fullField z d
  exact ⟨fun i => T.sub (n.dot f.radial d i.val) (a.den.prod a.radial d i.val),
    fun i => T.sub (n.dot v d i.val) (a.den.prod a.strength d i.val),
    fun i => T.sub (v.dot (f.dX.cross f.dY) (d-1) i.val) (a.den (d-1) i.val),
    fun i => T.sub (T.sub (l.dX.dot f.dY (d-1) i.val)
      (l.dY.dot f.dX (d-1) i.val)) (a.target (d-1) i.val)⟩

theorem second (a : T.Data c b) :
    T.LowRel (completeLayers c).two (completeLayers b).two :=
  a.layer (pos_rel a (empty_rel T 2) (empty_rel T 3)) 2

theorem pos2 (a : T.Data c b) :
    T.PosRel (jet2 (frame c) (completeLayers c)) (jet2 (frame b) (completeLayers b)) :=
  solve_rel a.axis a.second le_rfl

theorem third (a : T.Data c b) :
    T.LowRel ((completeLayers c).three (jet2 (frame c) (completeLayers c)))
      ((completeLayers b).three (jet2 (frame b) (completeLayers b))) :=
  a.layer (pos_rel a a.pos2 (empty_rel T 3)) 3

theorem pos3 (a : T.Data c b) :
    T.PosRel (jet3 (frame c) (completeLayers c)) (jet3 (frame b) (completeLayers b)) :=
  solve_rel a.axis a.third (by decide)

theorem fourth (a : T.Data c b) :
    T.LowRel ((completeLayers c).four (jet2 (frame c) (completeLayers c))
      (jet3 (frame c) (completeLayers c))) ((completeLayers b).four
      (jet2 (frame b) (completeLayers b)) (jet3 (frame b) (completeLayers b))) :=
  a.layer (pos_rel a a.pos2 a.pos3) 4

theorem pos4 (a : T.Data c b) :
    T.PosRel (jet4 (frame c) (completeLayers c)) (jet4 (frame b) (completeLayers b)) :=
  solve_rel a.axis a.fourth (by decide)

theorem six_iff (a : T.Data c b)
    (back : ∀ {F : ι → ℝ} {z : L}, T.rel F z → z = 0 → ∀ s, F s = 0) :
    six (frame c) (completeLayers c) ↔ six (frame b) (completeLayers b) := by
  have e {F : ι → ℝ} {G : Unit → L} (p : T.rel F (G ())) :
      (∀ s, F s = 0) ↔ ∀ s, G s = 0 :=
    ⟨fun h _ => T.vanish p h,fun h => back p (h ())⟩
  unfold six
  refine and_congr (e ?_) (and_congr (e ?_) (and_congr (e ?_) (and_congr
    (e ?_) (and_congr (e ?_) (e ?_)))))
  · exact curl_rel a.axis a.second a.pos2 0
  · exact curl_rel a.axis a.third a.pos3 2
  · exact curl_rel a.axis a.third a.pos3 0
  · exact curl_rel a.axis a.fourth a.pos4 2
  · exact curl_rel a.axis a.fourth a.pos4 3
  · exact curl_rel a.axis a.fourth a.pos4 0

end Data
end QSR.Integration.Transport.Bridge
