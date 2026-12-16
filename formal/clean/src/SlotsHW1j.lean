import EndW1i
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower
open QSR.Target QSR.LocalJet Third IsLocalRing Fast Pack
attribute [local instance] axisModule subModuleSelf subModuleBase
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1600000000
set_option maxRecDepth 250000
attribute [local instance] czW1f
noncomputable def slotsHW1j (ii w a c l p5 p6 p7 p8 b0 E F G t p9 p10 p11 p12 p13 p14 p15 p16 Z T Q N : K) (j : ℕ) : K :=
  if j = 0 then ii else
  if j = 1 then w else
  if j = 2 then a else
  if j = 3 then c else
  if j = 4 then l else
  if j = 5 then p5 else
  if j = 6 then p6 else
  if j = 7 then p7 else
  if j = 8 then p8 else
  if j = 9 then b0 else
  if j = 10 then E else
  if j = 11 then F else
  if j = 12 then G else
  if j = 13 then t else
  if j = 14 then p9 else
  if j = 15 then p10 else
  if j = 16 then p11 else
  if j = 17 then p12 else
  if j = 18 then p13 else
  if j = 19 then p14 else
  if j = 20 then p15 else
  if j = 21 then p16 else
  if j = 22 then Z else
  if j = 23 then T else
  if j = 24 then Q else
  if j = 25 then N else
  0

theorem memSlotsHW1j {O : ValuationSubring K} {ii w a c l p5 p6 p7 p8 b0 E F G t p9 p10 p11 p12 p13 p14 p15 p16 Z T Q N : K}
    (iii : ii ∈ O) (iw : w ∈ O) (ia : a ∈ O) (ic : c ∈ O) (il : l ∈ O)
    (ip5 : p5 ∈ O) (ip6 : p6 ∈ O) (ip7 : p7 ∈ O) (ip8 : p8 ∈ O) (ib0 : b0 ∈ O)
    (iE : E ∈ O) (iF : F ∈ O) (iG : G ∈ O) (it : t ∈ O) (ip9 : p9 ∈ O)
    (ip10 : p10 ∈ O) (ip11 : p11 ∈ O) (ip12 : p12 ∈ O) (ip13 : p13 ∈ O) (ip14 : p14 ∈ O)
    (ip15 : p15 ∈ O) (ip16 : p16 ∈ O) (iZ : Z ∈ O) (iT : T ∈ O) (iQ : Q ∈ O)
    (iN : N ∈ O) :
    ∀ j, slotsHW1j ii w a c l p5 p6 p7 p8 b0 E F G t p9 p10 p11 p12 p13 p14 p15 p16 Z T Q N j ∈ O := by
  intro j
  unfold slotsHW1j
  have step {x y : K} {p : Prop} [Decidable p] (mx : x ∈ O) (my : y ∈ O) :
      (if p then x else y) ∈ O := by split <;> assumption
  exact (step iii (step iw (step ia (step ic (step il (step ip5 (step ip6 (step ip7 (step ip8 (step ib0 (step iE (step iF (step iG (step it (step ip9 (step ip10 (step ip11 (step ip12 (step ip13 (step ip14 (step ip15 (step ip16 (step iZ (step iT (step iQ (step iN O.zero_mem))))))))))))))))))))))))))

end QSR.Integration.Ord.AxisField.Lower
