import Assembly3
import MovingFlow

/-! Combined application, retaining five explicit premises for four branches. -/
namespace QSR.Integration

theorem conjectureA_of_flow {model : Ord.Model} (lift : FlowLift)
    (rows : Ord.ScalarRep model) (closed : Ord.NoOrbit model)
    (eliminate : PinneyProjection) (collar : QSR.Slice.SliceInput) :
    QSR.Target.ConjectureA :=
  conjectureA_of_forms (formsLift_of_flow lift) rows closed eliminate collar

end QSR.Integration
