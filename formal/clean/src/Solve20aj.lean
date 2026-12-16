import Level0aj
import Algebra0aj
import ReadA20aj
import ReadB20aj
noncomputable section
namespace QSR.Integration.Ord.AxisField.Lower.Double0aj
set_option maxHeartbeats 230000000
set_option maxRecDepth 160000
variable {F : Type} [Field F] [CharZero F] {β : ℚ}
variable {a b l p q r α ι C : F}


theorem peakA2 (a b l w p q r α β ι : F)  :
    residualA2 (records a b l w p q r α β 1 0 ι)=
      4*ι*(β-1)*headA (α+β) β := by
  change ((1*((((-40)*ι)+(α*(((40*ι)+(α*(((8*ι)*β)-(8*ι))))+(β*(((16*ι)*β)-(56*ι))))))+(β*((76*ι)+(β*(((8*ι)*β)-(44*ι)))))))+(0*(((ι*(l^2))-(6*q))+(β*(((-ι)*(l^2))+(6*q))))))=_
  unfold headA
  ring

theorem peakB2 (a b l w p q r α β ι : F)  :
    residualB2 (records a b l w p q r α β 1 0 ι)=
      16*a*(β-1)*headB (α+β) β := by
  change ((1*(((2304*a)+(α*((((-2080)*a)+(α*(((640*a)+(α*(((64*a)*β)-(64*a))))+(β*(((224*a)*β)-(864*a))))))+(β*((3568*a)+(β*(((256*a)*β)-(1744*a))))))))+(β*(((-4800)*a)+(β*((3360*a)+(β*(((96*a)*β)-(960*a)))))))))+(0*((a*((((-192)*ι)*q)-(32*(l^2))))+(β*(((a*β)*((((-96)*ι)*q)-(16*(l^2))))+(a*(((288*ι)*q)+(48*(l^2)))))))))=_
  unfold headB
  ring

theorem baseA2 (a b l w p q r β C ι : F) (sq : ι^2= -1) :
    residualA2 (records a b l w p q r 2 β C 1 ι)=
      ι*(β-1)*(C*(8*β^2-4*β-8)-(l^2+6*ι*q)) := by
  change ((C*((((-40)*ι)+(2*(((40*ι)+(2*(((8*ι)*β)-(8*ι))))+(β*(((16*ι)*β)-(56*ι))))))+(β*((76*ι)+(β*(((8*ι)*β)-(44*ι)))))))+(1*(((ι*(l^2))-(6*q))+(β*(((-ι)*(l^2))+(6*q))))))=_
  linear_combination 6*q*(β-1)*sq

theorem baseB2 (a b l w p q r β C ι : F)  :
    residualB2 (records a b l w p q r 2 β C 1 ι)=
      16*a*(β-2)*(β-1)*(C*(6*β^2-10*β+6)-(l^2+6*ι*q)) := by
  change ((C*(((2304*a)+(2*((((-2080)*a)+(2*(((640*a)+(2*(((64*a)*β)-(64*a))))+(β*(((224*a)*β)-(864*a))))))+(β*((3568*a)+(β*(((256*a)*β)-(1744*a))))))))+(β*(((-4800)*a)+(β*((3360*a)+(β*(((96*a)*β)-(960*a)))))))))+(1*((a*((((-192)*ι)*q)-(32*(l^2))))+(β*(((a*β)*((((-96)*ι)*q)-(16*(l^2))))+(a*(((288*ι)*q)+(48*(l^2)))))))))=_
  ring

end QSR.Integration.Ord.AxisField.Lower.Double0aj
