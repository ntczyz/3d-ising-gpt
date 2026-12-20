import PrefixRev229FastExport
import PrefixRev229Readout
import PrefixRev229FifthMeter

namespace Rev229

theorem actualIsotherm : IsothermLaw := takeIsotherm sendSharp
theorem actualReadout : ProbeLaw := takeProbe sendSharp
theorem actualResidual : ResidualLaw := takeResidual sendSharp sendCenter
theorem actualMeter : MeterLaw := takeMeter sendCenter
theorem actualFree : GridLaw := takeGrid sendGrid

#print axioms actualIsotherm
#print axioms actualReadout
#print axioms actualResidual
#print axioms actualMeter
#print axioms actualFree

end Rev229
