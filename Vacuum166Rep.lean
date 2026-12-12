import Vacuum166Average
open Gate165
namespace Vacuum166
def rep (single : Bool) (j : Port) :=
  if single then turn j (nilState Port) else jump 0 j (nilState Port)
end Vacuum166
