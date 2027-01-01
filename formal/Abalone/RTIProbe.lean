import Abalone.RTIFoundation

namespace Abalone.RTI
open Cell10

def word (set : CellSet) : List Cell10 := Cell10.all.filter set.has

def outside (kind : Kind) (sym : Frame4) : List (List Cell10 × List Cell10) :=
  ((sources kind sym).flatMap fun x => (Rules.successors x.1).flatMap fun t =>
    if RMemory.immediate t.val then [] else
    (Rules.successors t).filterMap fun u =>
      if actionMatches (stepped x t) u && !XFoundation.admitted u.val then
        some (word u.val.black,word u.val.gray) else none).eraseDups

#eval (sources .T .I).length
#eval (sources .I .I).length
#eval outside .T .I
#eval outside .I .I

def counts (kind : Kind) (sym : Frame4) : Nat × Nat × Nat :=
  let xs := sources kind sym
  (xs.length,
    (xs.map fun x => (Rules.successors x.1).length).sum,
    (xs.map fun x => ((Rules.successors x.1).filter fun t => !RMemory.immediate t.val).length).sum)

#eval Frame4.all.map (counts .T)
#eval Frame4.all.map (counts .I)

#print axioms checked_T_I
#print axioms conditions
#print axioms nonloss_of_foundations
#print axioms exists_handoff_by_two
#print axioms selected_controller_step
#print axioms missing_admitted
#print axioms actual_source
#print axioms actual_nonloss
#print axioms bases_safe
#print axioms boardStrategy_safe
#print axioms handoff_by_two

end Abalone.RTI
