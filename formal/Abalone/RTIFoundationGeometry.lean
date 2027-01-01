import Abalone.RTICover
import Abalone.RBaseGeometry

namespace Abalone.RTI
open AbstractGame Cell10

def missingCheck (s : Board) : Bool :=
  Rules.liveBoard s && s.turn == .second && !RMemory.immediate s &&
    (RMemory.supportedTarget s || Frame4.all.any (fun sym =>
      let u := transform sym s
      u.black == CellSet.ofList [a,b,e] && u.gray == CellSet.ofList [d,f,g]))

def missingCandidates : List Board :=
  XFoundation.triples.flatMap fun black => XFoundation.triples.map fun gray =>
    ⟨black,gray,.second⟩

def checkMissing (s : Board) : Bool := !missingCheck s || RFoundation.admitted s

set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem missing_checked : missingCandidates.all checkMissing = true := by decide +kernel

theorem missing_check {s : Rules.Position} (h : MissingFoundation s) : missingCheck s.val = true := by
  obtain ⟨live,turn,safe,supported | ⟨sym,black,gray⟩⟩ := h
  · simp only [missingCheck,live,turn,safe,supported,Bool.true_or,Bool.not_false,
      beq_self_eq_true,Bool.and_self]
  · have one : Frame4.all.any (fun sym =>
        let u := transform sym s.val
        u.black == CellSet.ofList [a,b,e] && u.gray == CellSet.ofList [d,f,g]) = true := by
      apply List.any_eq_true.mpr
      refine ⟨sym,by cases sym <;> decide,?_⟩
      simp only [black,gray,beq_self_eq_true,Bool.and_self]
    simp only [missingCheck,live,turn,safe,one,Bool.or_true,Bool.not_false,
      beq_self_eq_true,Bool.and_self]

theorem missing_admitted {s : Rules.Position} (h : MissingFoundation s) :
    RFoundation.admitted s.val = true := by
  have live := h.1
  simp only [Rules.liveBoard,Bool.and_eq_true,beq_iff_eq] at live
  have black := XFoundation.triple_cover s.val.black live.1.2
  have gray := XFoundation.triple_cover s.val.gray live.2
  have member : s.val ∈ missingCandidates := by
    refine List.mem_flatMap.mpr ⟨s.val.black,black,List.mem_map.mpr ⟨s.val.gray,gray,?_⟩⟩
    have turn := h.2.1
    cases s with
    | mk val valid => cases val with
      | mk b g p => cases p <;> simp_all
  have checked := (List.all_eq_true.mp missing_checked) s.val member
  simpa only [checkMissing,missing_check h,Bool.not_true,Bool.false_or] using checked

end Abalone.RTI
