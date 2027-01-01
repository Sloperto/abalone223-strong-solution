import Abalone.MoveSpec

/-! Direct declarative witnesses, with no generator or equivalence imports. -/

namespace Abalone.MoveSpecExamples
open AbstractGame Cell10 MoveSpec
local instance (axis : Vector) : Decidable (Axis axis) := by unfold Axis; infer_instance
local instance (dir : Vector) (source target : Cell10) : Decidable (Step dir source target) := by
  unfold Step
  infer_instance
local instance (dir : Vector) (source target : Cell10) :
    Decidable (Advance dir source (some target)) :=
  inferInstanceAs (Decidable (Step dir source target))

def board (black gray : List Cell10) (turn : Player) : Board :=
  ⟨CellSet.ofList black,CellSet.ofList gray,turn⟩

def slideStart := board [a,b,e] [d,f,h] .first
def slideEnd := board [b,c,e] [d,f,h] .second
def ejectEnd := board [a,e,h] [d,f] .second
def interiorStart := board [a,d,e] [b,c,f] .first
def interiorEnd := board [a,e,f] [b,c,g] .second

theorem direct_slide : LegalMove slideStart slideEnd := by
  refine ⟨⟨?_,by decide,by decide⟩,rfl,[a,b],some (1,0),(1,0),
    slideEnd.black,slideEnd.gray,Formation.pair a b (1,0) (by decide) (by decide),
    Or.inl rfl,?_,rfl,rfl⟩
  · intro cell; cases cell <;> decide
  · refine ⟨[b,c],?_,Translate.cons a b (by decide)
      (Translate.cons b c (by decide) Translate.nil),?_,?_,Or.inl ⟨?_,rfl⟩⟩
    · intro cell; cases cell <;> decide
    · intro cell; cases cell <;> decide
    · intro cell; cases cell <;> decide
    · intro cell; cases cell <;> decide

theorem direct_ejection : LegalMove slideStart ejectEnd := by
  refine ⟨⟨?_,by decide,by decide⟩,rfl,[b,e],some (-1,1),(-1,1),
    ejectEnd.black,ejectEnd.gray,Formation.pair b e (-1,1) (by decide) (by decide),
    Or.inr (Or.inr (Or.inl rfl)),?_,rfl,rfl⟩
  · intro cell; cases cell <;> decide
  · refine ⟨[e,h],?_,Translate.cons b e (by decide)
      (Translate.cons e h (by decide) Translate.nil),?_,?_,Or.inr ?_⟩
    · intro cell; cases cell <;> decide
    · intro cell; cases cell <;> decide
    · intro cell; cases cell <;> decide
    · refine ⟨(-1,1),h,[h],none,[],rfl,Or.inl rfl,by decide,
        Run.stone h (by decide) none ?_ Run.outside,by decide,by decide,?_,
        Transport.outside h ?_ Transport.nil,?_⟩
      · intro cell; cases cell <;> decide
      · intro cell impossible; cases impossible
      · intro cell; cases cell <;> decide
      · intro cell; cases cell <;> decide

theorem direct_interior_push : LegalMove interiorStart interiorEnd := by
  refine ⟨⟨?_,by decide,by decide⟩,rfl,[d,e],some (1,0),(1,0),
    interiorEnd.black,interiorEnd.gray,Formation.pair d e (1,0) (by decide) (by decide),
    Or.inl rfl,?_,rfl,rfl⟩
  · intro cell; cases cell <;> decide
  · refine ⟨[e,f],?_,Translate.cons d e (by decide)
      (Translate.cons e f (by decide) Translate.nil),?_,?_,Or.inr ?_⟩
    · intro cell; cases cell <;> decide
    · intro cell; cases cell <;> decide
    · intro cell; cases cell <;> decide
    · refine ⟨(1,0),f,[f],some g,[g],rfl,Or.inl rfl,by decide,
        Run.stone f (by decide) (some g) (by decide) (Run.empty g (by decide)),
        by decide,by decide,?_,Transport.inside f g (by decide) Transport.nil,?_⟩
      · intro cell eq
        have same := Option.some.inj eq
        subst cell
        decide
      · intro cell; cases cell <;> decide

theorem triangle_not_formation (axis : Option Vector) : ¬ Formation [a,b,e] axis := by
  intro formation
  cases formation with
  | triple _ _ _ line positive first second =>
    rcases positive with rfl | rfl | rfl <;> simp_all [Step,Cell10.coord]

end Abalone.MoveSpecExamples
