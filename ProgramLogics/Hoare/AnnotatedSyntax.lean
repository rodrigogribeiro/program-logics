import Mathlib.Data.Nat.Basic
import ProgramLogics.Hoare.Syntax
import ProgramLogics.Hoare.Hoare

-- annotated programs

inductive AStmt : Type
| ASkip : AStmt
| AAssign : String → AExp → AStmt
| ASeq : AStmt → AStmt → AStmt
| AIf : BExp → AStmt → AStmt → AStmt
| AWhile : BExp → Assertion → AStmt → AStmt


infix:10 "$=" => AStmt.AAssign
infixr:5 ":;:" => AStmt.ASeq

notation "ASkip" => AStmt.ASkip
notation "AIf" e "Then" s1 "Else" s2 => AStmt.AIf e s1 s2
notation "AWhile" e "Do" "{|" I "|}" s "End" => AStmt.AWhile e I s
