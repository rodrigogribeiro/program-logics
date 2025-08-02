import Mathlib.Data.Nat.Basic 
import Lean.Elab.Tactic 

open Lean Elab Tactic Meta


-- definition of the arithmetic expression type 

inductive AExp : Type
| ANum : ℕ → AExp 
| AId : String → AExp 
| APlus : AExp → AExp → AExp 
| AMinus : AExp → AExp → AExp 
| AMult : AExp → AExp → AExp 

inductive BExp : Type 
| BTrue : BExp 
| BFalse : BExp 
| BEq : AExp → AExp → BExp 
| BLt : AExp → AExp → BExp 
| BAnd : BExp → BExp → BExp 
| BNot : BExp → BExp 

inductive Stmt : Type 
| Skip : Stmt 
| Assign : String → AExp → Stmt 
| Seq : Stmt → Stmt → Stmt 
| If : BExp → Stmt → Stmt → Stmt 
| While : BExp → Stmt → Stmt

-- conveniences and notation for writing programs

instance {n : ℕ} : OfNat AExp n where 
  ofNat := AExp.ANum n 

instance : Coe ℕ AExp where 
  coe := AExp.ANum 

instance : Coe String AExp where 
  coe := AExp.AId

instance : Coe Bool BExp where 
  coe b := if b then BExp.BTrue else BExp.BFalse 

def BExp.BNeq (e1 e2 : AExp) : BExp := 
  BExp.BNot (BExp.BEq e1 e2)

infixl:60 ".+." => AExp.APlus
infixl:65 ".-." => AExp.AMinus 
infixl:70 ".*." => AExp.AMult
infix:50 ".=." => BExp.BEq
infix:50 ".!=." => BExp.BNeq  
infix:40 ".<." => BExp.BLt 
prefix:30 "!" => BExp.BNot 
infixl:20 ".&&." => BExp.BAnd

infix:10 "::=" => Stmt.Assign
infixr:5 ";;" => Stmt.Seq 

notation "skip" => Stmt.Skip
notation "If" e "Then" s1 "Else" s2 => Stmt.If e s1 s2
notation "While" e "Do" s "End" => Stmt.While e s
