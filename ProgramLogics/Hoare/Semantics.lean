import Mathlib.Data.Nat.Basic
import ProgramLogics.Hoare.Syntax


-- definition of the imp state

abbrev State (A : Type) := String -> A

def empty_state {A : Type}(val : A) : State A :=
  λ _ => val

def update_state {A : Type}
                 (x : String)
                 (v : A)
                 (s : State A) : State A :=
  λ x' => if x = x' then v else s x'

macro s:term "[" name:term "↦" val:term "]" : term =>
  `(update_state $name $val $s)


-- expression semantics

abbrev Imp_State := State ℕ

def interp_aexp (s : Imp_State)(e : AExp) : ℕ :=
  match e with
  | AExp.ANum n => n
  | AExp.AId v => s v
  | AExp.APlus l r =>
    interp_aexp s l + interp_aexp s r
  | AExp.AMinus l r =>
    interp_aexp s l - interp_aexp s r
  | AExp.AMult l r =>
    interp_aexp s l * interp_aexp s r

def interp_bexp (s : Imp_State)(e : BExp) : Bool :=
  match e with
  | BExp.BTrue => Bool.true
  | BExp.BFalse => Bool.false
  | BExp.BEq l r =>
    Nat.beq (interp_aexp s l) (interp_aexp s r)
  | BExp.BLt l r =>
    Nat.blt (interp_aexp s l) (interp_aexp s r)
  | BExp.BAnd l r =>
    Bool.and (interp_bexp s l) (interp_bexp s r)
  | BExp.BNot l =>
    Bool.not (interp_bexp s l)

-- big step semantics relation

inductive Eval : Imp_State → Stmt → Imp_State → Prop where
| Skip : ∀ s, Eval s Stmt.Skip s

| Assign : ∀ x e s, Eval s (x ::= e)
                           (s [x ↦ interp_aexp s e])
| Seq : ∀ s s1 s2 c1 c2,
  Eval s c1 s1 →
  Eval s1 c2 s2 →
  Eval s (Stmt.Seq c1 c2) s2
| IfTrue : ∀ s s1 e c1 c2,
  interp_bexp s e = .true →
  Eval s c1 s1 →
  Eval s (Stmt.If e c1 c2) s1
| IfFalse : ∀ s s2 e c1 c2,
  interp_bexp s e = .false →
  Eval s c2 s2 →
  Eval s (Stmt.If e c1 c2) s2
| WhileFalse : ∀ s e c,
  interp_bexp s e = .false →
  Eval s (Stmt.While e c) s
| WhileTrue : ∀ s s1 s' e c,
  interp_bexp s e = .true →
  Eval s c s1 →
  Eval s1 (Stmt.While e c) s' →
  Eval s (Stmt.While e c) s'

