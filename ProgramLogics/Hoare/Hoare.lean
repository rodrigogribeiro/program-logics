import Mathlib.Data.Nat.Basic
import ProgramLogics.Hoare.Syntax
import ProgramLogics.Hoare.Semantics


-- definition of assertion

abbrev Assertion := Imp_State → Prop

-- operations on assertions

def atrue(a : BExp) : Assertion :=
  λ s => interp_bexp s a = true

def afalse(a : BExp) : Assertion :=
  λ s => interp_bexp s a = .false

def aand (P Q : Assertion) : Assertion :=
  λ s => P s ∧ Q s

def aor (P Q : Assertion) : Assertion :=
  λ s => P s ∨ Q s

def aimplies (P Q : Assertion) : Prop :=
  ∀ s, P s → Q s

def asubst (P : Assertion)(x : String)(a : AExp) : Assertion :=
  λ s => P (update_state x (interp_aexp s a) s)

infix:60 ".&." => aand
infix:50 ".|." => aor
infix:40 ".->." => aimplies

macro P:term "[|" name:term "↦" val:term "|]" : term =>
  `(asubst $P $name $val)

inductive Triple : Assertion → Stmt → Assertion → Prop where
| Skip : ∀ P, Triple P Stmt.Skip P
| Assign : ∀ Q x e, Triple (Q [| x ↦ e |]) (Stmt.Assign x e) Q
| Seq : ∀ P Q R c1 c2, Triple R c2 Q →
                       Triple P c1 R →
                       Triple P (Stmt.Seq c1 c2) Q
| If : ∀ P Q e c1 c2, Triple (P .&. atrue e) c1 Q →
                      Triple (P .&. afalse e) c2 Q →
                      Triple P (Stmt.If e c1 c2) Q
| While : ∀ P e c, Triple (P .&. atrue e) c P →
                   Triple P (Stmt.While e c) (P .&. afalse e)
| PostWeakening : ∀ P Q Q' c, Triple P c Q' →
                              (Q' .->. Q) →
                              Triple P c Q
| PreStrengthening : ∀ P P' Q c, Triple P' c Q →
                                 (P .->. P') →
                                 Triple P c Q

macro "{*" P:term "*}" "(" c:term  ")"  "{*" Q: term "*}" : term =>
  `(Triple $P $c $Q)


