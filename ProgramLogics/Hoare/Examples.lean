import ProgramLogics.Hoare.Syntax
import ProgramLogics.Hoare.Semantics
import ProgramLogics.Hoare.Hoare
import Aesop
import Mathlib.Tactic.Basic

-- example for assignment

lemma assign01 :
    {* λ _ => True *}
       (
          "X" ::= 1 ;;
          "Y" ::= 2
        )
    {* λ s => s "X" = 1 ∧
              s "Y" = 2 *} := by
  apply Triple.Seq
  ·
    apply Triple.Assign
  ·
    apply Triple.PreStrengthening
    ·
      apply Triple.Assign
    ·
      intros s H1
      simp [asubst, update_state, interp_aexp]

lemma swap_correct (n m : ℕ):
    {* λ s => s "X" = n ∧
              s "Y" = m *}
      (
         "T" ::= "X" ;;
         "X" ::= "Y" ;;
         "Y" ::= "T"
      )
    {* λ s => s "X" = m ∧
              s "Y" = n *} := by
    apply Triple.Seq
    ·
      apply Triple.Seq
      ·
        apply Triple.Assign
      ·
        apply Triple.Assign
    ·
      apply Triple.PreStrengthening
      ·
        apply Triple.Assign
      ·
        intros s Hs
        rcases Hs with ⟨ Hs1 , Hs2 ⟩
        simp [asubst, interp_aexp, update_state, Hs1, Hs2]

-- case study: fibonacci

def fib (n : ℕ) : ℕ :=
  match n with
  | 0 => 0
  | n' + 1 => match n' with
              | 0 => 1
              | n1 + 1 => fib (n1 + 1) + fib n1


def fib_fast (n : ℕ) : Stmt :=
  "PREV" ::= 0 ;;
  "CURR" ::= 1 ;;
  "X" ::= 0 ;;
  While "X" .!=. n Do
    "Y" ::= "CURR" .+. "PREV" ;;
    "PREV" ::= "CURR" ;;
    "CURR" ::= "Y" ;;
    "X" ::= "X" .+. 1
  End ;;
  "RES" ::= "PREV"

def fib_Inv : Assertion :=
  λ s => s "CURR" = fib (s "X" + 1) ∧
         s "PREV" = fib (s "X")

lemma fib_fast_correct : ∀ n,
    {* λ _ => True *}
      (fib_fast n)
    {* λ s => s "RES" = fib n *} := by
  intros n
  repeat apply Triple.Seq
  ·
    apply Triple.Assign
  ·
    apply Triple.PostWeakening
    ·
      apply (Triple.While fib_Inv)
      apply Triple.Seq
      ·
        apply Triple.Seq
        ·
          apply Triple.Seq
          ·
            apply Triple.Assign
          ·
            apply Triple.Assign
        ·
          apply Triple.Assign
      ·
        apply Triple.PreStrengthening
        ·
          apply Triple.Assign
        ·
          unfold asubst update_state atrue aand aimplies
          simp [interp_aexp, interp_bexp]
          intros s H1 H2
          unfold fib_Inv at *
          simp
          rcases H1 with ⟨ H11, H12 ⟩
          aesop
    ·
      unfold asubst update_state afalse aand aimplies BExp.BNeq
      simp [interp_aexp, interp_bexp]
      intros s H1 interp_bexp
      unfold fib_Inv at H1
      rcases H1 with ⟨ H11 , H12 ⟩
      aesop
  ·
    apply Triple.Assign
  ·
    apply Triple.Assign
  ·
    apply Triple.PreStrengthening
    ·
      apply Triple.Assign
    ·
      unfold aimplies asubst fib_Inv update_state
      simp [interp_aexp, fib]




