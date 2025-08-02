import Mathlib.Data.Nat.Basic
import ProgramLogics.Hoare.AnnotatedSyntax
import ProgramLogics.Hoare.VerificationCondition
import Aesop

def fib (n : ℕ) : ℕ :=
  match n with
  | 0 => 0
  | n' + 1 => match n' with
              | 0 => 1
              | n1 + 1 => fib (n1 + 1) + fib n1



def fib_fast (n : ℕ) : AStmt :=
  "PREV" $= 0 :;:
  "CURR" $= 1 :;:
  "X" $= 0 :;:
  AWhile "X" .!=. n Do {| λ st => st "CURR" = fib (st "X" + 1) ∧
                              st "PREV" = fib (st "X")|}
    "Y" $= "CURR" .+. "PREV" :;:
    "PREV" $= "CURR" :;:
    "CURR" $= "Y" :;:
    "X" $= "X" .+. 1
  End :;:
  "RES" $= "PREV"


lemma fib_fast_correct
  : ∀ n, {* λ _ => True *}
            (erase (fib_fast n))
         {* λ st => st "RES" = fib n *} := by
  intros n
  apply verify_triple
  ·
    unfold fib_fast
    simp [vc, wlp]
    unfold asubst
    simp [interp_aexp, update_state, aimplies, aand
         , atrue, afalse, BExp.BNeq, interp_bexp]
    aesop
  ·
    simp [aimplies, fib_fast, wlp, asubst, update_state, interp_aexp, fib]
