import Mathlib.Data.Nat.Basic
import ProgramLogics.Hoare.Syntax
import ProgramLogics.Hoare.AnnotatedSyntax
import ProgramLogics.Hoare.Hoare


def erase (s : AStmt) : Stmt :=
  match s with
  | .ASkip => .Skip
  | .AAssign s e => .Assign s e
  | .ASeq s1 s2 => .Seq (erase s1) (erase s2)
  | .AIf b s1 s2 => .If b (erase s1) (erase s2)
  | .AWhile b _ s => .While b (erase s)


def wlp (s : AStmt)(Q : Assertion) : Assertion :=
  match s with
  | .ASkip => Q
  | .AAssign s e => Q [| s ↦ e |]
  | .ASeq s1 s2 => wlp s1 (wlp s2 Q)
  | .AIf b s1 s2 => λ st =>
     (interp_bexp st b = true -> wlp s1 Q st) ∧
     (interp_bexp st b = false -> wlp s2 Q st)
  | .AWhile _ I _ => I

def vc (s : AStmt)(Q : Assertion) : Prop :=
  match s with
  | .ASkip => True
  | .AAssign _ _ => True
  | .ASeq s1 s2 =>
    vc s1 (wlp s2 Q) ∧ vc s2 Q
  | .AIf _ s1 s2 =>
    vc s1 Q ∧ vc s2 Q
  | .AWhile b I c =>
    vc c I ∧
    ((I .&. atrue b) .->. (wlp c I)) ∧
    ((I .&. afalse b) .->. Q)


theorem wlp_sound
  : ∀ c Q, vc c Q → {* wlp c Q *}(erase c){* Q *} := by
  intros c ; induction c <;> intros Q H1 <;> simp [wlp]
  ·
    constructor
  ·
    rename_i s a
    simp [erase]
    constructor
  ·
    rename_i c1 c2 IH1 IH2
    simp [erase]
    simp [vc] at *
    obtain ⟨ H2 , H3 ⟩ := H1
    constructor
    ·
      apply IH2
      exact H3
    ·
      apply IH1
      exact H2
  ·
    rename_i b s1 s2 IH1 IH2
    simp [vc, wlp, erase] at *
    obtain ⟨ H2 , H3 ⟩ := H1
    constructor
    ·
      apply Triple.PreStrengthening
      ·
        apply IH1
        exact H2
      ·
        simp [atrue, aand, aimplies]
        intros s H4 H5 H6
        apply H4
        exact H6
    ·
      apply Triple.PreStrengthening
      ·
        apply IH2
        exact H3
      ·
        simp [afalse, aand, aimplies]
  ·
    rename_i b I c IH
    simp [erase, vc, aand, aimplies] at *
    obtain ⟨ H1, H2, H3 ⟩ := H1
    apply Triple.PostWeakening
    ·
      apply Triple.While
      apply Triple.PreStrengthening
      ·
        apply IH
        exact H1
      ·
        simp [aand, atrue, aimplies]
        intros s Hs Hb
        apply H2 <;> assumption
    ·
      simp [aand, afalse, aimplies]
      intros s Hs Hb
      apply H3 <;> assumption

theorem verify_triple
  : ∀ s P Q, vc s Q →
             (P .->. wlp s Q) →
             {* P *}(erase s){* Q *} := by
    intros s P Q H1 H2
    apply Triple.PreStrengthening
    apply wlp_sound ; assumption
    assumption
