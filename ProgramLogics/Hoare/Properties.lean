import ProgramLogics.Hoare.Syntax
import ProgramLogics.Hoare.Hoare
import ProgramLogics.Hoare.Semantics

import Aesop

-- definition of a valid triple

def Valid (P : Assertion)(c : Stmt)(Q : Assertion) : Prop :=
  ∀ s s', Eval s c s' →
          P s →
          Q s'

-- soundness: If a triple holds, then it is semantically valid.

theorem Triple_soundness
  : ∀ P Q c, {* P *}(c){* Q *} →
             Valid P c Q := by
    unfold Valid
    intros P Q c Htriple
    induction Htriple <;> intros s s' Hsem Hp
    ·
      cases Hsem
      exact Hp
    ·
      rename_i Q1 x e'
      rcases Hsem
      exact Hp
    ·
      rename_i P1 Q1 P2 Q2 R c1 c2 IH1 IH2
      rcases Hsem
      rename_i s2 H1 H2
      specialize IH2 _ _ H1 Hp
      apply IH1 <;> aesop
    ·
      rename_i P1 Q1 P2 Q2 e c1 c2 IH1 IH2
      rcases Hsem <;> rename_i Hb Hev
      ·
        specialize IH1 _ _ Hev
        apply IH1
        simp [aand]
        aesop
      ·
        specialize IH2 _ _ Hev
        apply IH2
        simp [aand]
        aesop
    ·
      rename_i P1 e c Q2 IH
      have H1 : ∃ c1, c1 = Stmt.While e c := by
        exists (Stmt.While e c)
      rcases H1 with ⟨ c1 , H1 ⟩
      rw [← H1] at Hsem
      induction Hsem
      ·
        cases H1
      ·
        cases H1
      ·
        cases H1
      ·
        cases H1
      ·
        cases H1
      ·
        cases H1
        rename_i s1 H1
        simp [aand, H1, afalse, Hp]
      ·
        cases H1
        rename_i c2 s1 s2 s3 Heq1 H1 IHf H2 IHt
        apply IHt
        ·
          apply IH
          exact H1
          simp [aand, Hp, atrue, Heq1]
        ·
          rfl
    ·
      rename_i P1 Q1 Q2 c1 Ht Hq IH1
      unfold aimplies at Hq
      apply Hq
      apply IH1
      exact Hsem
      exact Hp
    ·
      rename_i P1 P2 Q1 c1 Ht Hq IH1
      unfold aimplies at Hq
      apply IH1
      exact Hsem
      apply Hq
      exact Hp

-- completeness

-- weakest precondition

def wp (c : Stmt)(Q : Assertion) : Assertion :=
  λ s => ∀ s', Eval s c s' → Q s'

lemma Triple_wp : ∀ c Q, {* wp c Q *}(c) {* Q *} := by
  intros c ; induction c ; intros Q
  ·
    apply Triple.PreStrengthening
    constructor
    simp [aimplies, wp]
    intros s H
    apply H
    constructor
  ·
    rename_i s a
    intros Q
    apply Triple.PreStrengthening
    constructor
    simp [aimplies, asubst, update_state]
    intros s1 Hwp
    unfold wp at Hwp
    apply Hwp
    constructor
  ·
    rename_i c1 c2 IH1 IH2
    intros Q
    apply Triple.Seq
    pick_goal 3
    exact (wp c2 Q)
    apply IH2
    apply Triple.PreStrengthening
    pick_goal 3
    exact (wp c1 (wp c2 Q))
    apply IH1
    unfold wp aimplies
    intros s Hs s1 Hs1 s2 Hs2
    apply Hs
    constructor
    exact Hs1
    exact Hs2
  ·
    rename_i e c1 c2 IH1 IH2
    intros Q
    apply Triple.If
    ·
      apply Triple.PreStrengthening
      pick_goal 3
      exact (wp c1 Q)
      apply IH1
      unfold wp aimplies aand atrue
      intros s Hs s1 Hs1
      simp at *
      rcases Hs with ⟨ Hs2 , Hs3 ⟩
      apply Hs2
      constructor <;> aesop
    ·
      apply Triple.PreStrengthening
      pick_goal 3
      exact (wp c2 Q)
      apply IH2
      unfold wp aimplies aand afalse
      intros s Hs s1 Hs1
      simp at *
      rcases Hs with ⟨ Hs2 , Hs3 ⟩
      apply Hs2
      apply Eval.IfFalse
      exact Hs3
      exact Hs1
  ·
    rename_i e c IH
    intros Q
    apply Triple.PostWeakening
    pick_goal 3
    exact (wp (Stmt.While e c) Q .&. afalse e)
    ·
      apply Triple.While
      apply Triple.PreStrengthening
      pick_goal 3
      exact (wp c (wp (Stmt.While e c) Q))
      apply Triple.PostWeakening
      aesop
      unfold wp aimplies
      intros s Hs s1 Hs1
      apply Hs
      exact Hs1
      intros s Hs s1 Hs1
      unfold wp aand atrue at Hs
      simp at *
      rcases Hs with ⟨ Hs2 , Hs3 ⟩
      unfold wp
      intros s2 Hs4
      apply Hs2
      apply Eval.WhileTrue <;> aesop
    ·
      unfold wp aand aimplies afalse
      intros s Hs
      rcases Hs with ⟨ Hs1 , Hs2 ⟩
      apply Hs1
      apply Eval.WhileFalse
      exact Hs2

lemma wp_is_wp
  : ∀ (c : Stmt)(P Q : Assertion),
    Valid P c Q → P .->. wp c Q := by
    intros c P Q H1 st Hp st' He
    apply H1 <;> aesop

theorem Hoare_complete (c : Stmt)(P Q : Assertion)
  : Valid P c Q → {* P *}(c){* Q *} := by
    intros H
    apply Triple.PreStrengthening
    pick_goal 3
    exact (wp c Q)
    apply Triple_wp
    apply wp_is_wp
    exact H

