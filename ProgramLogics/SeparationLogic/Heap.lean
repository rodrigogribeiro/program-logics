import Mathlib.Data.Nat.Basic
import Mathlib.Order.MinMax
import Mathlib.Tactic
import Aesop

abbrev Addr := ℕ

structure Heap where
  contents : Addr → Option ℕ
  isfinite : ∃ i, ∀ j, i ≤ j → contents j = Option.none

lemma Heap_extensionality
  : ∀ (h1 h2 : Heap), (∀ l, h1.contents l = h2.contents l) → h1 = h2 := by
  intros h1 h2 Hext
  rcases h1 with ⟨ c1, hf1 ⟩
  rcases h2 with ⟨ c2, hf2 ⟩
  aesop

def hempty : Heap := by
  constructor
  swap
  exact (λ _ => .none)
  exists 0 ; aesop

lemma silly (n : ℕ) : ¬ (n + 1 ≤ n) := by omega

def hupdate (a : Addr)(v : ℕ)(h : Heap) : Heap :=
  match h with
  | ⟨ c , hf ⟩ => by
    constructor
    swap
    exact (λ l => if a = l then .some v else c l)
    rcases hf with ⟨ i , hf ⟩
    exists (max i (a + 1))
    intros j Hm
    split_ifs
    ·
      rename_i H1
      rw [H1] at Hm
      rw [max_le_iff] at Hm
      rcases Hm with ⟨ hm1 , hm2 ⟩
      apply silly
      exact hm2
    ·
      rename_i H1
      apply hf
      rw [max_le_iff] at Hm
      rcases Hm with ⟨ H2, H3 ⟩
      assumption


lemma hupdate_same : ∀ a v h, (hupdate a v h).contents a = .some v := by
  intros a v h
  unfold hupdate
  rcases h with ⟨ contents ,  fin ⟩
  simp

lemma hupdate_other : ∀ a v h a', a ≠ a' → (hupdate a v h).contents a' = h.contents a' := by
  intros a v h a' H
  unfold hupdate
  rcases h with ⟨ contents,  fin ⟩
  simp
  aesop


def hfree (a : Addr)(h : Heap) : Heap := by
  rcases h with ⟨ contents , fin ⟩
  apply Heap.mk
  pick_goal 2
  exact (λ a' => if Nat.beq a a' then .none else contents a')
  rcases fin with ⟨ i , fin ⟩
  exists i
  intros j Hij
  split_ifs
  ·
    rfl
  ·
    apply fin
    exact Hij

def hinit (a : Addr)(sz : ℕ)(h : Heap) : Heap :=
  match sz with
  | 0 => h
  | sz' + 1 => hupdate a 0 (hinit (a + 1) sz' h)

lemma hinit_inside
  : ∀ n h a a', a ≤ a' → a' < a + n → (hinit a n h).contents a' = .some 0 := by
  intros n
  induction n <;> intros h a a' H1 H2 <;> simp [hinit, hupdate]
  ·
    simp at *
    have H3 : a < a := by
      apply Nat.lt_of_le_of_lt <;> assumption
    unfold Addr at *
    omega
  ·
    rename_i sz IH
    intros H3
    unfold Addr at *
    apply IH
    ·
      omega
    ·
      omega

lemma hinit_outside
  : ∀ sz h l l', l' < l ∨ l + sz ≤ l' → (hinit l sz h).contents l' = h.contents l' := by
  intros sz
  induction sz <;> intros h l l' H1
  ·
    aesop
  ·
    rename_i n IH
    rcases (Nat.decEq l l')
    ·
      rename_i H2
      simp [hinit, hupdate]
      split_ifs
      ·
        contradiction
      ·
        rw [IH]
        rcases H1 with H1 | H1
        ·
          left
          apply Nat.lt_succ_of_lt
          assumption
        ·
          right
          have H3 : l + (n + 1) = l + 1 + n := by
            ring
          aesop
    ·
      aesop

def hdisjoint (h1 h2 : Heap) : Prop :=
  ∀ l, h1.contents l = .none ∨ h2.contents l =.none

lemma hdisjoint_sym : ∀ h1 h2, hdisjoint h1 h2 ↔ hdisjoint h2 h1 := by
  intros h1 h2
  constructor <;> intros H l <;> specialize (H l) <;> aesop

def hunion (h1 h2 : Heap) : Heap := by
  constructor
  swap
  exact (fun l => if h1.contents l = .none then h2.contents l
                    else h1.contents l)
  rcases h1 with ⟨ ah1, fh1 ⟩
  rcases h2 with ⟨ ah2, fh2 ⟩
  rcases fh1 with ⟨ i , fh1 ⟩
  rcases fh2 with ⟨ j , fh2 ⟩
  exists (Nat.max i j)
  intros l2 H2
  aesop

lemma hunion_comm : ∀ h1 h2, hdisjoint h1 h2 → hunion h1 h2 = hunion h2 h1 := by
  intros h1 h2 H1
  apply Heap_extensionality
  rcases h1 with ⟨ ah1 , fh1 ⟩
  rcases h2 with ⟨ ah2 , fh2 ⟩
  intros l
  simp [hunion]
  simp [hdisjoint] at H1
  specialize H1 l
  split_ifs <;> aesop

lemma hunion_assoc
  : ∀ h1 h2 h3, hunion h1 (hunion h2 h3) = hunion (hunion h1 h2) h3 := by
  intros h1 h2 h3
  apply Heap_extensionality
  intros l
  rcases h1 with ⟨ ah1 , fh1 ⟩
  simp [hunion]
  aesop

lemma hunion_empty
  : ∀ h, hunion h hempty = h := by
  intros h
  apply Heap_extensionality
  rcases h with ⟨ ah , fh ⟩
  intros l
  simp [hunion]
  aesop

lemma hdisjoint_union_l
  : ∀ h1 h2 h3, hdisjoint (hunion h1 h2) h3 → hdisjoint h1 h3 ∧ hdisjoint h2 h3 := by
    intros h1 h2 h3 H
    simp [hdisjoint] at *
    constructor <;> intros l <;> specialize H l
    ·
      simp [hunion] at H
      aesop
    ·
      simp [hunion] at H
      aesop

lemma hdisjoint_union_r
  : ∀ h1 h2 h3, hdisjoint h1 (hunion h2 h3) → hdisjoint  h1 h2 ∧ hdisjoint h1 h3 := by
  intros h1 h2 h3 H
  simp [hdisjoint] at *
  constructor <;> intros l <;> specialize H l
  ·
    simp [hunion] at H
    aesop
  ·
    simp [hunion] at H
    aesop

lemma hunion_invert_r
  : ∀ h1 h2 h, hunion h h1 = hunion h h2 →
               hdisjoint h h1 →
               hdisjoint h h2 →
               h1 = h2 := by
  intros h1 h2 h H1 H2 H3
  apply Heap_extensionality
  intros l
  have H4 : (hunion h h1).contents l = (hunion h h2).contents l := by
    rw [H1]
  simp [hdisjoint, hunion] at *
  specialize H2 l
  specialize H3 l
  rcases (h.contents l) <;> aesop

lemma hunion_invert_l
  : ∀ h1 h2 h, hunion h1 h = hunion h2 h →
               hdisjoint h1 h →
               hdisjoint h2 h →
               h1 = h2 := by
  intros h1 h2 h H1 H2 H3
  apply hunion_invert_r
  have H21 : hdisjoint h h1 := by
    rw [hdisjoint_sym]
    assumption
  have H31 : hdisjoint  h h2 := by
    rw [hdisjoint_sym]
    assumption
  rw [hunion_comm _ h1, H1, hunion_comm]
  rw [hdisjoint_sym]
  assumption
  assumption
  rw [hdisjoint_sym]
  assumption
  rw [hdisjoint_sym]
  assumption








/- Lemma hinit_inside: -/
/-   forall h sz l l', l <= l' < l + Z.of_nat sz -> hinit l sz h l' = Some 0. -/
/- Proof. -/
/-   induction sz; intros; cbn. -/
/- - lia. -/
/- - destruct (Z.eq_dec l l'); auto. apply IHsz. lia. -/
/- Qed. -/

