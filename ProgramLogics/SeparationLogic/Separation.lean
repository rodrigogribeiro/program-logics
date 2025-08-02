import Mathlib.Data.Nat.Basic
import Mathlib.Order.MinMax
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



