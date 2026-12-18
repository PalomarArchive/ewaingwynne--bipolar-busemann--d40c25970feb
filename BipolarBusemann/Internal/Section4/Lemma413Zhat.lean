module

public import Mathlib
public import BipolarBusemann.Internal.Section4.Lemma413Times

@[expose] public section

namespace BipolarBusemann.Internal.Section4

open BipolarBusemann

/-- The increment indices used by `Ẑ`: block `k` is `[NRk k - 1, NLk k - 1)` (for `k = 0`, `[0, NLk 0 - 1)`). -/
def IdxSet (ζ : ℕ → Step) : Set ℕ :=
  {p | ∃ k, (if k = 0 then 0 else NRk ζ k - 1) ≤ p ∧ p + 1 < NLk ζ k}

/-- The index in `ζ` of the `n`-th increment of `Ẑ`. -/
noncomputable def ph (ζ : ℕ → Step) (n : ℕ) : ℕ := Nat.nth (· ∈ IdxSet ζ) n

/-- The concatenated walk `Ẑ` of (4.9), as a sequence of steps. -/
noncomputable def Zhat (ζ : ℕ → Step) (n : ℕ) : Step := ζ (ph ζ n)

/-- The edge dictionary: the `i`-th edge of `M(Ẑ)` is `λ_{jdict ζ i}` (`jdict ζ 0 = 0`). -/
noncomputable def jdict (ζ : ℕ → Step) (i : ℕ) : ℕ := if i = 0 then 0 else ph ζ (i - 1) + 1

theorem idxSet_infinite {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c)
    (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) : (IdxSet ζ).Infinite := by
  refine Set.infinite_of_forall_exists_gt fun a => ?_
  have hk := le_NRk hL hR (a + 2)
  have hlt := NRk_lt_NLk hL (a + 2)
  refine ⟨NLk ζ (a + 2) - 2, ⟨a + 2, ?_, ?_⟩, ?_⟩
  · rw [if_neg (by omega)]
    omega
  · omega
  · omega

theorem ph_strictMono {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c)
    (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c) : StrictMono (ph ζ) :=
  Nat.nth_strictMono (idxSet_infinite hL hR)

theorem ph_mem {ζ : ℕ → Step} (hL : ∀ c : ℤ, ∃ n, Lw1 ζ n ≤ c) (hR : ∀ c : ℤ, ∃ n, Rw2 ζ n ≤ c)
    (n : ℕ) : ph ζ n ∈ IdxSet ζ :=
  Nat.nth_mem_of_infinite (idxSet_infinite hL hR) n

end BipolarBusemann.Internal.Section4

end
