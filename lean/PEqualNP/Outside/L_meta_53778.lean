import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_53778 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 10 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4294702 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  refine ⟨(⟨[⟨.and, [1, 5]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [8, 12]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [10, 14]⟩], 15⟩ : PEqualNP.CircuitLowerBounds.Circuit), ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
