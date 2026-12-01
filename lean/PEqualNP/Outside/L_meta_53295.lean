import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_53295 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 8 ∧ ∀ i j : Fin 5, C.eval (List.ofFn fun k : Fin 5 => decide (k = i ∨ k = j)) = (4508 : ℕ).testBit (5 * min i.val j.val + max i.val j.val)) := by
  refine ⟨(⟨[⟨.or, [3, 4]⟩, ⟨.not, [5]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [9, 10]⟩, ⟨.not, [10]⟩], 11⟩ : PEqualNP.CircuitLowerBounds.Circuit), ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
