import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_53288 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 8 ∧ ∀ i j : Fin 5, C.eval (List.ofFn fun k : Fin 5 => decide (k = i ∨ k = j)) = (4427 : ℕ).testBit (5 * min i.val j.val + max i.val j.val)) := by
  refine ⟨(⟨[⟨.or, [0, 1]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [4, 7]⟩, ⟨.not, [10]⟩, ⟨.and, [9, 11]⟩], 12⟩ : PEqualNP.CircuitLowerBounds.Circuit), ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
