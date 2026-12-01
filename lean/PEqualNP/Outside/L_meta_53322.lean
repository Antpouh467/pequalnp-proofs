import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_53322 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 9 ∧ ∀ i j : Fin 5, C.eval (List.ofFn fun k : Fin 5 => decide (k = i ∨ k = j)) = (283551 : ℕ).testBit (5 * min i.val j.val + max i.val j.val)) := by
  refine ⟨(⟨[⟨.and, [1, 4]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [2, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [7, 11]⟩, ⟨.not, [12]⟩], 13⟩ : PEqualNP.CircuitLowerBounds.Circuit), ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
