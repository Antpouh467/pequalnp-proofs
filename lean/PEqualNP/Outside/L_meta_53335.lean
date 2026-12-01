import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_53335 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 10 ∧ ∀ i j : Fin 5, C.eval (List.ofFn fun k : Fin 5 => decide (k = i ∨ k = j)) = (4370 : ℕ).testBit (5 * min i.val j.val + max i.val j.val)) := by
  refine ⟨(⟨[⟨.or, [1, 4]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [3, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [6, 9]⟩, ⟨.or, [12, 13]⟩], 14⟩ : PEqualNP.CircuitLowerBounds.Circuit), ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
