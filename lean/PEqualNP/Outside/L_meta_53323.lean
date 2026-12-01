import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_53323 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 9 ∧ ∀ i j : Fin 5, C.eval (List.ofFn fun k : Fin 5 => decide (k = i ∨ k = j)) = (283613 : ℕ).testBit (5 * min i.val j.val + max i.val j.val)) := by
  refine ⟨(⟨[⟨.and, [2, 3]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [4, 10]⟩, ⟨.not, [9]⟩, ⟨.or, [11, 12]⟩], 13⟩ : PEqualNP.CircuitLowerBounds.Circuit), ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
