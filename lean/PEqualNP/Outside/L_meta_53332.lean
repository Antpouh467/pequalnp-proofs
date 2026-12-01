import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_53332 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 10 ∧ ∀ i j : Fin 5, C.eval (List.ofFn fun k : Fin 5 => decide (k = i ∨ k = j)) = (4312 : ℕ).testBit (5 * min i.val j.val + max i.val j.val)) := by
  refine ⟨(⟨[⟨.not, [3]⟩, ⟨.not, [4]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [9, 9]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [2, 10]⟩, ⟨.not, [11]⟩, ⟨.and, [8, 13]⟩], 14⟩ : PEqualNP.CircuitLowerBounds.Circuit), ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
