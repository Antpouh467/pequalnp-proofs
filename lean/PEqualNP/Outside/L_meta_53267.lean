import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_53267 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 7 ∧ ∀ i j : Fin 5, C.eval (List.ofFn fun k : Fin 5 => decide (k = i ∨ k = j)) = (279519 : ℕ).testBit (5 * min i.val j.val + max i.val j.val)) := by
  refine ⟨(⟨[⟨.not, [0]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 10]⟩], 11⟩ : PEqualNP.CircuitLowerBounds.Circuit), ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
