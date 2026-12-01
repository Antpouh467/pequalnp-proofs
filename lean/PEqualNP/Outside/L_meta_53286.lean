import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_53286 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 8 ∧ ∀ i j : Fin 5, C.eval (List.ofFn fun k : Fin 5 => decide (k = i ∨ k = j)) = (4315 : ℕ).testBit (5 * min i.val j.val + max i.val j.val)) := by
  refine ⟨(⟨[⟨.not, [0]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [9, 9]⟩, ⟨.or, [7, 10]⟩, ⟨.not, [11]⟩], 12⟩ : PEqualNP.CircuitLowerBounds.Circuit), ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
