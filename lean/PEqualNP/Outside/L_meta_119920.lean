import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.Represents

theorem PEqualNP.Outside.L_meta_119920 :
    ¬ (PEqualNP.Represents.RepSizeAtMost
        (fun (u : Fin 3) (v : Fin 5) => (32767 : ℕ).testBit (5 * u.val + v.val)) 0) := by
  rintro ⟨⟨gates, out⟩, _, hs, hr⟩
  have hg : gates = [] := by simpa [Circuit.size] using hs
  subst gates
  have htrue : ∀ (u : Fin 3) (v : Fin 5),
      (32767 : ℕ).testBit (5 * u.val + v.val) = true := by decide
  have heval : ∀ (u : Fin 3) (v : Fin 5), (oneEach u v).getD out false = true := by
    intro u v
    have h := hr u v
    simpa [Circuit.eval, Circuit.wires, htrue u v] using h
  by_cases h : out < 8
  · have bad : ∀ i : Fin 8, ∃ (u : Fin 3) (v : Fin 5),
        (oneEach u v).getD i.val false = false := by decide
    obtain ⟨u, v, hu⟩ := bad ⟨out, h⟩
    have ht := heval u v
    rw [hu] at ht
    exact Bool.false_ne_true ht
  · have hlen : (oneEach (0 : Fin 3) (0 : Fin 5)).length ≤ out := by
      simpa [oneEach] using Nat.le_of_not_lt h
    have := heval 0 0
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen] at this
