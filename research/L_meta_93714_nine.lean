import PEqualNP.Defs

namespace LMeta93714Local

open PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity

private def witness : Circuit :=
  ⟨[⟨.and, [2, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [6, 7]⟩,
    ⟨.and, [6, 7]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [8, 11]⟩,
    ⟨.and, [0, 1]⟩, ⟨.and, [3, 13]⟩], 12⟩

private theorem basis : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem backReferences :
    ∀ k : Fin witness.gates.length, ∀ a ∈ (witness.gates.get k).inputs, a < 6 + k.val := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem nineGateWitness : ∃ C : Circuit, FanInTwo C ∧ C.size ≤ 9 ∧
    (∀ (k : ℕ) (g : Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧
    ∃ i j : ℕ,
      (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false =
        ((x 0 && x 3 && x 5 && x 2) || (x 0 && x 4 && x 5 && x 1) ||
          (x 1 && x 3 && x 4 && x 2))) ∧
      (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (x 0 && x 3 && x 1)) := by
  refine ⟨witness, basis, by decide, ?_, 12, 14, ?_, ?_⟩
  · intro k g h a ha
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp h
    exact backReferences ⟨k, hk⟩ a ha
  · decide +kernel
  · decide +kernel

end LMeta93714Local
