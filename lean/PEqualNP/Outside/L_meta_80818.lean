import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_80818 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 22 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 33375265782 (6 * i.val + j.val)) C) := by
  refine ⟨⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 16]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [8, 18]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 7]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [19, 20]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 18]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 21]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [4, 23]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [19, 25]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 21]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [5, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [20, 27]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 26]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [17, 30]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [28, 31]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [29, 32]⟩], 33⟩, ?_, by decide, by decide, by decide +kernel⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
