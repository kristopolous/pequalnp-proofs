import PEqualNP.Defs
import PEqualNP.Library.Helpers.ReplayCol

theorem PEqualNP.Outside.L_meta_134211 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441677674449428319 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12) :=
  PEqualNP.Library.Helpers.ReplayCol.hasCircuitSize_of_colReplay
    (⟨[⟨.or, [0, 4]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [5, 7]⟩, ⟨.not, [9]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [7]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [10, 15]⟩, ⟨.or, [11, 16]⟩], 17⟩ : PEqualNP.CircuitLowerBounds.Circuit)
    (by decide +kernel)
