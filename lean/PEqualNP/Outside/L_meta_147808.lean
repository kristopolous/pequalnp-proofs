import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147808_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [4, 1]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [0, 9]⟩, ⟨.and, [10, 5]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147808_aux

theorem PEqualNP.Outside.L_meta_147808 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743996400140288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  exact ⟨PEqualNP.Outside.L_meta_147808_aux.C0, PEqualNP.Outside.L_meta_147808_aux.fan, by decide, by decide +kernel⟩
