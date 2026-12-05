import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148168_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.and, [6, 4]⟩, ⟨.not, [1]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [9, 2]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148168_aux

theorem PEqualNP.Outside.L_meta_148168 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12731729132257292336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_148168_aux.C0, PEqualNP.Outside.L_meta_148168_aux.fan, by decide, by decide +kernel⟩
