import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149036_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [3, 8]⟩, ⟨.not, [9]⟩], 10⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149036_aux

theorem PEqualNP.Outside.L_meta_149036 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14355494399311935 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  exact ⟨PEqualNP.Outside.L_meta_149036_aux.C0, PEqualNP.Outside.L_meta_149036_aux.fan, by decide, by decide +kernel⟩
