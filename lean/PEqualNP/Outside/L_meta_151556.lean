import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151556_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.not, [1]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [8, 5]⟩, ⟨.not, [3]⟩, ⟨.and, [6, 10]⟩, ⟨.not, [11]⟩, ⟨.and, [12, 9]⟩], 13⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151556_aux

theorem PEqualNP.Outside.L_meta_151556 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13479611453832953856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  exact ⟨PEqualNP.Outside.L_meta_151556_aux.C0, PEqualNP.Outside.L_meta_151556_aux.fan, by decide, by decide +kernel⟩
