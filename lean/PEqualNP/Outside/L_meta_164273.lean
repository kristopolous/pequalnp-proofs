import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164273_aux

def C0 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [1, 7]⟩, ⟨.not, [3]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [10, 6]⟩, ⟨.or, [11, 4]⟩], 12⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo C0 := by
  intro g hg
  simp only [C0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164273_aux

theorem PEqualNP.Outside.L_meta_164273 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446556426588341333 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  exact ⟨PEqualNP.Outside.L_meta_164273_aux.C0, PEqualNP.Outside.L_meta_164273_aux.fan, by decide, by decide +kernel⟩
