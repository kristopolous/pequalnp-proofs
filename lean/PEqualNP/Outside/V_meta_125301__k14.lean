import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_125301__k14_aux
theorem engine_credit_Doraneko80_V_meta_124854__k14_Apache2 : True := trivial

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

section Live

variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)

def build : ℕ → Finset α → Prop
  | 0, av => goal ∈ av
  | k + 1, av => build k av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, build k (insert z av)) ∨
      (∃ a ∈ av, ∃ z ∈ uop a, build k (insert z av))

def reachAv : ℕ → Finset α → Finset α → Prop
  | 0, av0, av => av ⊆ av0
  | u + 1, av0, av => reachAv u av0 av ∨
      (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, reachAv u (insert z av0) av) ∨
      (∃ a ∈ av0, ∃ z ∈ uop a, reachAv u (insert z av0) av)

def stepOk (A : Finset α) (z : α) : Prop :=
  (∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b) ∨ (∃ a, A = {a} ∧ z ∈ uop a)

def liveStep (s : Finset α) (z : α) (s' : Finset α) : Prop :=
  ∃ A rest : Finset α, stepOk bop uop A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def liveTrace : List α → Finset α → Prop
  | [], s => s = {goal}
  | z :: zs, s => ∃ s', liveStep bop uop s z s' ∧ liveTrace zs s'

variable {bop uop goal}

theorem build_mono {k n : ℕ} {av : Finset α} (h : build bop uop goal k av) (hle : k ≤ n) :
    build bop uop goal n av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem build_subset {k : ℕ} {av1 av2 : Finset α} (h : build bop uop goal k av1) (hsub : av1 ⊆ av2) :
    build bop uop goal k av2 := by
  induction k generalizing av1 av2 with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨a, hsub ha, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)

theorem reachAv_subset_right {u : ℕ} {av0 av1 av2 : Finset α}
    (h : reachAv bop uop u av0 av1) (hsub : av2 ⊆ av1) : reachAv bop uop u av0 av2 := by
  induction u generalizing av0 with
  | zero => exact hsub.trans h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)

theorem reachAv_build {u m : ℕ} {av0 av : Finset α}
    (hr : reachAv bop uop u av0 av) (hb : build bop uop goal m av) :
    build bop uop goal (u + m) av0 := by
  induction u generalizing av0 with
  | zero => simpa using build_subset hb hr
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a, ha, b, hb', hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb', hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)

theorem reachAv_snoc_noop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av) :
    reachAv bop uop (u + 1) av0 av := Or.inl h

theorem reachAv_snoc_bop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av)
    {a b z : α} (ha : a ∈ av) (hb : b ∈ av) (hab : a ≠ b) (hz : z ∈ bop a b) :
    reachAv bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inl ⟨a, h ha, b, h hb, hab, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)

theorem reachAv_snoc_uop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av)
    {a z : α} (ha : a ∈ av) (hz : z ∈ uop a) :
    reachAv bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inr ⟨a, h ha, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)

theorem liveStep_reachAv {u : ℕ} {av0 s s' : Finset α} {z : α}
    (hr : reachAv bop uop u av0 s) (hs : liveStep bop uop s z s') :
    reachAv bop uop (u + 1) av0 s' := by
  rcases hs with ⟨A, rest, hok, _, hseq, rfl⟩
  have hsub : rest ⊆ s := hseq ▸ Finset.subset_union_right
  rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    have hb : b ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact reachAv_subset_right (reachAv_snoc_bop hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact reachAv_subset_right (reachAv_snoc_uop hr ha hz) (Finset.insert_subset_insert z hsub)

theorem compress_trace {k : ℕ} {av : Finset α} (h : build bop uop goal k av) :
    ∃ zs : List α, zs.length ≤ k ∧ ∃ s ⊆ av, liveTrace bop uop goal zs s := by
  induction k generalizing av with
  | zero => exact ⟨[], Nat.le_refl 0, {goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · obtain ⟨zs, hlen, s, hs, htr⟩ := ih skip
      exact ⟨zs, Nat.le_succ_of_le hlen, s, hs, htr⟩
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, htr⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s : Finset α := ({a, b} : Finset α) ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest,
          ⟨{a, b}, rest, Or.inl ⟨a, b, hab, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, htr⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s : Finset α := {a} ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.singleton_subset_iff.mpr ha) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest,
          ⟨{a}, rest, Or.inr ⟨a, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr

theorem liveTrace_to_build {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) :
    build bop uop goal zs.length s := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; rw [h]; exact Finset.mem_singleton_self goal
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hseq, rfl⟩, htl⟩
    have hb := ih htl
    have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · exact Or.inr (Or.inl ⟨a, hseq ▸ Finset.mem_union_left _ (by simp),
        b, hseq ▸ Finset.mem_union_left _ (by simp), hab, z, hz, build_subset hb hsub⟩)
    · exact Or.inr (Or.inr ⟨a, hseq ▸ Finset.mem_union_left _ (by simp), z, hz, build_subset hb hsub⟩)

theorem liveTrace_card {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) :
    s.card ≤ zs.length + 1 := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; simp [h]
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht := ih htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu := Finset.card_union_le A rest
    rcases hok with ⟨a, b, _, rfl, _⟩ | ⟨a, rfl, _⟩
    · have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      simp only [List.length_cons]; omega
    · simp only [Finset.card_singleton, List.length_cons] at hu ⊢; omega

theorem liveTrace_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    (huop : ∀ a, ∀ z ∈ uop a, D z → D a)
    {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) : ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, rfl, rfl⟩, htl⟩
    obtain ⟨w, hw, hD⟩ := ih htl
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rcases hok with ⟨a, b, _, rfl, hz⟩ | ⟨a, rfl, hz⟩
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨a, Finset.mem_union_left _ (by simp), huop a w hz hD⟩
    · exact ⟨w, Finset.mem_union_right _ hw, hD⟩

theorem liveTrace_tight (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) (hc : s.card = zs.length + 1) :
    ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu := Finset.card_union_le A rest
    rcases hok with ⟨a, b, _, rfl, hz⟩ | ⟨a, rfl, _⟩
    · have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      have hcard' : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      obtain ⟨w, hw, hD⟩ := ih htl hcard'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    · simp only [Finset.card_singleton, List.length_cons] at hu hc; omega

end Live

section Por

variable (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) (goal : ℕ)

def liveStepPor (ls : ℕ) (s : Finset ℕ) (z : ℕ) (s' : Finset ℕ) : Prop :=
  ∃ A rest : Finset ℕ, stepOk bop uop A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def livePor : ℕ → List ℕ → Finset ℕ → Prop
  | _, [], s => s = {goal}
  | ls, z :: zs, s => ∃ s', liveStepPor bop uop ls s z s' ∧ livePor z zs s'

variable {bop uop goal}

theorem livePor_to_trace {ls : ℕ} {zs : List ℕ} {s : Finset ℕ} (h : livePor bop uop goal ls zs s) :
    liveTrace bop uop goal zs s := by
  induction zs generalizing ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩
    exact ⟨s', ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩

lemma swap_or_shorten {s0 s1 s2 : Finset ℕ} {z1 z2 : ℕ}
    (h1 : liveStep bop uop s0 z1 s1) (h2 : liveStep bop uop s1 z2 s2)
    (hnot : ¬ liveStepPor bop uop z1 s1 z2 s2) :
    (∃ s' ⊆ s0, liveStep bop uop s' z1 s2) ∨
    (z2 < z1 ∧ ∃ sm, liveStep bop uop s0 z2 sm ∧ liveStep bop uop sm z1 s2) := by
  rcases h1 with ⟨A1, r1, hok1, hz1_0, hs0, hs1⟩
  rcases h2 with ⟨A2, r2, hok2, hz2_1, hs1', hs2⟩
  have hne : z1 ≠ z2 := fun he => hz2_1 (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
  have hcond : ¬ (z1 = 0 ∨ z1 ∈ A2 ∨ z1 < z2) := fun hc =>
    hnot ⟨A2, r2, hok2, hc, hz2_1, hs1', hs2⟩
  have hz1_nA2 : z1 ∉ A2 := fun hm => hcond (Or.inr (Or.inl hm))
  have hlt : z2 < z1 := by
    have hle : z2 ≤ z1 := Nat.le_of_not_lt (fun h => hcond (Or.inr (Or.inr h)))
    omega
  have hz1_r2 : z1 ∈ r2 := by
    have hm : z1 ∈ A2 ∪ r2 := hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_union.mp hm).resolve_left hz1_nA2
  let Q := r2.erase z1
  have hz1_nQ : z1 ∉ Q := Finset.notMem_erase z1 r2
  have hr2_eq : r2 = insert z1 Q := (Finset.insert_erase hz1_r2).symm
  have hz1_nr1 : z1 ∉ r1 := fun hm => hz1_0 (hs0 ▸ Finset.mem_union_right _ hm)
  have hr1_eq : r1 = A2 ∪ Q := by
    ext x
    have hmem : x ∈ insert z1 r1 ↔ x ∈ insert z1 (A2 ∪ Q) := by
      have : insert z1 r1 = A2 ∪ insert z1 Q := by rw [← hs1, hs1', ← hr2_eq]
      rw [this, Finset.union_insert]
    by_cases hx : x = z1
    · subst hx; simp [hz1_nr1, hz1_nA2, hz1_nQ]
    · simpa [Finset.mem_insert, hx] using hmem
  by_cases hz2_0 : z2 ∈ s0
  · left
    have hz2_nr1 : z2 ∉ r1 := fun hm => hz2_1 (hs1 ▸ Finset.mem_insert_of_mem hm)
    have hz2_A1 : z2 ∈ A1 := (Finset.mem_union.mp (hs0 ▸ hz2_0)).resolve_right hz2_nr1
    refine ⟨A1 ∪ Q, ?_, A1, insert z2 Q, hok1, ?_, ?_, ?_⟩
    · rw [hs0, hr1_eq]; exact Finset.union_subset_union_right Finset.subset_union_right
    · intro hm; exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm)
    · ext x; simp only [Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hz2_A1
        · exact Or.inr h
    · rw [hs2, hr2_eq, Finset.insert_comm]
  · right
    refine ⟨hlt, insert z2 (A1 ∪ Q),
      ⟨A2, A1 ∪ Q, hok2, hz2_0, ?_, rfl⟩,
      ⟨A1, insert z2 Q, hok1, ?_, ?_, ?_⟩⟩
    · rw [hs0, hr1_eq]; ext x; simp only [Finset.mem_union]; tauto
    · intro hm; rcases Finset.mem_insert.mp hm with he | hm'
      · exact hne he
      · exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm')
    · rw [Finset.union_insert]
    · rw [hs2, hr2_eq, Finset.insert_comm]

def listLex : List ℕ → List ℕ → Prop
  | [], [] => False
  | a :: xs, b :: ys => a < b ∨ (a = b ∧ listLex xs ys)
  | _, _ => False

lemma listLex_irrefl : ∀ xs, ¬ listLex xs xs
  | [] => id
  | _ :: xs => fun h => by rcases h with hlt | ⟨_, htl⟩; exact Nat.lt_irrefl _ hlt; exact listLex_irrefl xs htl

lemma listLex_append_left (pfx : List ℕ) {xs ys : List ℕ} (h : listLex xs ys) :
    listLex (pfx ++ xs) (pfx ++ ys) := by
  induction pfx with
  | nil => exact h
  | cons a pfx ih => exact Or.inr ⟨rfl, ih⟩

lemma exists_lex_min : ∀ (t : ℕ) (P : List ℕ → Prop),
    (∃ xs, xs.length = t ∧ P xs) →
    ∃ xs, xs.length = t ∧ P xs ∧ ∀ ys, ys.length = t → P ys → ¬ listLex ys xs := by
  intro t; induction t with
  | zero =>
    intro P ⟨xs, hlen, hP⟩
    have hx : xs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hx
    exact ⟨[], rfl, hP, fun ys hly _ => by rw [List.eq_nil_of_length_eq_zero hly]; exact id⟩
  | succ t ih =>
    intro P hex
    classical
    have hex_hd : ∃ a : ℕ, ∃ tl : List ℕ, tl.length = t ∧ P (a :: tl) := by
      rcases hex with ⟨xs, hlen, hP⟩
      cases xs with
      | nil => simp at hlen
      | cons a tl => exact ⟨a, tl, Nat.succ.inj hlen, hP⟩
    let a0 := Nat.find hex_hd
    have ha0 : ∃ tl : List ℕ, tl.length = t ∧ P (a0 :: tl) := Nat.find_spec hex_hd
    obtain ⟨tl0, htl_len, htl_P, htl_min⟩ := ih (fun tl => P (a0 :: tl)) ha0
    refine ⟨a0 :: tl0, by simp [htl_len], htl_P, fun ys hly hPy hlex => ?_⟩
    cases ys with
    | nil => simp at hly
    | cons b yt =>
      rcases hlex with hlt | ⟨rfl, hlex'⟩
      · exact Nat.find_min hex_hd hlt ⟨yt, Nat.succ.inj hly, hPy⟩
      · exact htl_min yt (Nat.succ.inj hly) hPy hlex'

def traceReach (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) : List ℕ → Finset ℕ → Finset ℕ → Prop
  | [], s0, s => s = s0
  | z :: zs, s0, s => ∃ sm, liveStep bop uop s0 z sm ∧ traceReach bop uop zs sm s

lemma traceReach_append {p q : List ℕ} {s0 s1 s2 : Finset ℕ}
    (h1 : traceReach bop uop p s0 s1) (h2 : traceReach bop uop q s1 s2) :
    traceReach bop uop (p ++ q) s0 s2 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩

lemma traceReach_snoc {p : List ℕ} {s0 s1 s2 : Finset ℕ} {z : ℕ}
    (h1 : traceReach bop uop p s0 s1) (h2 : liveStep bop uop s1 z s2) :
    traceReach bop uop (p ++ [z]) s0 s2 :=
  traceReach_append h1 ⟨s2, h2, rfl⟩

lemma traceReach_to_liveTrace {p q : List ℕ} {s0 s1 : Finset ℕ}
    (h1 : traceReach bop uop p s0 s1) (h2 : liveTrace bop uop goal q s1) :
    liveTrace bop uop goal (p ++ q) s0 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩

lemma traceReach_reachAv {p : List ℕ} {av0 s0 s : Finset ℕ}
    (hsub : s0 ⊆ av0) (h : traceReach bop uop p s0 s) :
    reachAv bop uop p.length av0 s := by
  have h0 : reachAv bop uop 0 av0 s0 := hsub
  have go : ∀ (p : List ℕ) (u : ℕ) (s1 s2 : Finset ℕ),
      reachAv bop uop u av0 s1 → traceReach bop uop p s1 s2 → reachAv bop uop (u + p.length) av0 s2 := by
    intro p; induction p with
    | nil => intro u s1 s2 hr heq; subst heq; simpa using hr
    | cons z p ih =>
      intro u s1 s2 hr ⟨sm, hst, htr⟩
      have hr' := liveStep_reachAv hr hst
      have res := ih (u + 1) sm s2 hr' htr
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using res
  simpa using go p 0 s0 s h0 h

lemma suffix_por_of_min {t : ℕ} {av0 s0 : Finset ℕ} {full_zs : List ℕ} (hs0 : s0 ⊆ av0)
    (hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal zs s)
    (hmin_lex : ∀ ys, ys.length = t → (∃ s' ⊆ av0, liveTrace bop uop goal ys s') → ¬ listLex ys full_zs) :
    ∀ (sfx : List ℕ) (pfx : List ℕ) (s : Finset ℕ),
      pfx ++ sfx = full_zs →
      full_zs.length = t →
      traceReach bop uop pfx s0 s →
      liveTrace bop uop goal sfx s →
      livePor bop uop goal (pfx.getLastD 0) sfx s := by
  intro sfx; induction sfx with
  | nil => intro pfx s _ _ _ htr; exact htr
  | cons z2 sfx ih =>
    intro pfx s heq_full hlen hreach htr
    rcases htr with ⟨s_next, hst2, htr_tl⟩
    have hpor2 : liveStepPor bop uop (pfx.getLastD 0) s z2 s_next := by
      cases hpeq : pfx.reverse with
      | nil =>
        have hp : pfx = [] := List.reverse_eq_nil_iff.mp hpeq
        subst hp
        rcases hst2 with ⟨A, rest, hok, hz, hs, hs'⟩
        exact ⟨A, rest, hok, Or.inl rfl, hz, hs, hs'⟩
      | cons z1 prev_rev =>
        have hp : pfx = prev_rev.reverse ++ [z1] := by
          have := congrArg List.reverse hpeq; simpa using this
        have hlast : pfx.getLastD 0 = z1 := by rw [hp]; simp
        rw [hlast]
        by_contra hnot
        have hsplit : ∃ s_prev, traceReach bop uop prev_rev.reverse s0 s_prev ∧ liveStep bop uop s_prev z1 s := by
          rw [hp] at hreach
          have go : ∀ L s_cur, traceReach bop uop (L ++ [z1]) s_cur s →
              ∃ s_prev, traceReach bop uop L s_cur s_prev ∧ liveStep bop uop s_prev z1 s := by
            intro L; induction L with
            | nil =>
              intro s_cur hr
              simp only [List.nil_append] at hr
              unfold traceReach at hr
              rcases hr with ⟨sm, hs1, hsm⟩
              unfold traceReach at hsm; subst hsm
              exact ⟨s_cur, rfl, hs1⟩
            | cons u us ihp =>
              intro s_cur hr
              change ∃ sm, liveStep bop uop s_cur u sm ∧ traceReach bop uop (us ++ [z1]) sm s at hr
              rcases hr with ⟨sm, hsu, htr_u⟩
              obtain ⟨s_prev, htr_p, hst1⟩ := ihp sm htr_u
              exact ⟨s_prev, ⟨sm, hsu, htr_p⟩, hst1⟩
          exact go prev_rev.reverse s0 hreach
        obtain ⟨s_prev, hr_prev, hst1⟩ := hsplit
        rcases swap_or_shorten hst1 hst2 hnot with ⟨s', hs'sub, hst_short⟩ | ⟨hlt, sm, hst_a, hst_b⟩
        · have hr_av : reachAv bop uop prev_rev.reverse.length av0 s' :=
            reachAv_subset_right (traceReach_reachAv hs0 hr_prev) hs'sub
          have htr_short : liveTrace bop uop goal (z1 :: sfx) s' := ⟨s_next, hst_short, htr_tl⟩
          have hb_tl : build bop uop goal (1 + sfx.length) s' := by
            simpa [Nat.add_comm] using liveTrace_to_build htr_short
          have hb_all : build bop uop goal (prev_rev.reverse.length + (1 + sfx.length)) av0 :=
            reachAv_build hr_av hb_tl
          obtain ⟨zs', hzs'_le, s_w, hs_w, htr_w⟩ := compress_trace hb_all
          have hlt_t : zs'.length < t := by
            rw [← heq_full, hp] at hlen; simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
          exact hmin_len zs' hlt_t s_w hs_w htr_w
        · let ys := prev_rev.reverse ++ (z2 :: z1 :: sfx)
          have htr_ys : liveTrace bop uop goal ys s0 :=
            traceReach_to_liveTrace hr_prev ⟨sm, hst_a, ⟨s_next, hst_b, htr_tl⟩⟩
          have hlen_ys : ys.length = t := by
            rw [← heq_full, hp] at hlen; simp only [ys, List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
          have hlex : listLex ys full_zs := by
            have heq : full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx) := by rw [← heq_full, hp]; simp
            rw [heq]; exact listLex_append_left prev_rev.reverse (Or.inl hlt)
          exact hmin_lex ys hlen_ys ⟨s0, hs0, htr_ys⟩ hlex
    have hreach' : traceReach bop uop (pfx ++ [z2]) s0 s_next := traceReach_snoc hreach hst2
    have heq' : (pfx ++ [z2]) ++ sfx = full_zs := by simpa [List.append_assoc] using heq_full
    have hlast' : (pfx ++ [z2]).getLastD 0 = z2 := by simp
    have htl_por := ih (pfx ++ [z2]) s_next heq' hlen hreach' htr_tl
    rw [hlast'] at htl_por
    exact ⟨s_next, hpor2, htl_por⟩

theorem exists_min_por {k : ℕ} {av0 : Finset ℕ} (h : build bop uop goal k av0) :
    ∃ zs : List ℕ, zs.length ≤ k ∧ ∃ s ⊆ av0, livePor bop uop goal 0 zs s := by
  classical
  obtain ⟨zs0, hle0, s0, hs0, htr0⟩ := compress_trace h
  have hex : ∃ t : ℕ, ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal zs s :=
    ⟨zs0.length, zs0, rfl, s0, hs0, htr0⟩
  let t := Nat.find hex
  have ht_le : t ≤ k := le_trans (Nat.find_min' hex ⟨zs0, rfl, s0, hs0, htr0⟩) hle0
  have ht_spec : ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal zs s := Nat.find_spec hex
  have hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal zs s := by
    intro zs hlt s hs htr
    exact Nat.find_min hex hlt ⟨zs, rfl, s, hs, htr⟩
  obtain ⟨zs, hzs_len, ⟨s, hs, htr⟩, hlex_min⟩ :=
    exists_lex_min t (fun xs => ∃ s ⊆ av0, liveTrace bop uop goal xs s) ht_spec
  refine ⟨zs, hzs_len ▸ ht_le, s, hs, ?_⟩
  have hpor := suffix_por_of_min hs hmin_len hlex_min zs [] s rfl hzs_len rfl htr
  simpa using hpor

end Por

section Lists

theorem all_first {β : Type} (L : List β) (f : β → Bool) (c : ℕ)
    (h1 : (L.take c).all f = true) (h2 : (L.drop c).all f = true) : L.all f = true := by
  rw [← List.take_append_drop c L, List.all_append, h1, h2]; rfl

theorem all_next {β : Type} (L : List β) (f : β → Bool) (s c : ℕ)
    (h1 : ((L.drop s).take c).all f = true) (h2 : (L.drop (s + c)).all f = true) :
    (L.drop s).all f = true := by
  have h2' : ((L.drop s).drop c).all f = true := by rwa [List.drop_drop]
  rw [← List.take_append_drop c (L.drop s), List.all_append, h1, h2']; rfl

theorem all_map_eq {α β : Type} (L : List α) (g : α → β) (f : β → Bool)
    (h : (L.map g).all f = true) : L.all (fun x => f (g x)) = true := by
  simpa [List.all_map] using h

theorem ball_nil {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := fun _ h => nomatch h

theorem ball_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) (hl _)

theorem singleton_list_map {α : Type} {f : α → ℕ} {goal : ℕ} {ws : List α}
    (hn : (ws.map f).Nodup) (hs : (ws.map f).toFinset = {goal}) :
    ∃ a, ws = [a] ∧ f a = goal := by
  have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => exact ⟨w, rfl, by simpa using hs⟩
    | cons => simp at hc

lemma split_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
    ∃ l0 l1 post, ws = l0 ++ (a :: (l1 ++ (b :: post))) ∨ ws = l0 ++ (b :: (l1 ++ (a :: post))) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha'
    · rcases hb with rfl | hb'
      · exact absurd rfl hab
      · obtain ⟨l1, post, rfl⟩ := List.append_of_mem hb'
        exact ⟨[], l1, post, Or.inl rfl⟩
    · rcases hb with rfl | hb'
      · obtain ⟨l1, post, rfl⟩ := List.append_of_mem ha'
        exact ⟨[], l1, post, Or.inr rfl⟩
      · obtain ⟨l0, l1, post, h | h⟩ := ih ha' hb'
        · exact ⟨x :: l0, l1, post, Or.inl (by simp [h])⟩
        · exact ⟨x :: l0, l1, post, Or.inr (by simp [h])⟩

end Lists

section BitPacked

lemma land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl

theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl

def laneVal (x l : ℕ) : ℕ := (x >>> (6 * l)) &&& 63

lemma laneVal_eq (x l : ℕ) : laneVal x l = (x / 64 ^ l) % 64 := by
  unfold laneVal
  have h63 : (63 : ℕ) = 2 ^ 6 - 1 := by decide
  have h64 : (64 : ℕ) ^ l = 2 ^ (6 * l) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [Nat.shiftRight_eq_div_pow, h63, Nat.and_two_pow_sub_one_eq_mod, h64]

lemma laneVal_zero (x : ℕ) : laneVal x 0 = x % 64 := by rw [laneVal_eq]; simp

lemma laneVal_succ (x l : ℕ) : laneVal x (l + 1) = laneVal (x / 64) l := by
  rw [laneVal_eq, laneVal_eq, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

lemma laneVal_lt64 (x l : ℕ) : laneVal x l < 64 := by
  rw [laneVal_eq]; exact Nat.mod_lt _ (by decide)

lemma laneVal_eq_zero_of_lt {x L l : ℕ} (hx : x < 64 ^ L) (hl : L ≤ l) : laneVal x l = 0 := by
  rw [laneVal_eq]
  have hle : 64 ^ L ≤ 64 ^ l := Nat.pow_le_pow_right (by decide) hl
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hx hle)]

lemma laneVal_land (x y l : ℕ) : laneVal (x &&& y) l = laneVal x l &&& laneVal y l := by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl

lemma laneVal_lor (x y l : ℕ) : laneVal (x ||| y) l = laneVal x l ||| laneVal y l := by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl

lemma laneVal_add_packed : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, laneVal x l + laneVal y l < 64) →
    x + y < 64 ^ L ∧ ∀ l < L, laneVal (x + y) l = laneVal x l + laneVal y l := by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hsum
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy' : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0 : x % 64 + y % 64 < 64 := by simpa [laneVal_zero] using hsum 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, laneVal (x / 64) l + laneVal (y / 64) l < 64 := fun l hl => by
      simpa [laneVal_succ] using hsum (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hdiv : (x + y) / 64 = x / 64 + y / 64 := by omega
    have hmod : (x + y) % 64 = x % 64 + y % 64 := by omega
    refine ⟨?_, fun l hl => ?_⟩
    · have : 64 ^ (L + 1) = 64 * 64 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    · cases l with
      | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
      | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)

lemma laneVal_sub_packed : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, laneVal y l ≤ laneVal x l) →
    x - y < 64 ^ L ∧ ∀ l < L, laneVal (x - y) l = laneVal x l - laneVal y l := by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hle
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy' : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0 : y % 64 ≤ x % 64 := by simpa [laneVal_zero] using hle 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, laneVal (y / 64) l ≤ laneVal (x / 64) l := fun l hl => by
      simpa [laneVal_succ] using hle (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hge_div : y / 64 ≤ x / 64 := by
      by_contra hlt
      have hgt : x / 64 < y / 64 := Nat.lt_of_not_le hlt
      have : ∀ (k a b : ℕ), a < 64 ^ k → b < 64 ^ k → (∀ l < k, laneVal b l ≤ laneVal a l) → b ≤ a := by
        intro k; induction k with
        | zero => intro a b ha hb _; simp at ha hb; omega
        | succ k ihk =>
          intro a b ha hb h
          have ha' : a / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using ha)
          have hb' : b / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hb)
          have hhd : b % 64 ≤ a % 64 := by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ k)
          have htl := ihk (a / 64) (b / 64) ha' hb' (fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl))
          omega
      exact absurd (this L (x / 64) (y / 64) hx' hy' htail) (Nat.not_le_of_gt hgt)
    have hdiv : (x - y) / 64 = x / 64 - y / 64 := by omega
    have hmod : (x - y) % 64 = x % 64 - y % 64 := by omega
    refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx, fun l hl => ?_⟩
    cases l with
    | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
    | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)

def packedGuard : ℕ → ℕ
  | 0 => 0
  | L + 1 => 32 + 64 * packedGuard L

def packedBInit (K : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, lb) :: rest => (32 + K - lb) + 64 * packedBInit K rest

lemma packedGuard_lt (L : ℕ) : packedGuard L < 64 ^ L := by
  induction L with
  | zero => decide
  | succ L ih =>
    unfold packedGuard; rw [Nat.pow_succ, Nat.mul_comm]; omega

lemma laneVal_packedGuard (L l : ℕ) (hl : l < L) : laneVal (packedGuard L) l = 32 := by
  induction L generalizing l with
  | zero => omega
  | succ L ih =>
    unfold packedGuard
    cases l with
    | zero => rw [laneVal_zero]; omega
    | succ l =>
      rw [laneVal_succ]
      have hdiv : (32 + 64 * packedGuard L) / 64 = packedGuard L := by omega
      rw [hdiv]; exact ih l (Nat.lt_of_succ_lt_succ hl)

lemma laneVal_guard_iff : ∀ (L x : ℕ), x < 64 ^ L →
    (x &&& packedGuard L = packedGuard L ↔ ∀ l < L, 32 ≤ laneVal x l) := by
  intro L; induction L with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by simp at hx; omega
    subst hx0; simp [packedGuard]
  | succ L ih =>
    intro x hx
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hsplit : ∀ a b : ℕ, (a &&& b = b) ↔ (a % 64 &&& b % 64 = b % 64 ∧ (a / 64) &&& (b / 64) = b / 64) := by
      intro a b
      constructor
      · intro h; constructor
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
          by_cases hr : r < 6
          · simp only [hr, decide_true, Bool.true_and]; rw [← Nat.testBit_land, h]
          · simp [hr]
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, ← Nat.testBit_land, h]
      · rintro ⟨hlo, hhi⟩
        apply Nat.eq_of_testBit_eq; intro r
        by_cases hr : r < 6
        · have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          have h1 := congrArg (fun n => n.testBit r) hlo
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at h1
          simp only [hr, decide_true, Bool.true_and] at h1
          rw [Nat.testBit_land]; exact h1
        · have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          have hr' : r = (r - 6) + 6 := by omega
          have h1 := congrArg (fun n => n.testBit (r - 6)) hhi
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow] at h1
          rw [hr', Nat.testBit_land]; exact h1
    rw [hsplit]
    unfold packedGuard
    have hm : (32 + 64 * packedGuard L) % 64 = 32 := by omega
    have hd : (32 + 64 * packedGuard L) / 64 = packedGuard L := by omega
    rw [hm, hd, ih (x / 64) hx']
    have hbit32 : ∀ v < 64, (v &&& 32 = 32 ↔ 32 ≤ v) := by decide
    rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
    constructor
    · rintro ⟨h0, htl⟩ l hl
      cases l with
      | zero => rw [laneVal_zero]; exact h0
      | succ l => rw [laneVal_succ]; exact htl l (Nat.lt_of_succ_lt_succ hl)
    · intro h; exact ⟨by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ L),
        fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl)⟩

lemma packedBInit_props (K : ℕ) (lanes : List (ℕ × ℕ))
    (hK : K ≤ 30) (hLb : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 19 + K) :
    packedBInit K lanes < 64 ^ lanes.length ∧
    ∀ l < lanes.length, laneVal (packedBInit K lanes) l = 32 + K - (lanes.getD l (0, 0)).2 := by
  induction lanes with
  | nil => exact ⟨by simp [packedBInit], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    have hp := hLb p (by simp)
    obtain ⟨hlt, hl_eq⟩ := ih (fun q hq => hLb q (List.mem_cons_of_mem _ hq))
    have hval : 32 + K - p.2 < 64 := by omega
    unfold packedBInit
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; omega
    · cases l with
      | zero => rw [laneVal_zero]; simp only [List.getD_cons_zero]; omega
      | succ l =>
        rw [laneVal_succ]
        have hdiv : ((32 + K - p.2) + 64 * packedBInit K rest) / 64 = packedBInit K rest := by omega
        rw [hdiv]; simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)

lemma lt_64_pow_land_left {x y L : ℕ} (hx : x < 64 ^ L) : x &&& y < 64 ^ L :=
  lt_of_le_of_lt Nat.and_le_left hx

lemma bit01_or {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u ||| v) ≤ 1 ∧ ((u ||| v) = 1 → u = 1 ∨ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide

lemma bit01_and {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u &&& v) ≤ 1 ∧ ((u &&& v) = 1 → u = 1 ∧ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide

lemma bit01_and_add {x y : ℕ} (hx : x ≤ 1) (hy : y ≤ 1) :
    (x = 0 ∧ y = 0 → (x &&& y) = 0 ∧ x + y = 0) ∧
    (x = 1 ∨ y = 1 → x + y = (x &&& y) + 1) := by
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma bit01_closed_and {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa ||| ba) ||| (ab &&& bb)) := by
  rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide

lemma bit01_closed_or {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa &&& ba) ||| (ab ||| bb)) := by
  rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide

lemma bit01_le1_and {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
    ((u ||| x) ||| (v &&& y)) ≤ 1 := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma bit01_le1_or {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
    ((u &&& x) ||| (v ||| y)) ≤ 1 := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma lt_64_pow_lor {x y L : ℕ} (hx : x < 64 ^ L) (hy : y < 64 ^ L) : x ||| y < 64 ^ L := by
  have h64 : (64 : ℕ) ^ L = 2 ^ (6 * L) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [h64] at hx hy ⊢
  exact Nat.or_lt_two_pow hx hy

end BitPacked

section MaskOps

def bopM (M a b : ℕ) : Finset ℕ := ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def uopM (M a : ℕ) : Finset ℕ := ({M ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def inAvailM (M : ℕ) (av : Finset ℕ) (x : ℕ) : Prop := x = 0 ∨ x = M ∨ x ∈ av

lemma bopM_comm (M a b : ℕ) : bopM M a b = bopM M b a := by
  simp [bopM, Nat.and_comm, Nat.or_comm, Finset.pair_comm]

lemma restrict_and (M a b : ℕ) : (a &&& b) &&& M = (a &&& M) &&& (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl

lemma restrict_or (M a b : ℕ) : (a ||| b) &&& M = (a &&& M) ||| (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl

lemma restrict_xor {M M' : ℕ} (hsub : M' &&& M = M') (a : ℕ) : (M ^^^ a) &&& M' = M' ^^^ (a &&& M') := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) hsub
  simp only [Nat.testBit_land, Nat.testBit_xor] at hm ⊢
  revert hm; cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp

lemma land_self_of_sub {M x : ℕ} (h : x &&& M = x) : x &&& M = x := h
lemma lor_M_of_sub {M x : ℕ} (h : x &&& M = x) : x ||| M = M := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) h
  simp only [Nat.testBit_land, Nat.testBit_lor] at hm ⊢
  revert hm; cases x.testBit r <;> cases M.testBit r <;> simp

lemma restrict_step_bop {M M' : ℕ} (av : Finset ℕ) {a b z : ℕ}
    (ha : inAvailM M' av (a &&& M')) (hb : inAvailM M' av (b &&& M'))
    (hz : z ∈ bopM M a b) :
    inAvailM M' av (z &&& M') ∨
    (∃ a' ∈ av, ∃ b' ∈ av, a' ≠ b' ∧ (z &&& M') ∈ bopM M' a' b') := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  by_cases h0 : z &&& M' = 0
  · exact Or.inl (Or.inl h0)
  · by_cases h1 : z &&& M' = M'
    · exact Or.inl (Or.inr (Or.inl h1))
    · rcases hz.1 with rfl | rfl
      · rw [restrict_and] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · simp [ha0] at h0
        · left; rw [ha1, Nat.and_comm, restrict_and]; simpa [Nat.and_self] using hb
        · rcases hb with hb0 | hb1 | hbm
          · simp [hb0] at h0
          · left; rw [hb1, Nat.and_assoc, Nat.and_self]; exact Or.inr (Or.inr ham)
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.and_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
      · rw [restrict_or] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · left; rw [ha0, Nat.zero_or]; exact hb
        · rw [ha1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])] at h1
          exact absurd rfl h1
        · rcases hb with hb0 | hb1 | hbm
          · left; rw [hb0, Nat.or_zero]; exact Or.inr (Or.inr ham)
          · rw [hb1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])] at h1
            exact absurd rfl h1
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.or_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩

lemma restrict_step_uop {M M' : ℕ} (hsub : M' &&& M = M') (av : Finset ℕ) {a z : ℕ}
    (ha : inAvailM M' av (a &&& M')) (hz : z ∈ uopM M a) :
    inAvailM M' av (z &&& M') ∨ (∃ a' ∈ av, (z &&& M') ∈ uopM M' a') := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  rw [restrict_xor hsub]
  rcases ha with ha0 | ha1 | ham
  · left; right; left; simp [ha0]
  · left; left; simp [ha1]
  · by_cases h0 : M' ^^^ (a &&& M') = 0
    · exact Or.inl (Or.inl h0)
    · by_cases h1 : M' ^^^ (a &&& M') = M'
      · exact Or.inl (Or.inr (Or.inl h1))
      · exact Or.inr ⟨a &&& M', ham, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, h0, h1⟩⟩

def isFlatOn (M' w : ℕ) : Bool := decide (w &&& M' = 0 ∨ w &&& M' = M')

lemma isFlatOn_iff (M' w : ℕ) : isFlatOn M' w = true ↔ (w &&& M' = 0 ∨ w &&& M' = M') := by
  unfold isFlatOn; simp

theorem liveTrace_proj_submat {M M' target : ℕ} (hsub : M' &&& M = M')
    (ht0 : target &&& M' ≠ 0) (ht1 : target &&& M' ≠ M') :
    ∀ (zs : List ℕ) (s : Finset ℕ) (av : Finset ℕ),
      liveTrace (bopM M) (uopM M) target zs s →
      (∀ w ∈ s, inAvailM M' av (w &&& M')) →
      ∃ m, m + (s.filter (fun w => isFlatOn M' w = true)).card ≤ zs.length ∧
        build (bopM M') (uopM M') (target &&& M') m av := by
  intro zs; induction zs with
  | nil =>
    intro s av htr hinv
    change s = {target} at htr; subst htr
    have hnf : isFlatOn M' target = false := by
      cases h : isFlatOn M' target
      · rfl
      · rcases (isFlatOn_iff M' target).mp h with h0 | h1
        · exact absurd h0 ht0
        · exact absurd h1 ht1
    have hfc : ({target} : Finset ℕ).filter (fun w => isFlatOn M' w = true) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl; simp [hnf]
    refine ⟨0, by simp [hfc], ?_⟩
    rcases hinv target (Finset.mem_singleton_self _) with h0 | h1 | hm
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hm
  | cons z zs ih =>
    intro s av htr hinv
    rcases htr with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hinv_rest : ∀ w ∈ rest, inAvailM M' av (w &&& M') := fun w hw =>
      hinv w (hs ▸ Finset.mem_union_right _ hw)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have hb_mem : b ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hb_inv := hinv b hb_mem
      have hcard_s : (s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card +
          (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0) := by
        rw [hs, Finset.filter_union]
        have hu := Finset.card_union_le (({a, b} : Finset ℕ).filter (fun w => isFlatOn M' w = true))
          (rest.filter (fun w => isFlatOn M' w = true))
        have hpair : (({a, b} : Finset ℕ).filter (fun w => isFlatOn M' w = true)).card ≤
            (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0) := by
          rw [Finset.filter_insert, Finset.filter_singleton]
          split_ifs
          · exact le_trans (Finset.card_insert_le _ _) (by simp)
          · simp
          · simp
          · simp
        omega
      have hcard_s' : ((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' z = true then 1 else 0) := by
        rw [Finset.filter_insert]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      have hboth_flat : isFlatOn M' a = true → isFlatOn M' b = true → isFlatOn M' z = true := by
        intro hfa hfb
        rw [isFlatOn_iff] at hfa hfb ⊢
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz.1 with rfl | rfl
        · rw [restrict_and]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
        · rw [restrict_or]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
      by_cases htriv : isFlatOn M' a = true ∨ isFlatOn M' b = true ∨ isFlatOn M' z = true
      · have hz_in : inAvailM M' av (z &&& M') := by
          rcases htriv with hfa | hfb | hfz
          · rcases (isFlatOn_iff M' a).mp hfa with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h0]; left; simp
              · rw [restrict_or, h0, Nat.zero_or]; exact hb_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hb_inv
              · rw [restrict_or, h1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (isFlatOn_iff M' b).mp hfb with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h0]; left; simp
              · rw [restrict_or, h0, Nat.or_zero]; exact ha_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h1, Nat.and_assoc, Nat.and_self]; exact ha_inv
              · rw [restrict_or, h1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (isFlatOn_iff M' z).mp hfz with h0 | h1
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
        refine ⟨m', ?_, hb'⟩
        simp only [List.length_cons]
        cases hfa : isFlatOn M' a <;> cases hfb : isFlatOn M' b
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · have hfz := hboth_flat hfa hfb
          simp only [hfa, hfb, hfz, ↓reduceIte] at hcard_s hcard_s'; omega
      · push Not at htriv
        obtain ⟨hfa, hfb, hfz⟩ := htriv
        have hfa' : isFlatOn M' a = false := Bool.eq_false_iff.mpr hfa
        have hfb' : isFlatOn M' b = false := Bool.eq_false_iff.mpr hfb
        have hfz' : isFlatOn M' z = false := Bool.eq_false_iff.mpr hfz
        simp only [hfa', hfb', hfz', Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcard_s hcard_s'
        rcases restrict_step_bop av ha_inv hb_inv hz with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hbm'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hbm'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hbm'⟩ := ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inl ⟨a', ha', b', hb', hab', z &&& M', hz', hbm'⟩)⟩
    · have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hzeq : z = M ^^^ a := (Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
      have hflat_eq : isFlatOn M' z = isFlatOn M' a := by
        rw [hzeq, Bool.eq_iff_iff, isFlatOn_iff, isFlatOn_iff, restrict_xor hsub]
        constructor
        · rintro (h0 | h1)
          · right; have := congrArg (M' ^^^ ·) h0; simpa [← Nat.xor_assoc] using this
          · left; have := congrArg (M' ^^^ ·) h1; simpa [← Nat.xor_assoc] using this
        · rintro (h0 | h1)
          · right; simp [h0]
          · left; simp [h1]
      have hcard_s : (s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0) := by
        rw [hs, Finset.filter_union, Finset.filter_singleton]
        have hu := Finset.card_union_le (if isFlatOn M' a = true then {a} else ∅)
          (rest.filter (fun w => isFlatOn M' w = true))
        split_ifs at hu ⊢ <;> simp only [Finset.card_singleton, Finset.card_empty] at hu <;> omega
      have hcard_s' : ((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0) := by
        rw [Finset.filter_insert, hflat_eq]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      by_cases hfa : isFlatOn M' a = true
      · have hz_in : inAvailM M' av (z &&& M') := by
          rcases (isFlatOn_iff M' z).mp (hflat_eq ▸ hfa) with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
        exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
      · rcases restrict_step_uop hsub av ha_inv hz with hz_in | ⟨a', ha', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hb'⟩ := ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inr ⟨a', ha', z &&& M', hz', hb'⟩)⟩

end MaskOps

section Encoding

def enc : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * enc l

theorem testBit_enc (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [enc]
  | cons b l ih =>
    cases i with
    | zero => simp only [enc, Nat.testBit_zero, List.getD_cons_zero]; cases b <;> simp
    | succ i =>
      rw [Nat.testBit_add_one, List.getD_cons_succ, ← ih i]
      congr 1; simp only [enc]; cases b
      · simp
      · simp; omega

def loOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.1)
def hiOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.2)

lemma getD_map_bool {α : Type} (l : List α) (f : α → Bool) (r : ℕ) :
    (l.map f).getD r false = if h : r < l.length then f l[r] else false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < l.length
  · simp [h]
  · simp [h]

lemma testBit_loOf (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (loOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].1 else false := by
  rw [loOf, testBit_enc, getD_map_bool]

lemma testBit_hiOf (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (hiOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].2 else false := by
  rw [hiOf, testBit_enc, getD_map_bool]

lemma loOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a &&& b) = loOf pairs a &&& loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, testBit_loOf, testBit_loOf, testBit_loOf]
  split_ifs <;> simp

lemma loOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a ||| b) = loOf pairs a ||| loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, testBit_loOf, testBit_loOf, testBit_loOf]
  split_ifs <;> simp

lemma hiOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a &&& b) = hiOf pairs a &&& hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, testBit_hiOf, testBit_hiOf, testBit_hiOf]
  split_ifs <;> simp

lemma hiOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a ||| b) = hiOf pairs a ||| hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, testBit_hiOf, testBit_hiOf, testBit_hiOf]
  split_ifs <;> simp

lemma loOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.1 = true) (a : ℕ) :
    loOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ loOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_loOf, testBit_loOf]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]

lemma hiOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.2 = true) (a : ℕ) :
    hiOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ hiOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_hiOf, testBit_hiOf]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]

def mkPairs (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
  (cells.filter fun b => M.testBit b && target.testBit b).flatMap fun p =>
    (cells.filter fun b => M.testBit b && !target.testBit b).map fun q => (p, q)

lemma valid_mkPairs (M target : ℕ) (cells : List ℕ) :
    ∀ pq ∈ mkPairs M target cells,
      M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
  intro pq hpq
  simp only [mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hpq
  rcases hpq with ⟨p, ⟨_, hMp, htp⟩, q, ⟨_, hMq, htq⟩, rfl⟩
  exact ⟨hMp, htp, hMq, htq⟩

end Encoding

structure W where
  tt : ℕ
  lo : ℕ
  hi : ℕ
  s0 : ℕ
  s1 : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  deriving DecidableEq

structure St where
  ls : ℕ
  pz : ℕ
  ws : List W
  deriving DecidableEq

section FastEval

def st (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f (Nat.succ m)) n

def stT {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) n

theorem st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
theorem stT_eq {α : Type} (n : ℕ) (f : ℕ → α) : stT n f = f n := by cases n <;> rfl

def orB (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y true x
theorem orB_eq (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl

def porOk (ls a b s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
        true (Nat.beq b ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)

def porOk1 (ls a s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)

theorem porOk_of (ls a b s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls = b ∨ ls < s) : porOk ls a b s = true := by
  unfold porOk; simp only [brec]
  rcases h with rfl | h | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all

theorem porOk1_of (ls a s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls < s) : porOk1 ls a s = true := by
  unfold porOk1; simp only [brec]
  rcases h with rfl | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all

def wsep (d : Bool) (w : W) : ℕ := Bool.rec (motive := fun _ => ℕ) w.s0 w.s1 d

def ncuts (d : Bool) (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (wsep d w) ih) ws

theorem ncuts_nil (d : Bool) : ncuts d [] = 0 := rfl
theorem ncuts_cons (d : Bool) (w : W) (ws : List W) : ncuts d (w :: ws) = (wsep d w) ||| ncuts d ws := rfl

theorem ncuts_append (d : Bool) (l1 l2 : List W) : ncuts d (l1 ++ l2) = ncuts d l1 ||| ncuts d l2 := by
  induction l1 with
  | nil => simp [ncuts_nil]
  | cons x xs ih => simp [ncuts_cons, ih, Nat.or_assoc]

theorem testBit_ncuts (d : Bool) (ws : List W) (r : ℕ) :
    (ncuts d ws).testBit r = ws.any (fun w => (wsep d w).testBit r) := by
  induction ws with
  | nil => simp [ncuts_nil]
  | cons w ws ih => simp [ncuts_cons, ih]

def disjPairGo (m60 : ℕ) (ws : List W) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) m60)
    (fun w tl ih =>
      stT (Nat.land w.hi w.s1) (fun wA =>
      stT (ncuts true tl) (fun suf =>
      fun r0 sA =>
        Bool.rec (motive := fun _ => Bool)
          (st (Nat.lor r0 w.s0) (fun r1 =>
           st (Nat.lor sA wA) (fun s1 =>
             Bool.rec (motive := fun _ => Bool)
               (Bool.rec (motive := fun _ => Bool)
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                   (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60)))
                 (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                 (Nat.beq s1 sA))
               (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60))
               (Nat.beq r1 r0))))
          true (Nat.beq (Nat.lor r0 sA) m60))))
    ws

def disjPair (m60 : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (disjPairGo m60 ws 0 0) true (Nat.beq (ncuts false ws) m60)

def memW (z : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun x _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq z x.tt))
    ws

theorem memW_eq (z : ℕ) (ws : List W) : memW z ws = (ws.map W.tt).contains z := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (motive := fun _ => Bool) (memW z xs) true (Nat.beq z x.tt) = _
    rw [brec, ih, List.map_cons, List.contains_cons]
    have hq : Nat.beq z x.tt = (z == x.tt) := rfl
    rw [hq]; cases z == x.tt <;> simp

def isFreshW (cell z : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (memW z ws))
      false (Nat.beq z cell))
    false (Nat.beq z 0)

theorem isFreshW_true {cell z : ℕ} {ws : List W} (h0 : z ≠ 0) (h1 : z ≠ cell) (hm : z ∉ ws.map W.tt) :
    isFreshW cell z ws = true := by
  unfold isFreshW; simp only [brec, memW_eq]
  have b0 : Nat.beq z 0 = false := by
    cases h : Nat.beq z 0
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h0
  have b1 : Nat.beq z cell = false := by
    cases h : Nat.beq z cell
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h1
  have bm : (ws.map W.tt).contains z = false := by
    cases h : (ws.map W.tt).contains z
    · rfl
    · exact absurd (List.contains_iff_mem.mp h) hm
  simp only [b0, b1, bm, Bool.false_eq_true, ↓reduceIte]

def revK (xs acc : List W) (k : List W → Bool) : Bool :=
  List.rec (motive := fun _ => List W → Bool) (fun acc => k acc)
    (fun x _ ih acc => ih (x :: acc)) xs acc

theorem revK_eq (xs : List W) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp

def isGoalW (target : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a.tt target) (fun _ _ _ => false) t) ws

theorem isGoalW_eq (target : ℕ) (ws : List W) : isGoalW target ws = (ws.map W.tt == [target]) := by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [isGoalW]; rfl
    | cons _ _ => simp [isGoalW]

def reach1W (target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
        (fun _ _ _ => false) t2)
      t)
    ws

def reach2W (cell target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (st (Nat.land a.tt b.tt) fun ab =>
         st (Nat.lor a.tt b.tt) fun aob =>
           orB (Nat.beq a.tt target)
           (orB (Nat.beq b.tt target)
           (orB (Nat.beq ab target)
           (orB (Nat.beq aob target)
           (orB (Nat.beq ab ngoal)
           (orB (Nat.beq aob ngoal)
             (st (Nat.xor cell a.tt) fun na =>
              st (Nat.xor cell b.tt) fun nb =>
                orB (Nat.beq (Nat.land na b.tt) target)
                (orB (Nat.beq (Nat.lor na b.tt) target)
                (orB (Nat.beq (Nat.land a.tt nb) target)
                     (Nat.beq (Nat.lor a.tt nb) target))))))))))
        (fun c t3 _ => List.rec (motive := fun _ => Bool)
          (st (Nat.land a.tt b.tt) fun ab =>
           st (Nat.lor a.tt b.tt) fun aob =>
             orB (Nat.beq a.tt target)
             (orB (Nat.beq b.tt target)
             (orB (Nat.beq c.tt target)
             (orB (Nat.beq (Nat.land ab c.tt) target)
             (orB (Nat.beq (Nat.lor aob c.tt) target)
             (orB (Nat.beq (Nat.lor ab c.tt) target)
             (orB (Nat.beq (Nat.land aob c.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
                  (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
          (fun _ _ _ => false) t3)
        t2)
      t)
    ws

def lenW (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws

theorem lenW_eq (ws : List W) : lenW ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change lenW _ + 1 = _ + 1; rw [ih]

def callChk (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls z : ℕ) (c : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (next ls z c) (Bool.rec (motive := fun _ => Bool) false (next ls z c) (disjPair m60 c)) chkS)
    (Bool.rec (motive := fun _ => Bool) false (next ls z c) (Nat.beq (ncuts false c) m60))
    chkT

def bOneG (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt x y zc pz0 : ℕ) : Bool :=
  (st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
   st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
   st (Nat.xor zlo zhi) fun zs1 =>
   st (Nat.land zlo zs1) fun zs0 =>
   st (Nat.lor (Nat.lor pmCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 zs1 d)) fun baseZ =>
    revK mid post fun m => revK pre m fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (callChk m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble (Nat.sub sz 1) maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: a :: r))
                (Nat.beq (Nat.lor baseZ sa) m60))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble sz maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 b.c) fun pzb =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: b :: r))
                (Nat.beq (Nat.lor baseZ sb) m60))
              (Nat.beq (Nat.land pzb guard) guard))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
            Bool.rec (motive := fun _ => Bool) false
              (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: a :: b :: r))
              (Nat.beq (Nat.land pzab guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))))

def bOneL (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt : ℕ) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
  st (Nat.lor x y) fun zc =>
  st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (bOneG m60 guard d maxNext sz next a b sa sb pmCut pre mid post isOr tt x y zc pz0)
        (isFreshW cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)

def bOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (bOneL cell m60 guard d maxNext sz pz next ws a b sa sb pmCut pre mid post isOr tt)
      (porOk ls a.tt b.tt tt)

def bInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (sa : ℕ) (pre : List W) (rem mid : List W) (pmCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid pmCut =>
      st (wsep d b) fun sb =>
        Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) (ih (b :: mid) (Nat.lor pmCut sb)) true
            (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
          true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false))
    rem mid pmCut

def bOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      st (wsep d a) fun sa =>
        Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut sa)) true
          (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
    rem pre preCut

def uOneG (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a : W) (preCut : ℕ) (pre post : List W) (tt pz0 : ℕ) : Bool :=
  (st (Nat.xor m60 a.lo) fun zlo =>
   st (Nat.xor m60 a.hi) fun zhi =>
   st (Nat.land a.hi a.s1) fun zs0 =>
   st (Nat.lor (Nat.lor preCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 a.s1 d)) fun baseZ =>
    revK pre post fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pz0 (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pza (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: a :: r))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))

def uOneL (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) (tt : ℕ) : Bool :=
  st (Nat.sub pz a.c) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (uOneG m60 guard d maxNext sz next a preCut pre post tt pz0)
        (isFreshW cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)

def uOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) : Bool :=
  st (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (uOneL cell m60 guard d maxNext sz pz next ws a preCut pre post tt)
      (porOk1 ls a.tt tt)

def uAux (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut (wsep d a))) true
        (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post))
    rem pre preCut

def stepF (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (isGoalW target ws)
        (Bool.rec (motive := fun _ => Bool)
          (orB (bOuter cell m60 guard true maxNext sz ls pz next ws ws [] 0)
               (uAux cell m60 guard true maxNext sz ls pz next ws ws [] 0))
          (Bool.rec (motive := fun _ => Bool) false (bOuter cell m60 guard false maxNext sz ls pz next ws ws [] 0)
            (Nat.beq (ncuts false ws) m60))
          (Nat.beq sz (Nat.succ maxNext)))

def noptF (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => isGoalW target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => reach1W target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => reach2W cell target ngoal ws)
            (fun k2 _ => stepF cell target m60 guard (Nat.succ (Nat.succ k2)) ih)
            k1)
        k)

def rOfW (pre mid post : List W) : List W := pre.reverse ++ (mid.reverse ++ post)

def keepChk (m60 : ℕ) (chkT chkS : Bool) (ls pz : ℕ) (c : List W) : List St :=
  if chkT then (if Nat.beq (ncuts false c) m60 then [⟨ls, pz, c⟩] else [])
  else if chkS then (if disjPair m60 c then [⟨ls, pz, c⟩] else [])
  else [⟨ls, pz, c⟩]

theorem callChk_eq (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (c : List W) :
    callChk m60 chkT chkS next ls pz c = (keepChk m60 chkT chkS ls pz c).any (fun s => next s.ls s.pz s.ws) := by
  unfold callChk keepChk; simp only [brec]
  cases chkT <;> cases chkS <;> cases Nat.beq (ncuts false c) m60 <;> cases disjPair m60 c <;> simp

def kidsBOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (r post : List W) (isOr : Bool) : List St :=
  let tt := if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
  if !porOk ls a.tt b.tt tt then [] else
  let x := if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
  let y := if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
  let zc := Nat.lor x y
  let pz0 := Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo := if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
  let zhi := if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
  let zs1 := Nat.xor zlo zhi
  let zs0 := Nat.land zlo zs1
  let nw : W := ⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩
  let baseZ := Nat.lor (Nat.lor pmCut (ncuts d post)) (if d then zs1 else zs0)
  (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq baseZ m60 then keepChk m60 false (d && Nat.beq sz maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pza guard) guard && Nat.beq (Nat.lor baseZ sa) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pza (nw :: a :: r) else []) ++
  (let pzb := Nat.sub pz0 b.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pzb guard) guard && Nat.beq (Nat.lor baseZ sb) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pzb (nw :: b :: r) else []) ++
  (let pzab := Nat.sub (Nat.sub pz0 a.c) b.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pzab guard) guard
   then keepChk m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw :: a :: b :: r) else [])

def kidsBInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    List W → List W → ℕ → List St
  | [], _, _ => []
  | b :: post, mid, pmCut =>
    let sb := wsep d b
    let r := rOfW pre mid post
    kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
    kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
    kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre post (b :: mid) (Nat.lor pmCut sb)

def kidsBOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: rest, pre, preCut =>
    let sa := wsep d a
    kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
    kidsBOuter cell m60 guard d maxNext sz ls pz ws rest (a :: pre) (Nat.lor preCut sa)

def kidsUOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (preCut : ℕ) (r post : List W) : List St :=
  let tt := Nat.xor cell a.tt
  if !porOk1 ls a.tt tt then [] else
  let pz0 := Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo := Nat.xor m60 a.lo
  let zhi := Nat.xor m60 a.hi
  let zs0 := Nat.land a.hi a.s1
  let nw : W := ⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩
  let baseZ := Nat.lor (Nat.lor preCut (ncuts d post)) (if d then a.s1 else zs0)
  (if Nat.ble sz maxNext && Nat.beq baseZ m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pza guard) guard
   then keepChk m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pza (nw :: a :: r) else [])

def kidsU (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: post, pre, preCut =>
    kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post ++
    kidsU cell m60 guard d maxNext sz ls pz ws post (a :: pre) (Nat.lor preCut (wsep d a))

def kidsL (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then
    if Nat.beq (ncuts false st0.ws) m60 then kidsBOuter cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
  else
    kidsBOuter cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
    kidsU cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0

lemma if_bool_any {α : Type} (c : Bool) (l : List α) (f : α → Bool) :
    (if c = true then l else []).any f = (c && l.any f) := by
  cases c <;> simp

theorem bOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) :
    bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
      (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (rOfW pre mid post) post isOr).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold bOne bOneL bOneG kidsBOne rOfW
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
  · cases porOk ls a.tt b.tt (Nat.land a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases isFreshW cell (Nat.land a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]
  · cases porOk ls a.tt b.tt (Nat.lor a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases isFreshW cell (Nat.lor a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]

theorem bInner_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    ∀ rem mid pmCut,
      bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rem mid pmCut =
        (kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid pmCut
    change st (wsep d b) (fun sb =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre post (b :: mid) (Nat.lor pmCut sb)) true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
        true
        (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false)) = _
    rw [st_eq, brec, brec, ih, bOne_eq, bOne_eq]
    simp only [kidsBInner, List.any_append]
    cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post false).any (fun s => next s.ls s.pz s.ws) <;>
    cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post true).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem bOuter_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      bOuter cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (kidsBOuter cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change st (wsep d a) (fun sa =>
      Bool.rec (motive := fun _ => Bool)
        (bOuter cell m60 guard d maxNext sz ls pz next ws rest (a :: pre) (Nat.lor preCut sa)) true
        (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut)) = _
    rw [st_eq, brec, ih, bInner_eq]
    simp only [kidsBOuter, List.any_append]
    cases (kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre rest [] preCut).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem uOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (preCut : ℕ) (pre post : List W) :
    uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post =
      (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold uOne uOneL uOneG kidsUOne
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases porOk1 ls a.tt (Nat.xor cell a.tt)
  · simp
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases isFreshW cell (Nat.xor cell a.tt) ws
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, if_bool_any, hd, Bool.and_assoc]

theorem uAux_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      uAux cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (kidsU cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (uAux cell m60 guard d maxNext sz ls pz next ws post (a :: pre) (Nat.lor preCut (wsep d a))) true
      (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post) = _
    rw [brec, ih, uOne_eq]
    simp only [kidsU, List.any_append]
    cases (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem stepF_eq (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (st0 : St) :
    stepF cell target m60 guard nk next st0.ls st0.pz st0.ws =
      (isGoalW target st0.ws || (kidsL cell m60 guard nk st0).any (fun s => next s.ls s.pz s.ws)) := by
  unfold stepF kidsL
  simp only [st_eq, orB_eq, brec, bOuter_eq, uAux_eq]
  congr 1
  cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
  · simp [List.any_append]
  · cases Nat.beq (ncuts false st0.ws) m60 <;> simp

theorem expand_refute (cell target ngoal m60 guard k : ℕ) (L : List St)
    (h1 : L.all (fun s => !isGoalW target s.ws) = true)
    (h2 : (L.flatMap (kidsL cell m60 guard (k + 2))).all
      (fun s => !noptF cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun s => !noptF cell target ngoal m60 guard (k + 3) s.ls s.pz s.ws) = true := by
  rw [List.all_eq_true]; intro s hs
  change !stepF cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2)) s.ls s.pz s.ws = true
  rw [stepF_eq]
  have hng : isGoalW target s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (kidsL cell m60 guard (k + 2) s).any (fun c => noptF cell target ngoal m60 guard (k + 2) c.ls c.pz c.ws)
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ L.flatMap (kidsL cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
    have := List.all_eq_true.mp h2 c hm
    simp [hnc] at this

def sumC (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.add x.c ih) ws

def okRoot (m60 guard binit k : ℕ) (l : List W) : Bool :=
  !l.isEmpty && Nat.ble l.length (k + 1) &&
  Nat.beq (Nat.land (Nat.sub binit (sumC l)) guard) guard &&
  Nat.beq (ncuts (!Nat.beq l.length (k + 1)) l) m60 &&
  (if Nat.beq l.length k then disjPair m60 l else true)

end FastEval

section Soundness

def bitLane (x L : ℕ) (P : ℕ → Prop) : Prop :=
  x < 64 ^ L ∧ ∀ l < L, laneVal x l ≤ 1 ∧ (laneVal x l = 1 → P l)

structure WWF (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Prop where
  sub : w.tt &&& M = w.tt
  hlo : w.lo = loOf pairs w.tt
  hhi : w.hi = hiOf pairs w.tt
  hs1 : w.s1 = w.lo ^^^ w.hi
  hs0 : w.s0 = w.lo &&& w.s1
  ha : bitLane w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0)
  hb : bitLane w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1)
  hc : w.c = w.a ||| w.b

lemma WWF_c_bitLane {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) :
    bitLane w.c lanes.length (fun l => isFlatOn (lanes.getD l (0, 0)).1 w.tt = true) := by
  refine ⟨hw.hc ▸ lt_64_pow_lor hw.ha.1 hw.hb.1, fun l hl => ?_⟩
  rw [hw.hc, laneVal_lor]
  have ⟨ha1, haP⟩ := hw.ha.2 l hl
  have ⟨hb1, hbP⟩ := hw.hb.2 l hl
  obtain ⟨h1, h2⟩ := bit01_or ha1 hb1
  refine ⟨h1, fun he => (isFlatOn_iff _ _).mpr ?_⟩
  rcases h2 he with ha | hb
  · exact Or.inl (haP ha)
  · exact Or.inr (hbP hb)

lemma WWF_testBit_s0 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s0.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 && !w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs0, hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl

lemma WWF_testBit_sA {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    (w.hi &&& w.s1).testBit r = if h : r < pairs.length then (!w.tt.testBit pairs[r].1 && w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl

lemma WWF_testBit_s1 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s1.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl

lemma WWF_and {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
    let tt := a.tt &&& b.tt
    let lo := a.lo &&& b.lo
    let hi := a.hi &&& b.hi
    let s1 := lo ^^^ hi
    let s0 := lo &&& s1
    let xa := a.a ||| b.a
    let xb := a.b &&& b.b
    WWF M pairs lanes ⟨tt, lo, hi, s0, s1, xa, xb, xa ||| xb⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [restrict_and, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_and]
  · rw [ha.hhi, hb.hhi, hiOf_and]
  · refine ⟨lt_64_pow_lor ha.ha.1 hb.ha.1, fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := bit01_or u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_and]
    rcases h2 he with h | h
    · rw [uP h, Nat.zero_and]
    · rw [vP h, Nat.and_zero]
  · refine ⟨lt_64_pow_land_left ha.hb.1, fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := bit01_and u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_and, uP (h2 he).1, vP (h2 he).2, Nat.and_self]

lemma WWF_or {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
    let tt := a.tt ||| b.tt
    let lo := a.lo ||| b.lo
    let hi := a.hi ||| b.hi
    let s1 := lo ^^^ hi
    let s0 := lo &&& s1
    let xa := a.a &&& b.a
    let xb := a.b ||| b.b
    WWF M pairs lanes ⟨tt, lo, hi, s0, s1, xa, xb, xa ||| xb⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [restrict_or, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_or]
  · rw [ha.hhi, hb.hhi, hiOf_or]
  · refine ⟨lt_64_pow_land_left ha.ha.1, fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := bit01_and u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_or, uP (h2 he).1, vP (h2 he).2]; rfl
  · refine ⟨lt_64_pow_lor ha.hb.1 hb.hb.1, fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := bit01_or u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_or]
    rcases h2 he with h | h
    · rw [uP h, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]
    · rw [vP h, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]

lemma WWF_not {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a : W}
    (hM_p : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ M.testBit pq.2 = true)
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    (ha : WWF M pairs lanes a) :
    let m60 := 2 ^ pairs.length - 1
    let lo := m60 ^^^ a.lo
    let hi := m60 ^^^ a.hi
    WWF M pairs lanes ⟨M ^^^ a.tt, lo, hi, a.hi &&& a.s1, a.s1, a.b, a.a, a.c⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro r
    have hsub := congrArg (fun n => n.testBit r) ha.sub
    simp only [Nat.testBit_land, Nat.testBit_xor] at hsub ⊢
    revert hsub; cases M.testBit r <;> cases a.tt.testBit r <;> simp
  · rw [ha.hlo, loOf_xor (fun pq h => (hM_p pq h).1)]
  · rw [ha.hhi, hiOf_xor (fun pq h => (hM_p pq h).2)]
  · rw [ha.hs1]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_xor]
    cases (2 ^ pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
  · rw [ha.hs1, ha.hlo, ha.hhi]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_land, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_loOf, testBit_hiOf]
    by_cases hr : r < pairs.length
    · simp only [hr, ↓reduceDIte, decide_true]
      cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
    · simp [hr]
  · refine ⟨ha.hb.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.hb.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_self]
  · refine ⟨ha.ha.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.ha.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_zero]
  · rw [ha.hc, Nat.or_comm]

lemma flat_binary_closed {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) (isOr : Bool) :
    ∀ l < lanes.length,
      let za := if isOr then a.a &&& b.a else a.a ||| b.a
      let zb := if isOr then a.b ||| b.b else a.b &&& b.b
      let zc := za ||| zb
      laneVal (a.c &&& b.c) l ≤ laneVal zc l := by
  intro l hl
  have h1 := (ha.ha.2 l hl).1; have h2 := (ha.hb.2 l hl).1
  have h3 := (hb.ha.2 l hl).1; have h4 := (hb.hb.2 l hl).1
  rw [ha.hc, hb.hc]
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
  · exact bit01_closed_and h1 h2 h3 h4
  · exact bit01_closed_or h1 h2 h3 h4

lemma bopM_sep (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q ∨ b.testBit p ≠ b.testBit q := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma uopM_sep (M p q : ℕ) (hp : M.testBit p = true) (hq : M.testBit q = true)
    (a z : ℕ) (hz : z ∈ uopM M a) (hd : z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  revert hd; simp only [Nat.testBit_xor, hp, hq]
  cases a.testBit p <;> cases a.testBit q <;> simp

lemma bopM_mon (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p = true ∧ z.testBit q = false) :
    (a.testBit p = true ∧ a.testBit q = false) ∨ (b.testBit p = true ∧ b.testBit q = false) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma bopM_anti (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p = false ∧ z.testBit q = true) :
    (a.testBit p = false ∧ a.testBit q = true) ∨ (b.testBit p = false ∧ b.testBit q = true) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma ncuts1_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) :
    ncuts true ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 ≠ target.testBit pairs[r].2 := by simp [hpr.2.1, hpr.2.2.2]
    obtain ⟨t, ht, hd⟩ := liveTrace_separates (fun w => w.testBit pairs[r].1 ≠ w.testBit pairs[r].2)
      hgd (bopM_sep M pairs[r].1 pairs[r].2) (uopM_sep M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s1.testBit r = true
    rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hd]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s1.testBit r = true at hwr
      rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr

lemma ncuts0_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k + 1) :
    ncuts false ws = 2 ^ pairs.length - 1 := by
  have hcard_le := liveTrace_card h
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
  have hzeq : zs.length = k := by omega
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (bopM_mon M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s0.testBit r = true
    rw [WWF_testBit_s0 (hwf w hw)]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s0.testBit r = true at hwr
      rw [WWF_testBit_s0 (hwf w hw)] at hwr; simp [hr] at hwr

theorem liveTrace_slack1_split {M target : ℕ} {pairs : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false) :
    ∀ (zs : List ℕ) (s : Finset ℕ), liveTrace (bopM M) (uopM M) target zs s → s.card = zs.length →
    ∃ R S : Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r (hr : r < pairs.length),
        (∃ w ∈ R, w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false) ∨
        (∃ w ∈ S, w.testBit pairs[r].1 = false ∧ w.testBit pairs[r].2 = true) := by
  intro zs; induction zs with
  | nil => intro s h hc; change s = {target} at h; simp [h] at hc
  | cons z zs ih =>
    intro s htr hc
    rcases htr with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have htcard := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at htcard
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have hs' : s = insert a (insert b rest) := by rw [hs]; ext x; simp
      by_cases hreuse : a ∈ rest ∨ b ∈ rest
      · have hrc : rest.card ≥ zs.length := by
          rw [hs'] at hc; simp only [List.length_cons] at hc
          rcases hreuse with ha' | hb'
          · rw [Finset.insert_comm, Finset.insert_eq_of_mem ha'] at hc
            have := Finset.card_insert_le b rest; omega
          · rw [Finset.insert_eq_of_mem hb'] at hc
            have := Finset.card_insert_le a rest; omega
        have ht_eq : (insert z rest).card = zs.length + 1 := by
          rw [Finset.card_insert_of_notMem hzr]; omega
        refine ⟨s, ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
        have hpr := hp _ (List.getElem_mem hr)
        obtain ⟨w, hw, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
          ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
          · exact Or.inl ⟨a, hs' ▸ by simp, h1⟩
          · exact Or.inl ⟨b, hs' ▸ by simp, h2⟩
        · exact Or.inl ⟨w, hs' ▸ by simp [hw'], hd⟩
      · push Not at hreuse; obtain ⟨ha_nr, hb_nr⟩ := hreuse
        have hsc : s.card = rest.card + 2 := by
          rw [hs', Finset.card_insert_of_notMem (by simp [hab, ha_nr]), Finset.card_insert_of_notMem hb_nr]
        have ht_eq : (insert z rest).card = zs.length := by
          rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
        obtain ⟨R', S', hR', hS', hdisj, hcov⟩ := ih (insert z rest) htl ht_eq
        have hsubR : R'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        have hsubS : S'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        by_cases hzR : z ∈ R'
        · have hzS : z ∉ S' := Finset.disjoint_left.mp hdisj hzR
          have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
          refine ⟨insert a (insert b (R'.erase z)), S',
            hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubR),
            hSrest.trans (fun u hu => hs' ▸ by simp [hu]), ?_, fun r hr => ?_⟩
          · rw [Finset.disjoint_left]; intro u hu huS
            rcases Finset.mem_insert.mp hu with rfl | hu1
            · exact ha_nr (hSrest huS)
            · rcases Finset.mem_insert.mp hu1 with rfl | hu2
              · exact hb_nr (hSrest huS)
              · exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hu2).2 huS
          · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
            · by_cases hwz : w = z
              · subst hwz
                rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
                · exact Or.inl ⟨a, by simp, h1⟩
                · exact Or.inl ⟨b, by simp, h2⟩
              · exact Or.inl ⟨w, by simp [hwz, hw], hw0⟩
            · exact Or.inr ⟨w, hw, hwA⟩
        · by_cases hzS : z ∈ S'
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            refine ⟨R', insert a (insert b (S'.erase z)),
              hRrest.trans (fun u hu => hs' ▸ by simp [hu]),
              hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubS), ?_, fun r hr => ?_⟩
            · rw [Finset.disjoint_right]; intro u hu huR
              rcases Finset.mem_insert.mp hu with rfl | hu1
              · exact ha_nr (hRrest huR)
              · rcases Finset.mem_insert.mp hu1 with rfl | hu2
                · exact hb_nr (hRrest huR)
                · exact Finset.disjoint_right.mp hdisj (Finset.mem_erase.mp hu2).2 huR
            · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
              · exact Or.inl ⟨w, hw, hw0⟩
              · by_cases hwz : w = z
                · subst hwz
                  rcases bopM_anti M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
                  · exact Or.inr ⟨a, by simp, h1⟩
                  · exact Or.inr ⟨b, by simp, h2⟩
                · exact Or.inr ⟨w, by simp [hwz, hw], hwA⟩
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
            exact ⟨R', S', hRrest.trans (fun u hu => hs' ▸ by simp [hu]), hSrest.trans (fun u hu => hs' ▸ by simp [hu]), hdisj, hcov⟩
    · have hs' : s = insert a rest := by rw [hs]; ext x; simp
      have ha_nr : a ∉ rest := by
        intro hm; rw [hs', Finset.insert_eq_of_mem hm] at hc; simp only [List.length_cons] at hc; omega
      have hsc : s.card = rest.card + 1 := by rw [hs', Finset.card_insert_of_notMem ha_nr]
      have ht_eq : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      have hzeq : z = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
      refine ⟨rest, {a}, fun u hu => hs' ▸ by simp [hu], Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
        Finset.disjoint_singleton_right.mpr ha_nr, fun r hr => ?_⟩
      have hpr := hp _ (List.getElem_mem hr)
      obtain ⟨w, hw, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
        ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
        rw [hzeq, Nat.testBit_xor, Nat.testBit_xor, hpr.1, hpr.2.2.1] at hd
        cases ha1 : a.testBit pairs[r].1 <;> cases ha2 : a.testBit pairs[r].2 <;> simp_all
      · exact Or.inl ⟨w, hw', hd⟩

lemma suf_eq_m60 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (rest : List W) (hwf : ∀ w ∈ rest, WWF M pairs lanes w)
    (R S : Finset ℕ) (r0 sA : ℕ)
    (hR : R ⊆ (rest.map W.tt).toFinset) (hS : S ⊆ (rest.map W.tt).toFinset)
    (hcov : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
      (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true))
    (hhi : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (ncuts true rest)) (2 ^ pairs.length - 1) = true := by
  rw [Nat.beq_eq, lor_eq, lor_eq]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_lor, testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hR hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hS hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
  · simp only [hr, decide_false]
    have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
    have h3 : rest.any (fun w => (wsep true w).testBit r) = false := by
      cases hq : rest.any (fun w => (wsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp hq
        change w.s1.testBit r = true at hwr
        rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr
    simp [h1, h2, h3]

lemma disjPairGo_of_split {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} :
    ∀ (ws : List W), (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
    ∀ (R S : Finset ℕ) (r0 sA : ℕ),
      R ⊆ (ws.map W.tt).toFinset → S ⊆ (ws.map W.tt).toFinset → Disjoint R S →
      (∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
        (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true)) →
      (∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      disjPairGo (2 ^ pairs.length - 1) ws r0 sA = true := by
  intro ws; induction ws with
  | nil =>
    intro _ _ R S r0 sA hR hS _ hcov hhi
    have hR0 : R = ∅ := Finset.subset_empty.mp (by simpa using hR)
    have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst hR0 hS0
    change Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    rw [Nat.beq_eq, lor_eq]; apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_lor, Nat.testBit_two_pow_sub_one]
    by_cases hr : r < pairs.length
    · simp only [hr, decide_true, Bool.or_eq_true]
      rcases hcov r hr with h1 | h2 | ⟨_, hw, _⟩ | ⟨_, hw, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · simp at hw
      · simp at hw
    · simp only [hr, decide_false]
      have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr); simp [h1, h2]
  | cons w rest ih =>
    intro hnd hwf R S r0 sA hR hS hdisj hcov hhi
    have hnd' : w.tt ∉ rest.map W.tt ∧ (rest.map W.tt).Nodup := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    change (stT (Nat.land w.hi w.s1) (fun wA => stT (ncuts true rest) (fun suf =>
      fun r0 sA => Bool.rec (st (Nat.lor r0 w.s0) (fun r1 => st (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1))))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Nat.beq s1 sA))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1)))
          (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1))))) r0 sA = true
    simp only [stT_eq, st_eq, brec]
    by_cases hdone : Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    · simp only [hdone, ↓reduceIte]
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      have hsub_er : ∀ (A : Finset ℕ), A ⊆ ((w :: rest).map W.tt).toFinset → A.erase w.tt ⊆ (rest.map W.tt).toFinset := by
        intro A hA u hu
        have hu' := Finset.mem_erase.mp hu
        have hm := List.mem_toFinset.mp (hA hu'.2)
        exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
      have hhi_r1 : ∀ r, pairs.length ≤ r → (Nat.lor r0 w.s0).testBit r = false ∧ sA.testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [h1, h2, hlt]
      have hhi_s1 : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [h1, h2, hlt]
      have hcov_R : w.tt ∉ S → ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
        · right; left; exact h2
        · by_cases huw : u = w.tt
          · subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
          · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        · right; right; right; exact ⟨u, hu, hu1, hu2⟩
      have hcov_S : w.tt ∉ R → ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
          (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; exact h1
        · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
        · right; right; left; exact ⟨u, hu, hu1, hu2⟩
        · by_cases huw : u = w.tt
          · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
          · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
      by_cases hr1 : Nat.beq (Nat.lor r0 w.s0) r0 = true
      · simp only [hr1, ↓reduceIte]
        have heq_r : Nat.lor r0 w.s0 = r0 := Nat.beq_eq.mp hr1
        have hcov' : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
            (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
            (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
          intro r hr
          rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
          · left; exact h1
          · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
          · by_cases huw : u = w.tt
            · subst huw; left; rw [← heq_r, lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          · by_cases huw : u = w.tt
            · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
        simp only [hsuf, ↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
      · simp only [hr1, Bool.false_eq_true, ↓reduceIte]
        by_cases hs1 : Nat.beq (Nat.lor sA (Nat.land w.hi w.s1)) sA = true
        · simp only [hs1, ↓reduceIte]
          have heq_s : Nat.lor sA (Nat.land w.hi w.s1) = sA := Nat.beq_eq.mp hs1
          have hcov' : ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
              (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
              (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
            intro r hr
            rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
            · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
            · right; left; exact h2
            · by_cases huw : u = w.tt
              · subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
            · by_cases huw : u = w.tt
              · subst huw; right; left; rw [← heq_s, lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, orB_eq, Bool.or_eq_true]
          by_cases hwS : w.tt ∈ S
          · right
            have hwR : w.tt ∉ R := Finset.disjoint_right.mp hdisj hwS
            have hRrest : R ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf := suf_eq_m60 rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest : S ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1

lemma disjPair_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k) :
    disjPair (2 ^ pairs.length - 1) ws = true := by
  unfold disjPair; rw [brec]
  by_cases h0 : Nat.beq (ncuts false ws) (2 ^ pairs.length - 1) = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hcard_le := liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
    by_cases htight : zs.length + 1 = k
    · exfalso
      have hcut0 := ncuts0_of_live hp hnd hwf h (Nat.le_refl _) (by omega)
      simp [hcut0] at h0
    · have hzeq : zs.length = k := by omega
      obtain ⟨R, S, hR, hS, hdisj, hcov⟩ :=
        liveTrace_slack1_split hp zs (ws.map W.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
      exact disjPairGo_of_split ws hnd hwf R S 0 0 hR hS hdisj
        (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)

lemma reach1W_complete {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 1) :
    reach1W target (M ^^^ target) ws = true := by
  cases zs with
  | nil =>
    obtain ⟨a, rfl, ha⟩ := singleton_list_map hnd h
    simp [reach1W, orB_eq, ha]
  | cons z zs =>
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hle; omega)
    subst hz0
    rcases h with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    change insert z rest = {target} at htl
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card htl
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have hzg : z = target := Finset.singleton_injective (by simpa using htl)
    subst hzg
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have hs' : (ws.map W.tt).toFinset = {a, b} := by simpa using hs
      have hlen : ws.length = 2 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs', Finset.card_pair hab]
      match ws, hlen, hs' with
      | [x, y], _, hs' =>
        have hxy_fs : ({x.tt, y.tt} : Finset ℕ) = {a, b} := by simpa using hs'
        have hxy : (x.tt = a ∧ y.tt = b) ∨ (x.tt = b ∧ y.tt = a) := by
          have hx : x.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
          have hy : y.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          have hne : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
          rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
            first | exact absurd (h1.trans h2.symm) hne | exact Or.inl ⟨h1, h2⟩ | exact Or.inr ⟨h1, h2⟩
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases hz.1 with he | he <;> simp [reach1W, orB_eq, h1, h2, ← he]
        · rcases hz.1 with he | he
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq]; left; rw [h1, h2, Nat.and_comm, ← he]
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, lor_eq]; right; rw [h1, h2, Nat.or_comm, ← he]
    · have hs' : (ws.map W.tt).toFinset = {a} := by simpa using hs
      obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hs'
      simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
      have hae : a = M ^^^ z := by
        have := congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
      simp [reach1W, orB_eq, hx, hae]

lemma reach2W_complete {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hsub : ∀ w ∈ ws, w.tt &&& M = w.tt) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 2) :
    reach2W M target (M ^^^ target) ws = true := by
  have hcomp_and_or : ∀ a : ℕ, a &&& M = a → (M ^^^ a) &&& a = 0 ∧ (M ^^^ a) ||| a = M := by
    intro a ha; constructor
    · apply Nat.eq_of_testBit_eq; intro r
      have hr := congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_xor, Nat.zero_testBit] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
    · apply Nat.eq_of_testBit_eq; intro r
      have hr := congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_xor] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
  by_cases h1 : zs.length ≤ 1
  · have hr1 := reach1W_complete hnd h h1
    cases ws with
    | nil => simp [reach1W] at hr1
    | cons a t =>
      cases t with
      | nil => simpa [reach2W, reach1W] using hr1
      | cons b t2 =>
        cases t2 with
        | nil =>
          simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq] at hr1
          simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq]
          rcases hr1 with h | h
          · right; right; left; exact h
          · right; right; right; left; exact h
        | cons _ _ => simp [reach1W] at hr1
  · have hlen2 : zs.length = 2 := by omega
    have hcard_ws := liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen2] at hcard_ws
    match zs, hlen2 with
    | [z1, z2], _ =>
      rcases h with ⟨s1, ⟨A1, rest1, hok1, hout1, hs0, rfl⟩, ⟨s2, ⟨A2, rest2, hok2, hout2, hs1, rfl⟩, htl⟩⟩
      change insert z2 rest2 = {target} at htl
      have hzr2 : z2 ∉ rest2 := fun hm => hout2 (hs1 ▸ Finset.mem_union_right _ hm)
      have hr20 : rest2 = ∅ := by
        have hc := congrArg Finset.card htl
        rw [Finset.card_insert_of_notMem hzr2, Finset.card_singleton] at hc
        exact Finset.card_eq_zero.mp (by omega)
      subst hr20
      have hz2g : z2 = target := Finset.singleton_injective (by simpa using htl)
      subst z2
      have hs1' : insert z1 rest1 = A2 := by simpa using hs1
      have hzr1 : z1 ∉ rest1 := fun hm => hout1 (hs0 ▸ Finset.mem_union_right _ hm)
      have hws_ne : ws ≠ [] := by
        intro he; subst he; simp only [List.map_nil, List.toFinset_nil] at hs0
        rcases hok1 with ⟨a, _, _, rfl, _⟩ | ⟨a, rfl, _⟩ <;>
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp) : a ∈ (∅ : Finset ℕ)) (Finset.notMem_empty a)
      match ws, hcard_ws, hws_ne with
      | [x], _, _ =>
        have hxfs : ({x.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, hz1⟩
        · exfalso
          have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          have hb : b ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          simp only [Finset.mem_singleton] at ha hb; exact hab (ha.trans hb.symm)
        · have hxa : x.tt = a := by
            have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
            exact (Finset.mem_singleton.mp ha).symm
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          have hr1_sub : rest1 ⊆ {a} := by
            intro u hu; have : u ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_right _ hu
            simpa [hxa] using this
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · exfalso
            have hsub2 : ({u, v} : Finset ℕ) ⊆ {z1, a} := hs1' ▸ Finset.insert_subset_insert z1 hr1_sub
            have hu : u = z1 ∨ u = a := by simpa using hsub2 (by simp)
            have hv : v = z1 ∨ v = a := by simpa using hsub2 (by simp)
            have huv_pair : (u = z1 ∧ v = a) ∨ (u = a ∧ v = z1) := by
              rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have hza := hcomp_and_or a (hxa ▸ hsub x (by simp))
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (Nat.and_comm _ _ ▸ hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (Nat.or_comm _ _ ▸ hz1_eq ▸ hza.2))
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : target = M ^^^ z1 := by
              have := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at this
            have hxt : x.tt = target := by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, hxa]
            simp [reach2W, orB_eq, hxt]
      | [x, y], _, _ =>
        have hndxy : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
        have hxyfs : ({x.tt, y.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq, xor_eq]
        have hmem_xy : ∀ u, u ∈ A1 ∪ rest1 → u = x.tt ∨ u = y.tt := fun u hu => by
          rw [← hxyfs] at hu; simpa only [Finset.mem_insert, Finset.mem_singleton] using hu
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, hz1⟩
        · have hab_xy : (a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt) := by
            have ha := hmem_xy a (Finset.mem_union_left _ (by simp))
            have hb := hmem_xy b (Finset.mem_union_left _ (by simp))
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
              first | exact absurd rfl hab | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
          have hz1_op : z1 = x.tt &&& y.tt ∨ z1 = x.tt ||| y.tt := by
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1
            rcases hab_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hz1.1
            · rcases hz1.1 with h | h
              · left; rw [h, Nat.and_comm]
              · right; rw [h, Nat.or_comm]
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · have hz1_uv : z1 = u ∨ z1 = v := by
              have : z1 ∈ ({u, v} : Finset ℕ) := hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother : ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
              rcases hz1_uv with rfl | rfl
              · have hv : v ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu : u ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩ := hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz : target = z1 &&& w ∨ target = z1 ||| w := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            have habsorb : ∀ p q : ℕ, (p &&& q) &&& p = p &&& q ∧ (p &&& q) ||| p = p ∧
                (p ||| q) &&& p = p ∧ (p ||| q) ||| p = p ||| q := fun p q => by
              refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]; cases p.testBit r <;> cases q.testBit r <;> rfl)
            rcases hz1_op with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases htz with h | h
            · right; right; left; rw [h, (habsorb x.tt y.tt).1]
            · left; rw [h, (habsorb x.tt y.tt).2.1]
            · right; right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).1, Nat.and_comm]
            · right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).2.1]
            · left; rw [h, (habsorb x.tt y.tt).2.2.1]
            · right; right; right; left; rw [h, (habsorb x.tt y.tt).2.2.2]
            · right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.1]
            · right; right; right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.2, Nat.or_comm]
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : z1 = M ^^^ target := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rw [← hu_eq] at h1
              have := congrArg (M ^^^ ·) h1; simpa [← Nat.xor_assoc] using this.symm
            rcases hz1_op with he | he
            · right; right; right; right; left; exact he.symm.trans hz2_eq
            · right; right; right; right; right; left; exact he.symm.trans hz2_eq
        · have ha_xy : a = x.tt ∨ a = y.tt := hmem_xy a (Finset.mem_union_left _ (by simp))
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · have hz1_uv : z1 = u ∨ z1 = v := by
              have : z1 ∈ ({u, v} : Finset ℕ) := hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother : ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
              rcases hz1_uv with rfl | rfl
              · have hv : v ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu : u ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩ := hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz : target = z1 &&& w ∨ target = z1 ||| w := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            rcases ha_xy with rfl | rfl <;> rcases hw with rfl | rfl
            · exfalso
              have hza := hcomp_and_or x.tt (hsub x (by simp))
              rcases htz with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases htz with h | h
              · right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
              · right; right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
            · rcases htz with h | h
              · right; right; right; right; right; right; right; right; left; rw [Nat.and_comm]; exact (hz1_eq ▸ h).symm
              · right; right; right; right; right; right; right; right; right; rw [Nat.or_comm]; exact (hz1_eq ▸ h).symm
            · exfalso
              have hza := hcomp_and_or y.tt (hsub y (by simp))
              rcases htz with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : target = M ^^^ z1 := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at h1
            have hat : a = target := by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
            rcases ha_xy with rfl | rfl
            · left; exact hat
            · right; left; exact hat
      | [x, y, w], _, _ =>
        have hnd3 : x.tt ≠ y.tt ∧ x.tt ≠ w.tt ∧ y.tt ≠ w.tt := by
          have h1 := List.nodup_cons.mp hnd
          have h2 := List.nodup_cons.mp h1.2
          exact ⟨fun he => h1.1 (by simp [he]), fun he => h1.1 (by simp [he]), fun he => h2.1 (by simp [he])⟩
        have h3fs : ({x.tt, y.tt, w.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        have hcard3 : (A1 ∪ rest1).card = 3 := by
          rw [← h3fs, Finset.card_insert_of_notMem (by simp [hnd3.1, hnd3.2.1]),
              Finset.card_insert_of_notMem (by simp [hnd3.2.2]), Finset.card_singleton]
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, _⟩
        · rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, _⟩
          · have hrcard : rest1.card = 1 := by
              have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hrcard
            subst hc_eq
            have huv_pair : (u = z1 ∧ v = c) ∨ (u = c ∧ v = z1) := by
              have h1 : u ∈ ({z1, c} : Finset ℕ) := hs1' ▸ by simp
              have h2 : v ∈ ({z1, c} : Finset ℕ) := hs1' ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
              rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have habc : ({a, b, c} : Finset ℕ) = {x.tt, y.tt, w.tt} := by
              rw [h3fs]; ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
            have ha_nc : a ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {a} = {a, b} := by ext q; simp
              rw [this] at hcard3; have := Finset.card_insert_le a {b}; simp at this; omega
            have hb_nc : b ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {b} = {a, b} := by ext q; simp
              rw [this] at hcard3; have := Finset.card_insert_le a {b}; simp at this; omega
            have hperm3 : (c = w.tt ∧ ((a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt))) ∨
                          (c = y.tt ∧ ((a = x.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = x.tt))) ∨
                          (c = x.tt ∧ ((a = y.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = y.tt))) := by
              have ha : a ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              have hb : b ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              have hc' : c ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc'
              rcases hc' with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
                first
                | exact absurd rfl hab
                | exact absurd rfl ha_nc
                | exact absurd rfl hb_nc
                | exact Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
                | exact Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
                | exact Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
            have htz : target = z1 &&& c ∨ target = z1 ||| c := by
              rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq]
            have hl3 : ∀ p q r : ℕ, (p &&& q) &&& r = (q &&& p) &&& r ∧ (p ||| q) ||| r = (q ||| p) ||| r ∧
                (p &&& r) &&& q = (p &&& q) &&& r ∧ (q &&& r) &&& p = (p &&& q) &&& r ∧
                (p ||| r) ||| q = (p ||| q) ||| r ∧ (q ||| r) ||| p = (p ||| q) ||| r := fun p q r => by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                (apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_land, Nat.testBit_lor];
                 cases p.testBit k <;> cases q.testBit k <;> cases r.testBit k <;> rfl)
            rcases hperm3 with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
              rcases hz1.1 with rfl | rfl <;> rcases htz with h | h
            all_goals
              try (rw [Nat.and_comm y.tt x.tt] at h)
              try (rw [Nat.or_comm y.tt x.tt] at h)
              try (rw [Nat.and_comm w.tt x.tt] at h)
              try (rw [Nat.or_comm w.tt x.tt] at h)
              try (rw [Nat.and_comm w.tt y.tt] at h)
              try (rw [Nat.or_comm w.tt y.tt] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.2] at h)
              simp [← h]
          · exfalso
            have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
            rw [Finset.card_insert_of_notMem hzr1] at hc1
            have hr0 : rest1.card = 0 := by omega
            have hu := Finset.card_union_le ({a, b} : Finset ℕ) rest1
            have h2 := Finset.card_insert_le a {b}; simp at h2; omega
        · exfalso
          have hrcard : rest1.card ≤ 1 := by
            rcases hok2 with ⟨u, v, huv, rfl, _⟩ | ⟨u, rfl, _⟩
            · have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            · have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
              rw [Finset.card_insert_of_notMem hzr1] at hc1; omega
          have hu := Finset.card_union_le ({a} : Finset ℕ) rest1; rw [Finset.card_singleton] at hu; omega
      | _ :: _ :: _ :: _ :: _, hc, _ => simp only [List.length_cons] at hc; omega

def sumLaneC (ws : List W) (l : ℕ) : ℕ := (ws.map fun w => laneVal w.c l).sum

lemma sumLaneC_le_filter {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    {l : ℕ} (hl : l < lanes.length) :
    sumLaneC ws l ≤ ((ws.map W.tt).toFinset.filter (fun t => isFlatOn (lanes.getD l (0, 0)).1 t = true)).card := by
  induction ws with
  | nil => simp [sumLaneC]
  | cons w rest ih =>
    have hnd' := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have iht := ih hnd'.2 hwf_r
    have ⟨hc1, hcP⟩ := (WWF_c_bitLane hwf_w).2 l hl
    simp only [sumLaneC, List.map_cons, List.sum_cons, List.toFinset_cons, Finset.filter_insert]
    have hnm : w.tt ∉ (rest.map W.tt).toFinset.filter (fun t => isFlatOn (lanes.getD l (0, 0)).1 t = true) :=
      fun hm => hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
    by_cases hf : isFlatOn (lanes.getD l (0, 0)).1 w.tt = true
    · simp only [hf, ↓reduceIte, Finset.card_insert_of_notMem hnm]; unfold sumLaneC at iht; omega
    · have hc0 : laneVal w.c l = 0 := by
        by_contra hne; exact hf (hcP (by omega))
      simp only [hf, hc0, Nat.zero_add]; exact iht

def LaneInv (avM_fn : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ)) (k pz : ℕ) (ws : List W) : Prop :=
  pz < 64 ^ lanes.length ∧
  ∀ l < lanes.length,
    let M_l := (lanes.getD l (0, 0)).1
    let lb_l := (lanes.getD l (0, 0)).2
    laneVal pz l ≤ 62 ∧
    ∃ u : ℕ, ∃ av : Finset ℕ,
      reachAv (bopM M_l) (uopM M_l) u (avM_fn M_l) av ∧
      (∀ w ∈ ws, inAvailM M_l av (w.tt &&& M_l)) ∧
      laneVal pz l + lb_l + sumLaneC ws l = 32 + u + k

lemma laneInv_guard {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes k pz ws)
    (htr : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ k) :
    pz &&& packedGuard lanes.length = packedGuard lanes.length := by
  rw [laneVal_guard_iff lanes.length pz hinv.1]
  intro l hl
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l, ht0_l, ht1_l, hlb1, hno⟩ := hL_ok _ hmem
  obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
  have hav_fs : ∀ t ∈ (ws.map W.tt).toFinset, inAvailM (lanes.getD l (0, 0)).1 av (t &&& (lanes.getD l (0, 0)).1) := by
    intro t ht; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
  obtain ⟨m, hm_le, hb_m⟩ := liveTrace_proj_submat hsub_l ht0_l ht1_l zs (ws.map W.tt).toFinset av htr hav_fs
  have hb_all := reachAv_build hr_av hb_m
  have hge_lb : (lanes.getD l (0, 0)).2 ≤ u + m := by
    by_contra hlt
    exact hno (build_mono hb_all (by omega))
  have hfc := sumLaneC_le_filter hnd hwf hl
  omega

lemma mem_kidsBInner_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws pre : List W} {a b : W} :
    ∀ (l1 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      (c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post false ∨
       c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post true) →
      c ∈ kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre (l1 ++ (b :: post)) acc accCut := by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, kidsBInner, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, kidsBInner, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_kidsBOuter_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a b : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (l1 post : List W) (c : St),
      (c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post false ∨
       c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post true) →
      c ∈ kidsBOuter cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append, kidsBOuter, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact mem_kidsBInner_app l1 [] accCut post c (by simpa using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append, kidsBOuter, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) l1 post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_kidsU_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      c ∈ kidsUOne cell m60 guard d maxNext sz ls pz ws a (Nat.lor accCut (ncuts d l0)) ((l0.reverse ++ acc).reverse ++ post) post →
      c ∈ kidsU cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, kidsU, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, kidsU, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma sumLaneC_perm {l1 l2 : List W} (hp : l1.Perm l2) (l : ℕ) : sumLaneC l1 l = sumLaneC l2 l :=
  (hp.map _).sum_eq

lemma laneInv_binary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {k pz : ℕ} {ws r : List W} {a b nw : W} (isOr : Bool)
    (hwf_a : WWF M pairs lanes a) (hwf_b : WWF M pairs lanes b)
    (hnw_tt : nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
    (hnw_c : nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
    (hz_bop : nw.tt ∈ bopM M a.tt b.tt)
    (hperm : ws.Perm (a :: b :: r))
    (hinv : LaneInv avM_fn lanes (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA keepB : Bool) :
    let pz0 := (pz + (a.c &&& b.c)) - nw.c
    let pz' := match keepA, keepB with
      | false, false => pz0
      | true, false => pz0 - a.c
      | false, true => pz0 - b.c
      | true, true => (pz0 - a.c) - b.c
    let cws := match keepA, keepB with
      | false, false => nw :: r
      | true, false => nw :: a :: r
      | false, true => nw :: b :: r
      | true, true => nw :: a :: b :: r
    LaneInv avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧
      laneVal pz0 l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hbc_bl := WWF_c_bitLane hwf_b
  have habc_lt : a.c &&& b.c < 64 ^ lanes.length := lt_64_pow_land_left hac_bl.1
  have hzc_lt : nw.c < 64 ^ lanes.length := by
    rw [hnw_c]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact lt_64_pow_lor (lt_64_pow_lor hwf_a.ha.1 hwf_b.ha.1) (lt_64_pow_land_left hwf_a.hb.1)
    · exact lt_64_pow_lor (lt_64_pow_land_left hwf_a.ha.1) (lt_64_pow_lor hwf_a.hb.1 hwf_b.hb.1)
  have hzc_le1 : ∀ l < lanes.length, laneVal nw.c l ≤ 1 := by
    intro l hl; rw [hnw_c]
    have h1 := (hwf_a.ha.2 l hl).1; have h2 := (hwf_a.hb.2 l hl).1
    have h3 := (hwf_b.ha.2 l hl).1; have h4 := (hwf_b.hb.2 l hl).1
    cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
    · exact bit01_le1_and h1 h2 h3 h4
    · exact bit01_le1_or h1 h2 h3 h4
  have habc_le1 : ∀ l < lanes.length, laneVal (a.c &&& b.c) l ≤ 1 := by
    intro l hl; rw [laneVal_land]
    have h1 := (hac_bl.2 l hl).1; have h2 := (hbc_bl.2 l hl).1
    exact (bit01_and h1 h2).1
  have hadd := laneVal_add_packed lanes.length pz (a.c &&& b.c) hinv.1 habc_lt (fun l hl => by
    have := (hinv.2 l hl).1; have := habc_le1 l hl; omega)
  have hsub0 := laneVal_sub_packed lanes.length (pz + (a.c &&& b.c)) nw.c hadd.1 hzc_lt (fun l hl => by
    rw [hadd.2 l hl]; have := hge32 l hl; have := hzc_le1 l hl; omega)
  have hcl := flat_binary_closed hwf_a hwf_b isOr
  have hpz0_props : ∀ l < lanes.length, laneVal ((pz + (a.c &&& b.c)) - nw.c) l ≤ 62 ∧
      31 ≤ laneVal ((pz + (a.c &&& b.c)) - nw.c) l ∧
      laneVal ((pz + (a.c &&& b.c)) - nw.c) l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l := by
    intro l hl
    rw [hsub0.2 l hl, hadd.2 l hl]
    have h62 := (hinv.2 l hl).1
    have h32 := hge32 l hl
    have hcz := hzc_le1 l hl
    have hle_cz : laneVal (a.c &&& b.c) l ≤ laneVal nw.c l := by rw [hnw_c]; exact hcl l hl
    omega
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        reachAv (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: b :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal ((pz + (a.c &&& b.c)) - nw.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hb_in : b ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : sumLaneC ws l = laneVal a.c l + laneVal b.c l + sumLaneC r l := by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    have hsum_nwr : sumLaneC (nw :: r) l = laneVal nw.c l + sumLaneC r l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]
    have ⟨_, _, hpz0_eq⟩ := hpz0_props l hl
    have hca1 := (hac_bl.2 l hl).1; have hcb1 := (hbc_bl.2 l hl).1
    by_cases hboth0 : laneVal a.c l = 0 ∧ laneVal b.c l = 0
    · rcases restrict_step_bop av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
      · refine ⟨u + 1, av, reachAv_snoc_noop hr_av, ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact hz_in
          · rw [hwa]; exact hav_ws a ha_in
          · rw [hwb]; exact hav_ws b hb_in
          · exact hav_ws w (hr_in w hrw)
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, reachAv_snoc_bop hr_av ha' hb' hab' hz', ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
          · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          · rw [hwb]; rcases hav_ws b hb_in with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
    · have hone : laneVal a.c l = 1 ∨ laneVal b.c l = 1 := by omega
      have hz_in : inAvailM (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rcases hone with hca | hcb
        · rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h0]; left; simp
            · rw [restrict_or, h0, Nat.zero_or]; exact hav_ws b hb_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hav_ws b hb_in
            · rw [restrict_or, h1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
        · rcases (isFlatOn_iff _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h0]; left; simp
            · rw [restrict_or, h0, Nat.or_zero]; exact hav_ws a ha_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h1, Nat.and_assoc, Nat.and_self]; exact hav_ws a ha_in
            · rw [restrict_or, h1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
      refine ⟨u, av, hr_av, ?_, ?_⟩
      · intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · rw [hwb]; exact hav_ws b hb_in
        · exact hav_ws w (hr_in w hrw)
      · have hrel := (bit01_and_add hca1 hcb1).2 hone
        rw [laneVal_land] at hpz0_eq
        omega
  refine ⟨?_, hsub0.1, fun l hl => ⟨(hpz0_props l hl).1, (hpz0_props l hl).2.2⟩⟩
  cases keepA <;> cases keepB
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨(hpz0_props l hl).1, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsb := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsb.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hcb := (hbc_bl.2 l hl).1
    rw [hsb.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: b :: r) l = laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    have hsab := laneVal_sub_packed lanes.length (((pz + (a.c &&& b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
      (fun l hl => by rw [hsa.2 l hl]; have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsab.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1
    have hca := (hac_bl.2 l hl).1; have hcb := (hbc_bl.2 l hl).1
    rw [hsab.2 l hl, hsa.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: b :: r) l = laneVal a.c l + laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega

lemma laneInv_unary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    {k pz : ℕ} {ws r : List W} {a nw : W}
    (hwf_a : WWF M pairs lanes a)
    (hnw_tt : nw.tt = M ^^^ a.tt) (hnw_c : nw.c = a.c)
    (hz_uop : nw.tt ∈ uopM M a.tt)
    (hperm : ws.Perm (a :: r))
    (hinv : LaneInv avM_fn lanes (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA : Bool) :
    let pz0 := pz - a.c
    let pz' := if keepA then pz0 - a.c else pz0
    let cws := if keepA then nw :: a :: r else nw :: r
    LaneInv avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧ laneVal pz0 l = laneVal pz l - laneVal a.c l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hsub0 := laneVal_sub_packed lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
    have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        reachAv (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal (pz - a.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : sumLaneC ws l = laneVal a.c l + sumLaneC r l := by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]
    have hsum_nwr : sumLaneC (nw :: r) l = laneVal a.c l + sumLaneC r l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons, hnw_c]
    have hca1 := (hac_bl.2 l hl).1; have h32 := hge32 l hl
    rw [hsub0.2 l hl]
    by_cases hca0 : laneVal a.c l = 0
    · rcases restrict_step_uop (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a', ha', hz'⟩
      · refine ⟨u + 1, av, reachAv_snoc_noop hr_av, ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · exact hav_ws w (hr_in w hrw)
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, reachAv_snoc_uop hr_av ha' hz', ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    · have hca1' : laneVal a.c l = 1 := by omega
      have hz_in : inAvailM (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rw [hnw_tt, restrict_xor (hL_sub _ hmem)]
        rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
        · right; left; rw [h0, Nat.xor_zero]
        · left; rw [h1, Nat.xor_self]
      refine ⟨u, av, hr_av, ?_, by omega⟩
      intro w hw; simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      · exact hz_in
      · rw [hwa]; exact hav_ws a ha_in
      · exact hav_ws w (hr_in w hrw)
  refine ⟨?_, hsub0.1, fun l hl => ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, hsub0.2 l hl⟩⟩
  cases keepA <;> simp only [↓reduceIte, Bool.false_eq_true]
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, u', av', hr',
      fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by rw [hsub0.2 l hl]; have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hinv.2 l hl).1; have h32 := hge32 l hl; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl, hsub0.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    rw [hsub0.2 l hl] at heq'
    omega

lemma step_kidsL {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k ls pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes (k + 3) pz ws)
    (hpor : livePor (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k + 3) (hng : ws.map W.tt ≠ [target]) :
    ∃ c ∈ kidsL M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) ⟨ls, pz, ws⟩,
      ∃ zs', zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
        LaneInv avM_fn lanes (k + 2) c.pz c.ws ∧
        livePor (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
  have htr := livePor_to_trace hpor
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    exact absurd (by simp [hx]) hng
  | cons z zs' =>
    rcases hpor with ⟨s', ⟨A, rest, hok, hpor_c, hout, hs, rfl⟩, htl_por⟩
    have htl_tr := livePor_to_trace htl_por
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hle' : zs'.length ≤ k + 2 := by simp only [List.length_cons] at hle; omega
    have htr_card := liveTrace_card htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l :=
      (laneVal_guard_iff lanes.length pz hinv.1).mp (laneInv_guard hL_ok hnd hwf hinv htr hle)
    let m60 := 2 ^ pairs.length - 1
    let gd := packedGuard lanes.length
    have hmem_chk : ∀ (chkT chkS : Bool) (cls cpz : ℕ) (cws : List W),
        (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
        (cws.map W.tt).toFinset = insert z rest →
        (chkT = true → cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
        ⟨cls, cpz, cws⟩ ∈ keepChk m60 chkT chkS cls cpz cws := by
      intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
      unfold keepChk; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := disjPair_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
          simp [hd, m60]
      · have h0 := ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
        simp [h0, m60]
    rcases hok with ⟨a_tt, b_tt, hab_tt, rfl, hz⟩ | ⟨a_tt, rfl, hz⟩
    · have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      have hb_mem : b_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨wa, hwa_in, rfl⟩ := List.mem_map.mp ha_mem
      obtain ⟨wb, hwb_in, rfl⟩ := List.mem_map.mp hb_mem
      have hwab : wa ≠ wb := fun he => hab_tt (congrArg W.tt he)
      have go : ∀ {d : Bool} {a b : W} {l0 l1 post : List W},
          ws = l0 ++ (a :: (l1 ++ (b :: post))) →
          (ws.map W.tt).toFinset = ({a.tt, b.tt} : Finset ℕ) ∪ rest →
          z ∈ bopM M a.tt b.tt →
          (ls = 0 ∨ ls = a.tt ∨ ls = b.tt ∨ ls < z) →
          (∀ cws : List W, (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts d cws = m60) →
          ∃ c ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0,
            ∃ zs', zs'.length ≤ k + 2 ∧
              (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
              LaneInv avM_fn lanes (k + 2) c.pz c.ws ∧
              livePor (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
        intro d a b l0 l1 post hws hset hz' hpor_ab hcut_c
        let r := l0 ++ l1 ++ post
        have hperm : ws.Perm (a :: b :: r) := by
          rw [hws]
          have p1 : (l0 ++ (a :: (l1 ++ (b :: post)))).Perm (a :: (l0 ++ (l1 ++ (b :: post)))) := List.perm_middle
          have p2 : (l0 ++ (l1 ++ (b :: post))).Perm (b :: (l0 ++ l1 ++ post)) := by
            simpa [List.append_assoc] using (List.perm_middle (l₁ := l0 ++ l1) (a := b) (l₂ := post))
          exact p1.trans (p2.cons a)
        have hnd_abr : ((a :: b :: r).map W.tt).Nodup := (hperm.map W.tt).nodup_iff.mp hnd
        have ha_nr : a.tt ∉ r.map W.tt := fun hm => (List.nodup_cons.mp hnd_abr).1 (List.mem_cons_of_mem _ hm)
        have hb_nr : b.tt ∉ r.map W.tt := (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).1
        have hr_nd : (r.map W.tt).Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).2
        have hab' : a.tt ≠ b.tt := fun he => (List.nodup_cons.mp hnd_abr).1 (by simp [he])
        have hr_len : ws.length = r.length + 2 := by simpa using hperm.length_eq
        have hwf_a : WWF M pairs lanes a := hwf a (hperm.mem_iff.mpr (by simp))
        have hwf_b : WWF M pairs lanes b := hwf b (hperm.mem_iff.mpr (by simp))
        have hwf_r : ∀ w ∈ r, WWF M pairs lanes w := fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
        have hz_props := Finset.mem_filter.mp hz'
        have hfr : isFreshW M z ws = true :=
          isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
        have hpor_b : porOk ls a.tt b.tt z = true := porOk_of ls a.tt b.tt z hpor_ab
        have hz_op : ∃ isOr : Bool, z = if isOr then a.tt ||| b.tt else a.tt &&& b.tt := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_props
          rcases hz_props.1 with h | h
          · exact ⟨false, h⟩
          · exact ⟨true, h⟩
        obtain ⟨isOr, hz_eq⟩ := hz_op
        let zlo := if isOr then a.lo ||| b.lo else a.lo &&& b.lo
        let zhi := if isOr then a.hi ||| b.hi else a.hi &&& b.hi
        let zs1 := zlo ^^^ zhi
        let zs0 := zlo &&& zs1
        let za := if isOr then a.a &&& b.a else a.a ||| b.a
        let zb := if isOr then a.b ||| b.b else a.b &&& b.b
        let zc := za ||| zb
        let nw : W := ⟨z, zlo, zhi, zs0, zs1, za, zb, zc⟩
        have hwf_nw : WWF M pairs lanes nw := by
          cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
          · subst hz_eq; exact WWF_and hwf_a hwf_b
          · subst hz_eq; exact WWF_or hwf_a hwf_b
        have henne : ∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt ∧ v ≠ b.tt := by
          intro v
          have hbase : (ws.map W.tt).toFinset = insert a.tt (insert b.tt (r.map W.tt).toFinset) := by
            ext x; simp [(hperm.map W.tt).mem_iff]
          have he : v ∈ insert a.tt (insert b.tt (r.map W.tt).toFinset) ↔ v ∈ ({a.tt, b.tt} : Finset ℕ) ∪ rest := by
            rw [← hbase, ← hset]
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
          constructor
          · intro hv
            have h1 : v ≠ a.tt := fun h => ha_nr (h ▸ hv)
            have h2 : v ≠ b.tt := fun h => hb_nr (h ▸ hv)
            rcases he.mp (Or.inr (Or.inr hv)) with (h | h) | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact ⟨hr, h1, h2⟩
          · rintro ⟨hv, h1, h2⟩
            rcases he.mpr (Or.inr hv) with h | h | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact hr
        let keepA : Bool := decide (a.tt ∈ rest)
        let keepB : Bool := decide (b.tt ∈ rest)
        let pz0 := (pz + (a.c &&& b.c)) - nw.c
        have hli := laneInv_binary_step (nw := nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 keepA keepB
        have hstep_inv := hli.1
        have hpz0_lt := hli.2.1
        have h_cws_def : ∃ cws cpz,
            cws = (match keepA, keepB with | false, false => nw :: r | true, false => nw :: a :: r | false, true => nw :: b :: r | true, true => nw :: a :: b :: r) ∧
            cpz = (match keepA, keepB with | false, false => pz0 | true, false => pz0 - a.c | false, true => pz0 - b.c | true, true => (pz0 - a.c) - b.c) ∧
            (cws.map W.tt).Nodup ∧ (∀ w ∈ cws, WWF M pairs lanes w) ∧
            (cws.map W.tt).toFinset = insert z rest ∧ cws.length ≤ k + 3 := by
          have hz_nr : z ∉ r.map W.tt := fun hm => hzr (henne z |>.mp hm).1
          have hz_na : z ≠ a.tt := fun he => hout (hset ▸ by simp [he])
          have hz_nb : z ≠ b.tt := fun he => hout (hset ▸ by simp [he])
          cases hka : keepA <;> cases hkb : keepB
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            have hb' : b.tt ∉ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: r).map W.tt).Nodup := List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
            have hfs_c : ((nw :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                exact Or.inr ⟨hv, fun h => ha' (h ▸ hv), fun h => hb' (h ▸ hv)⟩
            have hlen_c : (nw :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: r, pz0, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            have hb' : b.tt ∈ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_nb, hz_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩
            have hfs_c : ((nw :: b :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h2 : v = b.tt
                · exact Or.inr (Or.inl h2)
                · exact Or.inr (Or.inr ⟨hv, fun h => ha' (h ▸ hv), h2⟩)
            have hlen_c : (nw :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: b :: r, pz0 - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            have hb' : b.tt ∉ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: a :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
            have hfs_c : ((nw :: a :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · exact Or.inr (Or.inr ⟨hv, h1, fun h => hb' (h ▸ hv)⟩)
            have hlen_c : (nw :: a :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: r, pz0 - a.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            have hb' : b.tt ∈ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: a :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nb, hz_nr], List.nodup_cons.mpr ⟨by simp [hab', ha_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩⟩
            have hfs_c : ((nw :: a :: b :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · by_cases h2 : v = b.tt
                  · exact Or.inr (Or.inr (Or.inl h2))
                  · exact Or.inr (Or.inr (Or.inr ⟨hv, h1, h2⟩))
            have hlen_c : (nw :: a :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: b :: r, (pz0 - a.c) - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
        obtain ⟨cws, cpz, hcws_eq, hcpz_eq, hnc, hwfc, hfc, hlen_c⟩ := h_cws_def
        have hstep_inv' : LaneInv avM_fn lanes (k + 2) cpz cws := by rw [hcws_eq, hcpz_eq]; exact hstep_inv
        have hcpz_gd : cpz &&& gd = gd := laneInv_guard hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
        have hpz0_gd : pz0 &&& gd = gd := by
          rw [laneVal_guard_iff lanes.length pz0 hpz0_lt]
          intro l hl
          have h32c := (laneVal_guard_iff lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
          have hsub_le : laneVal cpz l ≤ laneVal pz0 l := by
            rw [hcpz_eq]
            have hac_bl := WWF_c_bitLane hwf_a; have hbc_bl := WWF_c_bitLane hwf_b
            have h31 : ∀ j < lanes.length, 31 ≤ laneVal pz0 j := by
              intro j hj
              have hq : laneVal pz0 j + laneVal nw.c j = laneVal pz j + laneVal (a.c &&& b.c) j := (hli.2.2 j hj).2
              have := hge32 j hj
              have := (WWF_c_bitLane hwf_nw).2 j hj |>.1
              omega
            cases keepA <;> cases keepB
            · exact le_refl _
            · rw [(laneVal_sub_packed lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj => by
                have := h31 j hj; have := (hbc_bl.2 j hj).1; omega)).2 l hl]; omega
            · rw [(laneVal_sub_packed lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)).2 l hl]; omega
            · have hsa := laneVal_sub_packed lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)
              have hsab := laneVal_sub_packed lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj => by
                rw [hsa.2 j hj]; have := h31 j hj; have := (hac_bl.2 j hj).1; have := (hbc_bl.2 j hj).1; omega)
              rw [hsab.2 l hl, hsa.2 l hl]; omega
          omega
        have hcut : ncuts d cws = m60 := hcut_c cws hnc hwfc hfc
        have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post) = ncuts d r := by
          simp [r, ncuts_append, Nat.or_assoc]
        have hbin : ⟨z, cpz, cws⟩ ∈ kidsBOne M m60 gd d (k + 3) ws.length ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) r post isOr := by
          unfold kidsBOne
          have hpor' : porOk ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq, lor_eq, ← hz_eq] using hpor_b
          have hpz0' : Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) ||| (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd = true := by
            simpa [Nat.beq_eq, land_eq, lor_eq, pz0, nw, zc, za, zb] using hpz0_gd
          have hfr' : isFreshW M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq, lor_eq, ← hz_eq] using hfr
          simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfr']
          have hcond_pz0 : Nat.beq (Nat.land pz0 gd) gd = true := Nat.beq_eq.mpr hpz0_gd
          have hbase_eq : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post)) (if d then zs1 else zs0) =
              wsep d nw ||| ncuts d r := by
            rw [hbase_cut, lor_eq, Nat.or_comm]; cases d <;> rfl
          have hnw_eq : (⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt,
              if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo,
              if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi,
              Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)),
              Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi),
              if isOr then Nat.land a.a b.a else Nat.lor a.a b.a,
              if isOr then Nat.lor a.b b.b else Nat.land a.b b.b,
              Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩ : W) = nw := by
            cases isOr <;> simp [nw, hz_eq, zlo, zhi, zs1, zs0, za, zb, zc]
          have hz_if : (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = z := by
            cases isOr <;> simp [hz_eq]
          have hpz0_if : Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)) = pz0 := by
            cases isOr <;> rfl
          simp only [hpz0_if, hcond_pz0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hbase_if : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post))
              (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
               else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
              wsep d nw ||| ncuts d r := by
            cases isOr <;> simpa [zlo, zhi, zs1, zs0, land_eq, lor_eq, xor_eq] using hbase_eq
          rw [hnw_eq, hz_if, hbase_if]
          simp only [List.mem_append]
          cases hka : keepA <;> cases hkb : keepB <;> simp only [hka, hkb] at hcws_eq hcpz_eq
          · subst hcws_eq; subst hcpz_eq
            left; left; left
            have hle_b : Nat.ble (Nat.sub ws.length 1) (k + 3) = true := Nat.ble_eq.mpr (by change ws.length - 1 ≤ k + 3; simp at hlen_c; omega)
            have hcut_b : Nat.beq (wsep d nw ||| ncuts d r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut
            simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk false (d && Nat.beq ws.length (k + 3)) z pz0 (nw :: r) hnc hwfc hfc (by simp)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d b)) m60 = true := by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d b).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - b.c) (nw :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d a)) m60 = true := by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d a).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - a.c) (nw :: a :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            right
            have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq (Nat.succ ws.length) (k + 3)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz0 - a.c) - b.c) (nw :: a :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        have hmem_out : ⟨z, cpz, cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0 := by
          have htmp : ⟨z, cpz, cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
            apply mem_kidsBOuter_app l0 [] 0 l1 post ⟨z, cpz, cws⟩
            have hrEq : rOfW (l0.reverse ++ []) l1.reverse post = r := by simp [rOfW, r]
            rw [hrEq]
            cases isOr
            · exact Or.inl hbin
            · exact Or.inr hbin
          rwa [← hws] at htmp
        exact ⟨⟨z, cpz, cws⟩, hmem_out, zs', hle', hnc, hwfc, hstep_inv', hfc ▸ htl_por⟩
      unfold kidsL; simp only [lenW_eq]
      split_ifs with htight hcut0
      · have hlen_t : ws.length = k + 4 := Nat.beq_eq.mp htight
        have hcut_child : ∀ (cws : List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts false cws = m60 := by
          intro cws hnc hwfc hfc
          have hwr : ws.length ≤ rest.card + 2 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
            have h1 := Finset.card_union_le ({wa.tt, wb.tt} : Finset ℕ) rest
            have h2 := Finset.card_insert_le wa.tt {wb.tt}; simp at h2; omega
          have hclen : cws.length = k + 3 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnc, hfc, Finset.card_insert_of_notMem hzr]; omega
          exact ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' hclen
        have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · exact go hws hs hz hpor_pair hcut_child
        · exact go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
      · exfalso
        have h0 := ncuts0_of_live hp hnd hwf htr hle (Nat.beq_eq.mp htight)
        simp [h0] at hcut0
      · have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto)
            (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
    · have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨a, ha_in, rfl⟩ := List.mem_map.mp ha_mem
      have hz_props := Finset.mem_filter.mp hz
      have hzeq : z = M ^^^ a.tt := Finset.mem_singleton.mp hz_props.1
      have hws_le : ws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
        have := Finset.card_union_le ({a.tt} : Finset ℕ) rest; rw [Finset.card_singleton] at this; omega
      have hfr : isFreshW M z ws = true :=
        isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
      have hpor_u : porOk1 ls a.tt z = true := porOk1_of ls a.tt z (by
        rcases hpor_c with h0 | hm | hlt
        · exact Or.inl h0
        · exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
        · exact Or.inr (Or.inr hlt))
      obtain ⟨l0, post, hws⟩ := List.append_of_mem ha_in
      let r := l0 ++ post
      have hperm : ws.Perm (a :: r) := by rw [hws]; exact List.perm_middle
      have hnd_ar : ((a :: r).map W.tt).Nodup := (hperm.map W.tt).nodup_iff.mp hnd
      have ha_nr : a.tt ∉ r.map W.tt := (List.nodup_cons.mp hnd_ar).1
      have hr_nd : (r.map W.tt).Nodup := (List.nodup_cons.mp hnd_ar).2
      have hr_len : ws.length = r.length + 1 := by simpa using hperm.length_eq
      have hwf_a : WWF M pairs lanes a := hwf a ha_in
      have hwf_r : ∀ w ∈ r, WWF M pairs lanes w := fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
      let nw : W := ⟨z, m60 ^^^ a.lo, m60 ^^^ a.hi, a.hi &&& a.s1, a.s1, a.b, a.a, a.c⟩
      have hwf_nw : WWF M pairs lanes nw := by
        subst hzeq
        exact WWF_not (fun pq h => ⟨(hp pq h).1, (hp pq h).2.2.1⟩) (fun p h => (hL_ok p h).1) hwf_a
      have henne : ∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt := by
        intro v
        have hbase : (ws.map W.tt).toFinset = insert a.tt (r.map W.tt).toFinset := by
          ext x; simp [(hperm.map W.tt).mem_iff]
        have he : v ∈ insert a.tt (r.map W.tt).toFinset ↔ v ∈ ({a.tt} : Finset ℕ) ∪ rest := by rw [← hbase, ← hs]
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
        constructor
        · intro hv; have hne : v ≠ a.tt := fun h => ha_nr (h ▸ hv)
          rcases he.mp (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact ⟨hr, hne⟩
        · rintro ⟨hv, hne⟩
          rcases he.mpr (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact hr
      let keepA : Bool := decide (a.tt ∈ rest)
      have hli := laneInv_unary_step (nw := nw) (fun p h => (hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
      have hstep_inv := hli.1
      have hpz0_lt := hli.2.1
      have hz_nr : z ∉ r.map W.tt := fun hm => hzr (henne z |>.mp hm).1
      have hz_na : z ≠ a.tt := fun he => hout (hs ▸ by simp [he])
      let cws := if keepA then nw :: a :: r else nw :: r
      let cpz := if keepA then (pz - a.c) - a.c else pz - a.c
      have hnd_c : (cws.map W.tt).Nodup := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · exact List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
        · exact List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
      have hwfc : ∀ w ∈ cws, WWF M pairs lanes w := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw
      have hfc : (cws.map W.tt).toFinset = insert z rest := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl; exact Or.inr ⟨hv, fun h => ha' (h ▸ hv)⟩
        · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl
            by_cases h1 : v = a.tt
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr ⟨hv, h1⟩)
      have hlen_c : cws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfc, Finset.card_insert_of_notMem hzr]; omega
      have hcpz_gd : cpz &&& gd = gd := laneInv_guard hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
      have hpz0_gd : (pz - a.c) &&& gd = gd := by
        rw [laneVal_guard_iff lanes.length (pz - a.c) hpz0_lt]
        intro l hl
        have h32c := (laneVal_guard_iff lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
        cases hka : keepA <;> simp only [cpz, hka, ↓reduceIte, Bool.false_eq_true] at h32c
        · exact h32c
        · have hac_bl := WWF_c_bitLane hwf_a
          have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
            (fun j hj => by rw [(hli.2.2 j hj).2]; have := hge32 j hj; have := (hac_bl.2 j hj).1; omega)
          rw [hsa.2 l hl] at h32c; omega
      have hcut : ncuts true cws = m60 := ncuts1_of_live hp hwfc (hfc ▸ htl_tr)
      have hbase_cut : Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post) = ncuts true r := by
        simp [r, ncuts_append]
      have hun : ⟨z, cpz, cws⟩ ∈ kidsUOne M m60 gd true (k + 3) ws.length ls pz ws a (Nat.lor 0 (ncuts true l0)) r post := by
        unfold kidsUOne
        have hpor' : porOk1 ls a.tt (Nat.xor M a.tt) = true := by simpa [xor_eq, ← hzeq] using hpor_u
        have hpz0' : Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd = true := Nat.beq_eq.mpr hpz0_gd
        have hfr' : isFreshW M (Nat.xor M a.tt) ws = true := by simpa [xor_eq, ← hzeq] using hfr
        simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpz0', hfr', List.mem_append]
        have hnw_eq : (⟨Nat.xor M a.tt, Nat.xor m60 a.lo, Nat.xor m60 a.hi, Nat.land a.hi a.s1, a.s1, a.b, a.a, a.c⟩ : W) = nw := by
          simp [nw, hzeq]
        have hbase_eq : Nat.lor (Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post)) a.s1 = wsep true nw ||| ncuts true r := by
          rw [hbase_cut, lor_eq, Nat.or_comm]; rfl
        rw [hnw_eq, hbase_eq, show Nat.xor M a.tt = z from hzeq.symm]
        cases hka : keepA <;> simp only [cws, cpz, hka, ↓reduceIte, Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut ⊢
        · left
          have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr hws_le
          have hcut_b : Nat.beq (wsep true nw ||| ncuts true r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut
          simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq ws.length (k + 3)) (true && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz - a.c) (nw :: r) hnd_c hwfc hfc
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        · right
          have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
          have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
          simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq (Nat.succ ws.length) (k + 3)) (true && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz - a.c) - a.c) (nw :: a :: r) hnd_c hwfc hfc
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
      have hmem_un : ⟨z, cpz, cws⟩ ∈ kidsU M m60 gd true (k + 3) ws.length ls pz ws ws [] 0 := by
        have htmp : ⟨z, cpz, cws⟩ ∈ kidsU M m60 gd true (k + 3) ws.length ls pz ws (l0 ++ (a :: post)) [] 0 := by
          apply mem_kidsU_app l0 [] 0 post ⟨z, cpz, cws⟩
          simpa [r] using hun
        rwa [← hws] at htmp
      unfold kidsL; simp only [lenW_eq]
      have hne_cap : Nat.beq ws.length (k + 4) = false := by
        cases hb : Nat.beq ws.length (k + 4)
        · rfl
        · have := Nat.beq_eq.mp hb; omega
      simp only [hne_cap, Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨z, cpz, cws⟩, List.mem_append_right _ hmem_un, zs', hle', hnd_c, hwfc, hstep_inv, hfc ▸ htl_por⟩

theorem noptF_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1)) :
    ∀ (k ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      LaneInv avM_fn lanes k pz ws →
      livePor (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) k ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    simp [noptF, isGoalW_eq, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro ls pz zs ws hnd _ _ hpor hle
      exact reach1W_complete hnd (livePor_to_trace hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro ls pz zs ws hnd hwf _ hpor hle
        exact reach2W_complete hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (livePor_to_trace hpor) hle
      | succ k =>
        intro ls pz zs ws hnd hwf hinv hpor hle
        change stepF M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) ls pz ws = true
        have hst := stepF_eq M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [isGoalW_eq, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩ := step_kidsL hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩

def packFlatA (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) 0 then 1 else 0) + 64 * packFlatA tt rest

def packFlatB (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) m then 1 else 0) + 64 * packFlatB tt rest

lemma packFlatA_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    bitLane (packFlatA tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = 0) := by
  induction lanes with
  | nil => exact ⟨by simp [packFlatA], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatA
    have hbit : (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) / 64 =
            packFlatA tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)

lemma packFlatB_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    bitLane (packFlatB tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := by
  induction lanes with
  | nil => exact ⟨by simp [packFlatB], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatB
    have hbit : (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) / 64 =
            packFlatB tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)

lemma sumC_props {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w) (hlen : ws.length ≤ 63) :
    sumC ws < 64 ^ lanes.length ∧
    ∀ l < lanes.length, laneVal (sumC ws) l = sumLaneC ws l ∧ sumLaneC ws l ≤ ws.length := by
  induction ws with
  | nil =>
    exact ⟨Nat.pos_of_ne_zero (by positivity), fun l _ => ⟨by simp [sumC, sumLaneC, laneVal_eq], by simp [sumLaneC]⟩⟩
  | cons w rest ih =>
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have ⟨hlt_r, hl_r⟩ := ih hwf_r (by simp only [List.length_cons] at hlen; omega)
    have hc_bl := WWF_c_bitLane hwf_w
    have hadd := laneVal_add_packed lanes.length w.c (sumC rest) hc_bl.1 hlt_r (fun l hl => by
      have := (hc_bl.2 l hl).1; have := (hl_r l hl).1; have := (hl_r l hl).2
      simp only [List.length_cons] at hlen; omega)
    refine ⟨hadd.1, fun l hl => ?_⟩
    change laneVal (w.c + sumC rest) l = laneVal w.c l + sumLaneC rest l ∧
      laneVal w.c l + sumLaneC rest l ≤ rest.length + 1
    rw [hadd.2 l hl, (hl_r l hl).1]
    have := (hc_bl.2 l hl).1; have := (hl_r l hl).2
    exact ⟨rfl, by omega⟩

end Soundness

section CircP

def NM : ℕ := 36
def CELL_FULL : ℕ := 68719476735
def TARGET_FULL : ℕ := 4635266451

lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel

lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]

def allCells : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X_FULL : List (List Bool) := allCells.map oneRow
def INP_ALL : List ℕ := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]

def avM (M : ℕ) : Finset ℕ := (INP_ALL.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)

def SubRefute (M k : ℕ) : Prop := ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k (avM M)

def checkW (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Bool :=
  Nat.beq (Nat.land w.tt M) w.tt && !Nat.beq w.tt 0 && !Nat.beq w.tt M &&
  Nat.beq w.lo (loOf pairs w.tt) && Nat.beq w.hi (hiOf pairs w.tt) &&
  Nat.beq w.s1 (Nat.xor w.lo w.hi) && Nat.beq w.s0 (Nat.land w.lo w.s1) &&
  Nat.beq w.a (packFlatA w.tt lanes) && Nat.beq w.b (packFlatB w.tt lanes) &&
  Nat.beq w.c (Nat.lor w.a w.b)

def mkW (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : ℕ) : W :=
  let lo := loOf pairs w
  let hi := hiOf pairs w
  let s1 := Nat.xor lo hi
  let s0 := Nat.land lo s1
  let a := packFlatA w lanes
  let b := packFlatB w lanes
  ⟨w, lo, hi, s0, s1, a, b, Nat.lor a b⟩

def dedupNat : List ℕ → List ℕ → List ℕ
  | [], acc => acc.reverse
  | x :: xs, acc => if acc.contains x then dedupNat xs acc else dedupNat xs (x :: acc)

def mkInpw (M target : ℕ) (lanes : List (ℕ × ℕ)) : List W :=
  let pairs := mkPairs M target (List.range NM)
  let raw := (INP_ALL.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW pairs lanes)

def checkNode (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 13 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (18 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  INP_ALL.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (INP_ALL.map (fun x => Nat.land x M)).contains w.tt)

lemma checkW_WWF {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (h : checkW M pairs lanes w = true) : WWF M pairs lanes w := by
  unfold checkW at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, land_eq, lor_eq, xor_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub, _⟩, _⟩, hlo⟩, hhi⟩, hs1⟩, hs0⟩, ha⟩, hb⟩, hc⟩ := h
  refine ⟨hsub, hlo, hhi, hs1, hs0, ?_, ?_, hc⟩
  · rw [ha]; exact packFlatA_bitLane w.tt lanes
  · rw [hb]; exact packFlatB_bitLane w.tt lanes

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def beh (W : List (List Bool)) (i : ℕ) : ℕ := enc (W.map fun w => w.getD i false)

theorem getD_map_row (W : List (List Bool)) (i r : ℕ) :
    (W.map fun w => w.getD i false).getD r false = (W.getD r []).getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases W[r]? <;> simp

theorem beh_testBit (W : List (List Bool)) (i r : ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false := by
  rw [beh, testBit_enc, getD_map_row]

theorem row_of_lt {W : List (List Bool)} {r : ℕ} (h : r < W.length) : W.getD r [] ∈ W := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

theorem row_of_ge {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem getD_step_ne {w : List Bool} {g : Gate} {i : ℕ} (hi : i ≠ w.length) :
    (step w g).getD i false = w.getD i false := by
  simp only [step, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

theorem getD_step_eq {w : List Bool} {g : Gate} :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [step, List.getD_eq_getElem?_getD]

theorem mapstep_row (W : List (List Bool)) (g : Gate) (r : ℕ) :
    (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < W.length
  · simp [h]
  · simp [h]

theorem beh_old {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]; rw [getD_step_ne (by rw [hl _ (row_of_lt h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [row_of_ge (Nat.le_of_not_lt h)]

theorem beh_beyond {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
    (hi : L ≤ i) : beh W i = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, Nat.zero_testBit]
  by_cases h : r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (row_of_lt h)]; exact hi)
  · rw [row_of_ge (Nat.le_of_not_lt h)]; rfl

theorem beh_ltNM {W : List (List Bool)} (hN : W.length = NM) (i r : ℕ) (hr : NM ≤ r) :
    (beh W i).testBit r = false := by
  rw [beh_testBit, row_of_ge (by omega)]; rfl

lemma land_CELL {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x &&& CELL_FULL = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, testBit_CELL]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

lemma lor_CELL {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x ||| CELL_FULL = CELL_FULL := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, testBit_CELL]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

def okGateN (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem beh_new {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (g : Gate) (z : ℕ)
    (hz : ∀ r, (r < NM → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (NM ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ (row_of_lt h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl

theorem gate_stepM {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (av : Finset ℕ) (hinv : ∀ i, inAvailM CELL_FULL av (beh W i))
    (g : Gate) (hg : okGateN g) :
    ∃ z, (inAvailM CELL_FULL av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopM CELL_FULL a b) ∨
        (∃ a ∈ av, z ∈ uopM CELL_FULL a)) ∧
      beh (W.map (fun w => step w g)) L = z := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  have hi := beh_ltNM hN
  have hmk : ∀ r, NM ≤ r → CELL_FULL.testBit r = false := fun r hr => by rw [testBit_CELL]; simp; omega
  have hmk' : ∀ r, r < NM → CELL_FULL.testBit r = true := fun r hr => by rw [testBit_CELL]; simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨CELL_FULL ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : CELL_FULL ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : CELL_FULL ^^^ beh W i = CELL_FULL
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i &&& beh W j = CELL_FULL
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, land_CELL (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, land_CELL (hi i)]; exact hinv i
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i ||| beh W j = CELL_FULL
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, lor_CELL (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, lor_CELL (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr, hi j r hr]⟩
    · refine ⟨CELL_FULL ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : CELL_FULL ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : CELL_FULL ^^^ beh W i = CELL_FULL
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h

def stepAll (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W

theorem stepAll_eq (gs : List Gate) :
    ∀ W, stepAll gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [stepAll]
  | cons g gs ih => intro W; show stepAll gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl

theorem to_buildM (gs : List Gate) (hg : ∀ g ∈ gs, okGateN g)
    (ht0 : TARGET_FULL ≠ 0) (ht1 : TARGET_FULL ≠ CELL_FULL) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = NM →
      (∀ i, inAvailM CELL_FULL av (beh W i)) → ∀ o, beh (stepAll gs W) o = TARGET_FULL →
      build (bopM CELL_FULL) (uopM CELL_FULL) TARGET_FULL gs.length av := by
  induction gs with
  | nil =>
    intro L W av _ _ hinv o ho
    rcases (ho ▸ hinv o) with h0 | h1 | hmem
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hmem
  | cons g gs ih =>
    intro L W av hl hN hinv o ho
    obtain ⟨z, hz, hbz⟩ := gate_stepM hl hN av hinv g (hg g (by simp))
    have hl' : ∀ w ∈ W.map (fun w => step w g), w.length = L + 1 := by
      intro w hw; obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw; simp [step, hl w0 hw0]
    have hN' : (W.map (fun w => step w g)).length = NM := by simp [hN]
    rw [List.length_cons]
    rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨a, ha, hz⟩
    · have hinv' : ∀ i, inAvailM CELL_FULL av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i
      exact Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inr ⟨a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)

lemma hX_len : X_FULL.length = NM := by decide +kernel
lemma hX_wlen : ∀ w ∈ X_FULL, w.length = 12 := by decide +kernel
lemma hTARGET_proper : TARGET_FULL ≠ 0 ∧ TARGET_FULL ≠ CELL_FULL ∧ TARGET_FULL &&& CELL_FULL = TARGET_FULL := by decide +kernel
lemma hINP_cov : (List.range 12).all (fun i =>
    let x := beh X_FULL i
    Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (allCells.map (fun p => (4635266451 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

def swapGateWord (i j w : Nat) : Nat :=
  if w.testBit i = w.testBit j then w else w ^^^ ((2^i) ||| (2^j))

theorem swapGateWord_bit (i j w k : Nat) :
    (swapGateWord i j w).testBit k = w.testBit (Equiv.swap i j k) := by
  by_cases eqij : i = j
  · subst j
    simp [swapGateWord]
  by_cases ki : k = i
  · subst k
    simp only [Equiv.swap_apply_left]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [swapGateWord, if_pos h] using h
    · simp only [swapGateWord, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.true_or]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  by_cases kj : k = j
  · subst k
    simp only [Equiv.swap_apply_right]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [swapGateWord, if_pos h] using h.symm
    · simp only [swapGateWord, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.or_true]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  · rw [Equiv.swap_apply_of_ne_of_ne ki kj]
    unfold swapGateWord
    split
    · rfl
    · simp [Nat.testBit_xor, Nat.testBit_lor, Nat.testBit_two_pow_of_ne (Ne.symm ki),
        Nat.testBit_two_pow_of_ne (Ne.symm kj)]

def permGateWord : List (Nat × Nat) → Nat → Nat
  | [], w => w
  | (i,j)::xs, w => swapGateWord i j (permGateWord xs w)

def permGateIndex : List (Nat × Nat) → Equiv.Perm Nat
  | [] => Equiv.refl _
  | (i,j)::xs => (Equiv.swap i j).trans (permGateIndex xs)

theorem permGateWord_bit (xs : List (Nat × Nat)) (w k : Nat) :
    (permGateWord xs w).testBit k = w.testBit (permGateIndex xs k) := by
  induction xs generalizing k with
  | nil => rfl
  | cons p tail ih =>
    rcases p with ⟨i,j⟩
    exact (swapGateWord_bit i j _ k).trans (ih _)

theorem permGateWord_inj (xs : List (Nat × Nat)) : Function.Injective (permGateWord xs) := by
  intro x y eq
  apply Nat.eq_of_testBit_eq
  intro k
  obtain ⟨j,rfl⟩ := (permGateIndex xs).surjective k
  simpa only [permGateWord_bit] using congrArg (fun z : Nat => z.testBit j) eq

theorem permGateWord_and (xs : List (Nat × Nat)) (a b : Nat) :
    permGateWord xs (a &&& b) = permGateWord xs a &&& permGateWord xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit, Nat.testBit_land]

theorem permGateWord_or (xs : List (Nat × Nat)) (a b : Nat) :
    permGateWord xs (a ||| b) = permGateWord xs a ||| permGateWord xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit, Nat.testBit_lor]

theorem permGateWord_xor (xs : List (Nat × Nat)) (a b : Nat) :
    permGateWord xs (a ^^^ b) = permGateWord xs a ^^^ permGateWord xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit, Nat.testBit_xor]

theorem permGateWord_zero (xs : List (Nat × Nat)) : permGateWord xs 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp [permGateWord_bit]

theorem permGateWord_build (xs : List (Nat × Nat)) (m g : Nat) (k : Nat) (s : Finset Nat) :
    build (bopM m) (uopM m) g k s →
    build (bopM (permGateWord xs m)) (uopM (permGateWord xs m))
      (permGateWord xs g) k (s.image (permGateWord xs)) := by
  let f := permGateWord xs
  have fi : Function.Injective f := permGateWord_inj xs
  have z0 : f 0 = 0 := permGateWord_zero xs
  have proper {x : Nat} (hn : x ≠ 0 ∧ x ≠ m) : f x ≠ 0 ∧ f x ≠ f m :=
    ⟨fun eq => hn.1 (fi (eq.trans z0.symm)),fun eq => hn.2 (fi eq)⟩
  induction k generalizing s with
  | zero =>
    intro h
    exact Finset.mem_image_of_mem f h
  | succ k ih =>
    rintro (skip | ⟨a,ha,b,hb,ne,z,hz,next⟩ | ⟨a,ha,z,hz,next⟩)
    · exact Or.inl (ih s skip)
    · obtain ⟨member,pr⟩ := Finset.mem_filter.mp hz
      refine Or.inr (Or.inl ⟨f a, Finset.mem_image_of_mem f ha, f b, Finset.mem_image_of_mem f hb,
        fun e => ne (fi e), f z, Finset.mem_filter.mpr ⟨?_,proper pr⟩, ?_⟩)
      · rcases Finset.mem_insert.mp member with rfl | h
        · exact Finset.mem_insert.mpr (Or.inl (permGateWord_and xs a b))
        · rcases Finset.mem_singleton.mp h with rfl
          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (permGateWord_or xs a b)))
      · simpa only [Finset.image_insert] using ih _ next
    · obtain ⟨member,pr⟩ := Finset.mem_filter.mp hz
      refine Or.inr (Or.inr ⟨f a, Finset.mem_image_of_mem f ha, f z, Finset.mem_filter.mpr
        ⟨?_,proper pr⟩, ?_⟩)
      · rcases Finset.mem_singleton.mp member with rfl
        exact Finset.mem_singleton.mpr (permGateWord_xor xs m a)
      · simpa only [Finset.image_insert] using ih _ next

def avMA (M : ℕ) (A : List ℕ) : Finset ℕ := (A.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)

def SubRefuteFrom (M : ℕ) (A : List ℕ) (k : ℕ) : Prop :=
  ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k (avMA M A)

def maskList : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: xs, am => if am % 2 = 1 then x :: maskList xs (am / 2) else maskList xs (am / 2)

def inpA (am : ℕ) : List ℕ := maskList INP_ALL am

theorem subRefuteFrom_all {M k : ℕ} (h : SubRefute M k) : SubRefuteFrom M INP_ALL k := h

theorem subRefute_of_all {M k : ℕ} (h : SubRefuteFrom M INP_ALL k) : SubRefute M k := h

theorem avMA_mono {M : ℕ} {A A' : List ℕ} (h : ∀ a ∈ A, a ∈ A') : avMA M A ⊆ avMA M A' := by
  intro x hx
  simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx ⊢
  obtain ⟨⟨a, ha, rfl⟩, h0, h1⟩ := hx
  exact ⟨⟨a, h a ha, rfl⟩, h0, h1⟩

theorem subRefuteFrom_mono' {M k : ℕ} {A A' : List ℕ} (h : ∀ a ∈ A, a ∈ A')
    (h' : SubRefuteFrom M A' k) : SubRefuteFrom M A k :=
  fun hb => h' (build_subset hb (avMA_mono h))

theorem subRefuteFrom_mono {M k : ℕ} {A A' : List ℕ} (h : A.all (fun a => A'.contains a) = true)
    (h' : SubRefuteFrom M A' k) : SubRefuteFrom M A k :=
  subRefuteFrom_mono' (fun a ha => List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'

theorem maskList_sub (L : List ℕ) : ∀ (am a : ℕ), a ∈ maskList L am → a ∈ L := by
  induction L with
  | nil => intro am a ha; simp [maskList] at ha
  | cons x xs ih =>
    intro am a ha
    simp only [maskList] at ha
    split_ifs at ha
    · rcases List.mem_cons.mp ha with rfl | h'
      · exact List.mem_cons.mpr (Or.inl rfl)
      · exact List.mem_cons.mpr (Or.inr (ih _ _ h'))
    · exact List.mem_cons.mpr (Or.inr (ih _ _ ha))

theorem subRefuteFrom_of_full (am : ℕ) {M k : ℕ} (h : SubRefute M k) : SubRefuteFrom M (inpA am) k :=
  subRefuteFrom_mono' (fun a ha => maskList_sub INP_ALL am a ha) h

theorem ball_full (am : ℕ) {lanes : List (ℕ × ℕ)} (h : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1)) :
    ∀ p ∈ lanes, SubRefuteFrom p.1 (inpA am) (p.2 - 1) :=
  fun p hp => subRefuteFrom_of_full am (h p hp)

def RootFree (M : ℕ) (A : List ℕ) (K : ℕ) (req : List ℕ) : Prop :=
  ∀ (zs : List ℕ) (S : Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
    ¬ livePor (bopM M) (uopM M) (TARGET_FULL &&& M) 0 zs S

theorem subRefuteFrom_of_rootFree {M K : ℕ} {A : List ℕ} (h : RootFree M A K []) :
    SubRefuteFrom M A K := by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩ := exists_min_por hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor

theorem rootFree_split (w : ℕ) {M K : ℕ} {A A' req : List ℕ}
    (hA : A.all (fun a => a == w || A'.contains a) = true)
    (h1 : RootFree M A' K req) (h2 : RootFree M A K (w :: req)) : RootFree M A K req := by
  intro zs S hle hS hreq hpor
  by_cases hw : w &&& M ∈ S
  · refine h2 zs S hle hS ?_ hpor
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact hw
    · exact hreq r hr'
  · refine h1 zs S hle ?_ hreq hpor
    intro x hx
    have hxA := hS hx
    simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hxA ⊢
    obtain ⟨⟨a, ha, rfl⟩, h0, h1'⟩ := hxA
    refine ⟨⟨a, ?_, rfl⟩, h0, h1'⟩
    have hb := List.all_eq_true.mp hA a ha
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hb
    rcases hb with rfl | hmem
    · exact absurd hx hw
    · exact hmem

def reqIn (M : ℕ) (req : List ℕ) (l : List W) : Bool :=
  req.all (fun r => (l.map W.tt).contains (Nat.land r M))

def mkInpwA (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) : List W :=
  let pairs := mkPairs M target (List.range NM)
  let raw := (A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW pairs lanes)

def checkNodeA (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 13 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (18 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)

theorem prove_rootFree {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : checkNodeA M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    RootFree M A K req := by
  unfold checkNodeA at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 18 + K := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro zs S hzs_le hS_sub hreq hpor
  rw [← ht_eq] at hpor
  let l := inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub : l ∈ inpw.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : (l.map W.tt).Nodup := by
    have hsubl : (l.map W.tt).Sublist (inpw.map W.tt) := List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l : ∀ w ∈ l, WWF M pairs lanes w := fun w hw =>
    checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs : (l.map W.tt).toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av := hS_sub hxS
      simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩ := List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor' : livePor (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := livePor_to_trace hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInv (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, avMA (lanes.getD idx (0, 0)).1 A, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    have hw_inpw : w ∈ inpw := (List.mem_filter.mp hw).1
    obtain ⟨u, hu_in, hu_eq⟩ := List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm : w.tt &&& (lanes.getD idx (0, 0)).1 = u &&& (lanes.getD idx (0, 0)).1 := by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0 : u &&& (lanes.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& (lanes.getD idx (0, 0)).1 = (lanes.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have hgd_l : (binit - sumC l) &&& guard = guard := by
    rw [hguard]
    exact laneInv_guard (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hpairs hwf_l htr'
      rw [hl, ncuts_nil] at h1
      have hp_pos : 0 < pairs.length := by
        have hpos : ∃ b < NM, M.testBit b = true ∧ target.testBit b = true := by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        have hneg : ∃ b < NM, M.testBit b = true ∧ target.testBit b = false := by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · have htb : target.testBit b = true := by
                cases h : target.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb, hMb]
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : okRoot m60 guard binit K l = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, land_eq]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact ncuts1_of_live hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_live hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_live hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : reqIn M req l = true := by
    simp only [reqIn, List.all_eq_true, land_eq, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  have h1 := noptF_complete (avM_fn := fun M' => avMA M' A) ht0 ht1 hpairs hL_props K 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !noptF M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2

theorem filter_reqIn_nil (M : ℕ) (p : List W → Bool) (L : List (List W)) :
    L.filter (fun l => reqIn M [] l && p l) = L.filter p := by
  have h : (fun l => reqIn M [] l && p l) = p := by
    funext l; simp [reqIn]
  rw [h]

theorem prove_submatA {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A : List ℕ}
    (hchk : checkNodeA M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefuteFrom M A K := by
  refine subRefuteFrom_of_rootFree (prove_rootFree (req := []) hchk hL ?_)
  rw [filter_reqIn_nil]; exact hRoots

theorem transportA (xs : List (ℕ × ℕ)) {M M' k : ℕ} {A A' : List ℕ}
    (hM : permGateWord xs M = M')
    (hT : permGateWord xs (TARGET_FULL &&& M) = TARGET_FULL &&& M')
    (hA : (avMA M A).image (permGateWord xs) = avMA M' A')
    (h : SubRefuteFrom M' A' k) : SubRefuteFrom M A k := by
  intro hb
  have hb' := permGateWord_build xs M (TARGET_FULL &&& M) k (avMA M A) hb
  rw [hM, hT, hA] at hb'
  exact h hb'

theorem prove_submat {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefute M K :=
  prove_submatA (A := INP_ALL) hchk hL hRoots

def checkNodeS (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 13 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (18 + K))

theorem checkNodeA_eqS (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) :
    checkNodeA M target ngoal m60 guard binit K lanes inpw A =
      (checkNodeS M target ngoal m60 guard binit K lanes &&
      decide (inpw.map W.tt).Nodup &&
      inpw.all (checkW M (mkPairs M target (List.range NM)) lanes) &&
      A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
      inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)) := rfl

theorem dedupNat_mem : ∀ (xs acc : List ℕ) (y : ℕ), y ∈ dedupNat xs acc ↔ y ∈ xs ∨ y ∈ acc := by
  intro xs
  induction xs with
  | nil => intro acc y; simp [dedupNat]
  | cons x xs ih =>
    intro acc y
    by_cases hc : acc.contains x = true
    · have hx : x ∈ acc := List.contains_iff_mem.mp hc
      rw [dedupNat, if_pos hc, ih, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · rintro ((rfl | h) | h)
        · exact Or.inr hx
        · exact Or.inl h
        · exact Or.inr h
    · rw [dedupNat, if_neg hc, ih, List.mem_cons, List.mem_cons]
      tauto

theorem dedupNat_nodup : ∀ (xs acc : List ℕ), acc.Nodup → (dedupNat xs acc).Nodup := by
  intro xs
  induction xs with
  | nil => intro acc h; rw [dedupNat]; exact List.nodup_reverse.mpr h
  | cons x xs ih =>
    intro acc h
    by_cases hc : acc.contains x = true
    · rw [dedupNat, if_pos hc]; exact ih acc h
    · rw [dedupNat, if_neg hc]
      exact ih _ (List.nodup_cons.mpr ⟨fun hx => hc (List.contains_iff_mem.mpr hx), h⟩)

theorem mkW_tt (pairs lanes : List (ℕ × ℕ)) (w : ℕ) : (mkW pairs lanes w).tt = w := rfl

theorem map_tt_mkW (pairs lanes : List (ℕ × ℕ)) :
    ∀ L : List ℕ, (L.map (mkW pairs lanes)).map W.tt = L := by
  intro L
  induction L with
  | nil => rfl
  | cons x L ih => simp only [List.map_cons, ih, mkW_tt]

theorem mkInpwA_tt (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) :
    (mkInpwA M target lanes A).map W.tt =
      dedupNat ((A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)) [] :=
  map_tt_mkW _ _ _

theorem checkW_mkW {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {y : ℕ} (hy : Nat.land y M = y)
    (h0 : Nat.beq y 0 = false) (h1 : Nat.beq y M = false) :
    checkW M pairs lanes (mkW pairs lanes y) = true := by
  have e : checkW M pairs lanes (mkW pairs lanes y) =
      (Nat.beq (Nat.land y M) y && !Nat.beq y 0 && !Nat.beq y M &&
      Nat.beq (loOf pairs y) (loOf pairs y) && Nat.beq (hiOf pairs y) (hiOf pairs y) &&
      Nat.beq (Nat.xor (loOf pairs y) (hiOf pairs y)) (Nat.xor (loOf pairs y) (hiOf pairs y)) &&
      Nat.beq (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y)))
        (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y))) &&
      Nat.beq (packFlatA y lanes) (packFlatA y lanes) && Nat.beq (packFlatB y lanes) (packFlatB y lanes) &&
      Nat.beq (Nat.lor (packFlatA y lanes) (packFlatB y lanes))
        (Nat.lor (packFlatA y lanes) (packFlatB y lanes))) := rfl
  rw [e, hy, h0, h1]
  simp [Nat.beq_refl]

theorem mem_mkInpwA {M target : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ} {w : W}
    (hw : w ∈ mkInpwA M target lanes A) :
    ∃ x ∈ A, w = mkW (mkPairs M target (List.range NM)) lanes (Nat.land x M) ∧
      Nat.beq (Nat.land x M) 0 = false ∧ Nat.beq (Nat.land x M) M = false := by
  simp only [mkInpwA, List.mem_map] at hw
  obtain ⟨y, hy, rfl⟩ := hw
  have h := (dedupNat_mem _ [] y).mp hy
  simp only [List.not_mem_nil, or_false, List.mem_filter, List.mem_map, Bool.and_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨x, hx, rfl⟩, h0, h1⟩ := h
  exact ⟨x, hx, rfl, h0, h1⟩

theorem checkNodeA_mk {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (h : checkNodeS M target ngoal m60 guard binit K lanes = true) :
    checkNodeA M target ngoal m60 guard binit K lanes (mkInpwA M target lanes A) A = true := by
  rw [checkNodeA_eqS, h, Bool.true_and]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [mkInpwA_tt]; exact dedupNat_nodup _ _ List.nodup_nil
  · intro w hw
    obtain ⟨x, _, rfl, h0, h1⟩ := mem_mkInpwA hw
    exact checkW_mkW (by rw [land_eq, land_eq, Nat.and_assoc, Nat.and_self]) h0 h1
  · intro x hx
    show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
      ((mkInpwA M target lanes A).map W.tt).contains (Nat.land x M)) = true
    rw [mkInpwA_tt]
    cases h0 : Nat.beq (Nat.land x M) 0
    · cases h1 : Nat.beq (Nat.land x M) M
      · simp only [Bool.false_or]
        apply List.contains_iff_mem.mpr
        apply (dedupNat_mem _ _ _).mpr
        left
        simp only [List.mem_filter, List.mem_map, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨⟨x, hx, rfl⟩, h0, h1⟩
      · simp
    · simp
  · intro w hw
    obtain ⟨x, hx, rfl, _, _⟩ := mem_mkInpwA hw
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)

theorem prove_submatS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes INP_ALL).sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefute M K :=
  prove_submatA (A := INP_ALL) (checkNodeA_mk hchk) hL hRoots

theorem prove_submatAS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes A).sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefuteFrom M A K :=
  prove_submatA (checkNodeA_mk hchk) hL hRoots

theorem prove_rootFreeS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
    {A req : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes A).sublists.filter
      (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    RootFree M A K req :=
  prove_rootFree (checkNodeA_mk hchk) hL hRoots

theorem bc {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := ball_cons ha hl

theorem rootFree_of_subRefuteFrom {M K : ℕ} {A : List ℕ} (req : List ℕ) (h : SubRefuteFrom M A K) :
    RootFree M A K req := by
  intro zs S hle hS _ hpor
  exact h (build_subset (build_mono (liveTrace_to_build (livePor_to_trace hpor)) hle) hS)

theorem ballMono (A : List ℕ) (F : List (ℕ × ℕ × ℕ))
    (hF : ∀ q ∈ F, SubRefuteFrom q.1 (inpA q.2.2) (q.2.1 - 1))
    (hA : F.all (fun q => A.all (fun x => (inpA q.2.2).contains x)) = true) :
    ∀ p ∈ F.map (fun q => (q.1, q.2.1)), SubRefuteFrom p.1 A (p.2 - 1) := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact subRefuteFrom_mono (List.all_eq_true.mp hA q hq) (hF q hq)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q1 : RootFree 2145 (inpA 67) 3 [] := prove_rootFreeS (target := 2049) (ngoal := 96) (m60 := 15) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s2 : SubRefuteFrom 2145 (inpA 67) 3 := subRefuteFrom_of_rootFree q1
lemma t3 : SubRefuteFrom 2145 (inpA 339) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q4 : RootFree 620759397 (inpA 339) 5 [] := prove_rootFreeS (target := 67111169) (ngoal := 553648228) (m60 := 1048575) (guard := 32) (binit := 33) (lanes := [(2145,4)]) (by decide +kernel) (bc t3 ball_nil) (by decide +kernel)
lemma s5 : SubRefuteFrom 620759397 (inpA 339) 5 := subRefuteFrom_of_rootFree q4
lemma t6 : SubRefuteFrom 620759397 (inpA 1363) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q7 : RootFree 889195893 (inpA 1363) 6 [] := prove_rootFreeS (target := 335547665) (ngoal := 553648228) (m60 := 34359738367) (guard := 32) (binit := 32) (lanes := [(620759397,6)]) (by decide +kernel) (bc t6 ball_nil) (by decide +kernel)
lemma s8 : SubRefuteFrom 889195893 (inpA 1363) 6 := subRefuteFrom_of_rootFree q7
lemma t9 : SubRefuteFrom 889195893 (inpA 1367) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q10 : RootFree 872631604 (inpA 1303) 4 [] := prove_rootFreeS (target := 335547664) (ngoal := 537083940) (m60 := 68719476735) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s11 : SubRefuteFrom 872631604 (inpA 1303) 4 := subRefuteFrom_of_rootFree q10
lemma t12 : SubRefuteFrom 872631604 (inpA 1367) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q13 : RootFree 889412981 (inpA 1367) 7 [] := prove_rootFreeS (target := 335547665) (ngoal := 553865316) (m60 := 0x7fffffffffffffff) (guard := 2080) (binit := 2208) (lanes := [(889195893,7),(872631604,5)]) (by decide +kernel) (bc t9 (bc t12 ball_nil)) (by decide +kernel)
lemma s14 : SubRefuteFrom 889412981 (inpA 1367) 7 := subRefuteFrom_of_rootFree q13
lemma t15 : SubRefuteFrom 889412981 (inpA 1879) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s14
lemma t16 : SubRefuteFrom 939757056 (inpA 1814) 5 := transportA [(26,28),(24,27),(16,17),(15,17),(10,16),(9,15),(8,10),(6,9),(5,17),(2,16),(0,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q17 : RootFree 1006882560 (inpA 1814) 6 [] := prove_rootFreeS (target := 335580416) (ngoal := 671302144) (m60 := 68719476735) (guard := 32) (binit := 32) (lanes := [(939757056,6)]) (by decide +kernel) (bc t16 ball_nil) (by decide +kernel)
lemma s18 : SubRefuteFrom 1006882560 (inpA 1814) 6 := subRefuteFrom_of_rootFree q17
lemma t19 : SubRefuteFrom 1006882560 (inpA 1815) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s18
lemma t20 : SubRefuteFrom 233016 (inpA 1815) 5 := transportA [(17,29),(16,26),(15,24),(8,10),(6,9),(5,17),(4,16),(3,15),(2,16),(0,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q21 : RootFree 1006882620 (inpA 1815) 7 [] := prove_rootFreeS (target := 335580432) (ngoal := 671302188) (m60 := 0x7fffffffffffffff) (guard := 2080) (binit := 2144) (lanes := [(1006882560,7),(233016,6)]) (by decide +kernel) (bc t19 (bc t20 ball_nil)) (by decide +kernel)
lemma s22 : SubRefuteFrom 1006882620 (inpA 1815) 7 := subRefuteFrom_of_rootFree q21
lemma t23 : SubRefuteFrom 1006882620 (inpA 1879) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s22
lemma t24 : SubRefuteFrom 738380544 (inpA 854) 5 := transportA [(24,27),(15,17),(9,15),(6,9),(5,17),(2,14),(0,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q25 : RootFree 755161920 (inpA 854) 6 [] := prove_rootFreeS (target := 67143936) (ngoal := 688017984) (m60 := 4294967295) (guard := 32) (binit := 32) (lanes := [(738380544,6)]) (by decide +kernel) (bc t24 ball_nil) (by decide +kernel)
lemma s26 : SubRefuteFrom 755161920 (inpA 854) 6 := subRefuteFrom_of_rootFree q25
lemma t27 : SubRefuteFrom 755161920 (inpA 1879) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s26
lemma t28 : SubRefuteFrom 889195893 (inpA 1879) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s8
lemma t29 : SubRefuteFrom 956538432 (inpA 1879) 6 := transportA [(26,28),(14,16),(8,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s26
lemma t30 : SubRefuteFrom 166400 (inpA 582) 3 := transportA [(15,17),(9,15),(6,9),(5,17),(0,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q31 : RootFree 170560 (inpA 582) 4 [] := prove_rootFreeS (target := 34816) (ngoal := 135744) (m60 := 255) (guard := 32) (binit := 32) (lanes := [(166400,4)]) (by decide +kernel) (bc t30 ball_nil) (by decide +kernel)
lemma s32 : SubRefuteFrom 170560 (inpA 582) 4 := subRefuteFrom_of_rootFree q31
lemma t33 : SubRefuteFrom 170560 (inpA 583) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q34 : RootFree 170601 (inpA 583) 5 [] := prove_rootFreeS (target := 34817) (ngoal := 135784) (m60 := 262143) (guard := 32) (binit := 32) (lanes := [(170560,5)]) (by decide +kernel) (bc t33 ball_nil) (by decide +kernel)
lemma s35 : SubRefuteFrom 170601 (inpA 583) 5 := subRefuteFrom_of_rootFree q34
lemma t36 : SubRefuteFrom 170601 (inpA 1879) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s35
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q37 : RootFree 1023663997 (inpA 1879) 9 [] := prove_rootFreeS (target := 335580433) (ngoal := 688083564) (m60 := 0xffffffffffffffffffffffff) (guard := 34905131040) (binit := 38160443489) (lanes := [(889412981,8),(1006882620,8),(755161920,7),(889195893,7),(956538432,7),(170601,6)]) (by decide +kernel) (bc t15 (bc t23 (bc t27 (bc t28 (bc t29 (bc t36 ball_nil)))))) (by decide +kernel)
lemma s38 : SubRefuteFrom 1023663997 (inpA 1879) 9 := subRefuteFrom_of_rootFree q37
lemma t39 : SubRefuteFrom 1023663997 (inpA 2007) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s38
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q40 : RootFree 1057226751 (inpA 2007) 10 [] := prove_rootFreeS (target := 335580563) (ngoal := 721646188) (m60 := 0xfffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(1023663997,10)]) (by decide +kernel) (bc t39 ball_nil) (by decide +kernel)
lemma s41 : SubRefuteFrom 1057226751 (inpA 2007) 10 := subRefuteFrom_of_rootFree q40
lemma t42 : SubRefuteFrom 1057226751 (inpA 2015) 10 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s41
lemma t43 : SubRefuteFrom 11184768 (inpA 926) 5 := transportA [(24,26),(23,29),(21,26),(19,24),(15,17),(13,17),(9,13),(8,15),(7,15),(6,9),(5,17),(2,13),(0,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s5
lemma t44 : SubRefuteFrom 738380544 (inpA 926) 5 := transportA [(24,27),(15,17),(9,15),(6,9),(5,17),(2,14),(0,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q45 : RootFree 784001920 (inpA 926) 7 [] := prove_rootFreeS (target := 67668352) (ngoal := 716333568) (m60 := 0xfffffffffffffff) (guard := 2080) (binit := 2145) (lanes := [(11184768,6),(738380544,6)]) (by decide +kernel) (bc t43 (bc t44 ball_nil)) (by decide +kernel)
lemma s46 : SubRefuteFrom 784001920 (inpA 926) 7 := subRefuteFrom_of_rootFree q45
lemma t47 : SubRefuteFrom 784001920 (inpA 1950) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s46
lemma t48 : SubRefuteFrom 988524160 (inpA 1950) 7 := transportA [(27,29),(26,28),(25,26),(23,27),(22,25),(21,29),(19,28),(14,27),(13,27),(8,25),(7,25),(5,29),(4,28),(3,27),(2,25)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s22
lemma t49 : SubRefuteFrom 1022611200 (inpA 1950) 7 := transportA [(5,23),(4,22),(3,21),(2,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s22
lemma t50 : SubRefuteFrom 15445632 (inpA 1950) 6 := transportA [(23,29),(22,28),(21,27),(19,26),(13,14),(7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s18
lemma t51 : SubRefuteFrom 1006882560 (inpA 1950) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s18
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q52 : RootFree 1056698240 (inpA 1950) 9 [] := prove_rootFreeS (target := 340299136) (ngoal := 716399104) (m60 := 0x7ffffffffffffffffffffffff) (guard := 545392672) (binit := 579475553) (lanes := [(784001920,8),(988524160,8),(1022611200,8),(15445632,7),(1006882560,7)]) (by decide +kernel) (bc t47 (bc t48 (bc t49 (bc t50 (bc t51 ball_nil))))) (by decide +kernel)
lemma s53 : SubRefuteFrom 1056698240 (inpA 1950) 9 := subRefuteFrom_of_rootFree q52
lemma t54 : SubRefuteFrom 1056698240 (inpA 2014) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s53
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q55 : RootFree 1073741760 (inpA 2014) 10 [] := prove_rootFreeS (target := 340299136) (ngoal := 733442624) (m60 := 0x7fffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(1056698240,10)]) (by decide +kernel) (bc t54 ball_nil) (by decide +kernel)
lemma s56 : SubRefuteFrom 1073741760 (inpA 2014) 10 := subRefuteFrom_of_rootFree q55
lemma t57 : SubRefuteFrom 1073741760 (inpA 2015) 10 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s56
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q58 : RootFree 1073741823 (inpA 2015) 11 [] := prove_rootFreeS (target := 340299155) (ngoal := 733442668) (m60 := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 2080) (binit := 2080) (lanes := [(1057226751,11),(1073741760,11)]) (by decide +kernel) (bc t42 (bc t57 ball_nil)) (by decide +kernel)
lemma s59 : SubRefuteFrom 1073741823 (inpA 2015) 11 := subRefuteFrom_of_rootFree q58
lemma t60 : SubRefuteFrom 1073741823 (inpA 2047) 11 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s59
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q61 : RootFree 852172800 (inpA 1180) 3 [] := prove_rootFreeS (target := 273154048) (ngoal := 579018752) (m60 := 262143) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s62 : SubRefuteFrom 852172800 (inpA 1180) 3 := subRefuteFrom_of_rootFree q61
lemma t63 : SubRefuteFrom 852172800 (inpA 1181) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s62
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q64 : RootFree 852172850 (inpA 1181) 4 [] := prove_rootFreeS (target := 273154066) (ngoal := 579018784) (m60 := 34359738367) (guard := 32) (binit := 32) (lanes := [(852172800,4)]) (by decide +kernel) (bc t63 ball_nil) (by decide +kernel)
lemma s65 : SubRefuteFrom 852172850 (inpA 1181) 4 := subRefuteFrom_of_rootFree q64
lemma t66 : SubRefuteFrom 852172850 (inpA 1183) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s65
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q67 : RootFree 852176050 (inpA 1183) 5 [] := prove_rootFreeS (target := 273157266) (ngoal := 579018784) (m60 := 0xffffffffffffff) (guard := 32) (binit := 32) (lanes := [(852172850,5)]) (by decide +kernel) (bc t66 ball_nil) (by decide +kernel)
lemma s68 : SubRefuteFrom 852176050 (inpA 1183) 5 := subRefuteFrom_of_rootFree q67
lemma t69 : SubRefuteFrom 852176050 (inpA 1247) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q70 : RootFree 869219571 (inpA 1247) 8 [] := prove_rootFreeS (target := 273157267) (ngoal := 596062304) (m60 := 0x7ffffffffffffffffffffffff) (guard := 32) (binit := 34) (lanes := [(852176050,6)]) (by decide +kernel) (bc t69 ball_nil) (by decide +kernel)
lemma s71 : SubRefuteFrom 869219571 (inpA 1247) 8 := subRefuteFrom_of_rootFree q70
lemma t72 : SubRefuteFrom 869219571 (inpA 1759) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s71
lemma t73 : SubRefuteFrom 852172850 (inpA 1245) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s65
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q74 : RootFree 869007411 (inpA 1241) 4 [] := prove_rootFreeS (target := 273154067) (ngoal := 595853344) (m60 := 68719476735) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s75 : SubRefuteFrom 869007411 (inpA 1241) 4 := subRefuteFrom_of_rootFree q74
lemma t76 : SubRefuteFrom 869007411 (inpA 1245) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s75
lemma t77 : SubRefuteFrom 9318435 (inpA 1245) 3 := transportA [(25,29),(23,25),(19,28),(18,29),(16,28),(13,28),(12,28),(5,25),(1,22),(0,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s62
lemma t78 : SubRefuteFrom 822284337 (inpA 1245) 3 := transportA [(24,25),(22,23),(19,23),(13,23),(12,23),(5,22),(4,19),(0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s62
lemma t79 : SubRefuteFrom 852172800 (inpA 1245) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s62
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q80 : RootFree 869216307 (inpA 1245) 6 [] := prove_rootFreeS (target := 273154067) (ngoal := 596062240) (m60 := 0xfffffffffffffff) (guard := 545392672) (binit := 579479649) (lanes := [(852172850,5),(869007411,5),(9318435,4),(822284337,4),(852172800,4)]) (by decide +kernel) (bc t73 (bc t76 (bc t77 (bc t78 (bc t79 ball_nil))))) (by decide +kernel)
lemma s81 : SubRefuteFrom 869216307 (inpA 1245) 6 := subRefuteFrom_of_rootFree q80
lemma t82 : SubRefuteFrom 869216307 (inpA 1757) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s81
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q83 : RootFree 443129856 (inpA 1692) 5 [] := prove_rootFreeS (target := 273186816) (ngoal := 169943040) (m60 := 1048575) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s84 : SubRefuteFrom 443129856 (inpA 1692) 5 := subRefuteFrom_of_rootFree q83
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q85 : RootFree 988520448 (inpA 1692) 5 [] := prove_rootFreeS (target := 273186816) (ngoal := 715333632) (m60 := 4294967295) (guard := 32) (binit := 31) (lanes := [(443129856,6)]) (by decide +kernel) (bc s84 ball_nil) (by decide +kernel)
lemma s86 : SubRefuteFrom 988520448 (inpA 1692) 5 := subRefuteFrom_of_rootFree q85
lemma t87 : SubRefuteFrom 988520448 (inpA 1693) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s86
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q88 : RootFree 988520506 (inpA 1693) 6 [] := prove_rootFreeS (target := 273186834) (ngoal := 715333672) (m60 := 0xfffffffffffffff) (guard := 32) (binit := 32) (lanes := [(988520448,6)]) (by decide +kernel) (bc t87 ball_nil) (by decide +kernel)
lemma s89 : SubRefuteFrom 988520506 (inpA 1693) 6 := subRefuteFrom_of_rootFree q88
lemma t90 : SubRefuteFrom 988520506 (inpA 1757) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s89
lemma t91 : SubRefuteFrom 11448363 (inpA 1757) 5 := transportA [(27,29),(25,29),(23,27),(21,25),(19,28),(18,29),(16,28),(13,28),(12,28),(5,27),(3,25),(1,22),(0,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s86
lemma t92 : SubRefuteFrom 956534841 (inpA 1757) 5 := transportA [(24,25),(22,23),(21,23),(19,23),(13,23),(12,23),(5,22),(4,21),(3,19),(0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s86
lemma t93 : SubRefuteFrom 988520448 (inpA 1757) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s86
lemma t94 : SubRefuteFrom 869007411 (inpA 1757) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s75
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q95 : RootFree 1005563963 (inpA 1757) 8 [] := prove_rootFreeS (target := 273186835) (ngoal := 732377128) (m60 := 0x7ffffffffffffffffffffff) (guard := 34905131040) (binit := 38160443489) (lanes := [(869216307,7),(988520506,7),(11448363,6),(956534841,6),(988520448,6),(869007411,5)]) (by decide +kernel) (bc t82 (bc t90 (bc t91 (bc t92 (bc t93 (bc t94 ball_nil)))))) (by decide +kernel)
lemma s96 : SubRefuteFrom 1005563963 (inpA 1757) 8 := subRefuteFrom_of_rootFree q95
lemma t97 : SubRefuteFrom 1005563963 (inpA 1759) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s96
lemma t98 : SubRefuteFrom 170560 (inpA 599) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q99 : RootFree 688036457 (inpA 599) 6 [] := prove_rootFreeS (target := 34817) (ngoal := 688001640) (m60 := 134217727) (guard := 32) (binit := 33) (lanes := [(170560,5)]) (by decide +kernel) (bc t98 ball_nil) (by decide +kernel)
lemma s100 : SubRefuteFrom 688036457 (inpA 599) 6 := subRefuteFrom_of_rootFree q99
lemma t101 : SubRefuteFrom 688036457 (inpA 727) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s100
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q102 : RootFree 721599211 (inpA 727) 7 [] := prove_rootFreeS (target := 34947) (ngoal := 721564264) (m60 := 0x7fffffffffffff) (guard := 32) (binit := 32) (lanes := [(688036457,7)]) (by decide +kernel) (bc t101 ball_nil) (by decide +kernel)
lemma s103 : SubRefuteFrom 721599211 (inpA 727) 7 := subRefuteFrom_of_rootFree q102
lemma t104 : SubRefuteFrom 721599211 (inpA 1759) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s103
lemma t105 : SubRefuteFrom 988524160 (inpA 1759) 7 := transportA [(27,29),(26,28),(25,26),(23,27),(22,25),(21,29),(19,28),(14,27),(13,27),(8,25),(7,25),(5,29),(4,28),(3,27),(2,25)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s22
lemma t106 : SubRefuteFrom 170560 (inpA 1607) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q107 : RootFree 237177 (inpA 1607) 6 [] := prove_rootFreeS (target := 35857) (ngoal := 201320) (m60 := 34359738367) (guard := 32) (binit := 33) (lanes := [(170560,5)]) (by decide +kernel) (bc t106 ball_nil) (by decide +kernel)
lemma s108 : SubRefuteFrom 237177 (inpA 1607) 6 := subRefuteFrom_of_rootFree q107
lemma t109 : SubRefuteFrom 237177 (inpA 1759) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s108
lemma t110 : SubRefuteFrom 241338 (inpA 1759) 6 := transportA [(27,29),(26,28),(14,29),(13,29),(8,28),(7,28),(5,27),(4,26),(3,14),(1,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s18
lemma t111 : SubRefuteFrom 11451072 (inpA 1759) 6 := transportA [(23,29),(21,27),(19,26),(18,24),(13,14),(7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s26
lemma t112 : SubRefuteFrom 15179328 (inpA 1759) 6 := transportA [(26,27),(23,29),(22,27),(21,26),(18,24),(14,16),(8,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s26
lemma t113 : SubRefuteFrom 956538432 (inpA 1759) 6 := transportA [(26,28),(14,16),(8,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s26
lemma t114 : SubRefuteFrom 2145 (inpA 1091) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q115 : RootFree 3185 (inpA 1091) 4 [] := prove_rootFreeS (target := 3089) (ngoal := 96) (m60 := 255) (guard := 32) (binit := 32) (lanes := [(2145,4)]) (by decide +kernel) (bc t114 ball_nil) (by decide +kernel)
lemma s116 : SubRefuteFrom 3185 (inpA 1091) 4 := subRefuteFrom_of_rootFree q115
lemma t117 : SubRefuteFrom 3185 (inpA 1731) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s116
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q118 : RootFree 3835 (inpA 1731) 6 [] := prove_rootFreeS (target := 3219) (ngoal := 616) (m60 := 16777215) (guard := 32) (binit := 33) (lanes := [(3185,5)]) (by decide +kernel) (bc t117 ball_nil) (by decide +kernel)
lemma s119 : SubRefuteFrom 3835 (inpA 1731) 6 := subRefuteFrom_of_rootFree q118
lemma t120 : SubRefuteFrom 3835 (inpA 1759) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s119
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q121 : RootFree 1005567739 (inpA 1759) 10 [] := prove_rootFreeS (target := 273190035) (ngoal := 732377704) (m60 := 0x3fffffffffffffffffffffffffffffffffffff) (guard := 0x820820820820820) (binit := 0x8e38e38e38a2861) (lanes := [(869219571,9),(1005563963,9),(721599211,8),(988524160,8),(237177,7),(241338,7),(11451072,7),(15179328,7),(956538432,7),(3835,7)]) (by decide +kernel) (bc t72 (bc t97 (bc t104 (bc t105 (bc t109 (bc t110 (bc t111 (bc t112 (bc t113 (bc t120 ball_nil)))))))))) (by decide +kernel)
lemma s122 : SubRefuteFrom 1005567739 (inpA 1759) 10 := subRefuteFrom_of_rootFree q121
lemma t123 : SubRefuteFrom 1005567739 (inpA 1791) 10 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s122
lemma t124 : SubRefuteFrom 988524160 (inpA 1726) 7 := transportA [(27,29),(26,28),(25,26),(23,27),(22,25),(21,29),(19,28),(14,27),(13,27),(8,25),(7,25),(5,29),(4,28),(3,27),(2,25)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s22
lemma t125 : SubRefuteFrom 54539062400 (inpA 1726) 4 := transportA [(34,35),(31,34),(29,31),(28,29),(26,28),(25,31),(23,25),(22,29),(19,28),(17,35),(16,34),(14,31),(8,25),(7,25),(5,29),(4,28),(2,25)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q126 : RootFree 63265549952 (inpA 1726) 8 [] := prove_rootFreeS (target := 273190016) (ngoal := 62992359936) (m60 := 0x7ffffffffffffffffffffff) (guard := 2080) (binit := 2272) (lanes := [(988524160,8),(54539062400,5)]) (by decide +kernel) (bc t124 (bc t125 ball_nil)) (by decide +kernel)
lemma s127 : SubRefuteFrom 63265549952 (inpA 1726) 8 := subRefuteFrom_of_rootFree q126
lemma t128 : SubRefuteFrom 63265549952 (inpA 1790) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s127
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q129 : RootFree 64356335296 (inpA 1790) 9 [] := prove_rootFreeS (target := 273190016) (ngoal := 64083145280) (m60 := 0x3fffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(63265549952,9)]) (by decide +kernel) (bc t128 ball_nil) (by decide +kernel)
lemma s130 : SubRefuteFrom 64356335296 (inpA 1790) 9 := subRefuteFrom_of_rootFree q129
lemma t131 : SubRefuteFrom 64356335296 (inpA 1791) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s130
lemma t132 : SubRefuteFrom 55629843699 (inpA 1791) 8 := transportA [(17,35),(16,34),(13,31),(12,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s71
lemma t133 : SubRefuteFrom 63250345658 (inpA 1791) 8 := transportA [(5,23),(4,22),(3,21),(1,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s127
lemma t134 : SubRefuteFrom 46171077355 (inpA 1791) 7 := transportA [(29,35),(27,33),(25,31),(24,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s103
lemma t135 : SubRefuteFrom 61203521145 (inpA 1791) 7 := transportA [(33,34),(29,35),(27,33),(25,34),(24,30),(13,16),(7,10),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s103
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q136 : RootFree 64356335355 (inpA 1791) 11 [] := prove_rootFreeS (target := 273190035) (ngoal := 64083145320) (m60 := 0xffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 34905131040) (binit := 38177220704) (lanes := [(1005567739,11),(64356335296,10),(55629843699,9),(63250345658,9),(46171077355,8),(61203521145,8)]) (by decide +kernel) (bc t123 (bc t131 (bc t132 (bc t133 (bc t134 (bc t135 ball_nil)))))) (by decide +kernel)
lemma s137 : SubRefuteFrom 64356335355 (inpA 1791) 11 := subRefuteFrom_of_rootFree q136
lemma t138 : SubRefuteFrom 64356335355 (inpA 2047) 11 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s137
lemma t139 : SubRefuteFrom 10918505 (inpA 879) 6 := transportA [(23,29),(21,27),(18,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s100
lemma t140 : SubRefuteFrom 48318569280 (inpA 879) 6 := transportA [(29,35),(27,33),(26,32),(24,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s26
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q141 : RootFree 48330365805 (inpA 879) 8 [] := prove_rootFreeS (target := 4295002369) (ngoal := 44035363436) (m60 := 0x7ffffffffffffffffff) (guard := 2080) (binit := 2145) (lanes := [(10918505,7),(48318569280,7)]) (by decide +kernel) (bc t139 (bc t140 ball_nil)) (by decide +kernel)
lemma s142 : SubRefuteFrom 48330365805 (inpA 879) 8 := subRefuteFrom_of_rootFree q141
lemma t143 : SubRefuteFrom 48330365805 (inpA 1903) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s142
lemma t144 : SubRefuteFrom 15179328 (inpA 1615) 6 := transportA [(26,27),(23,29),(22,27),(21,26),(18,24),(14,16),(8,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s26
lemma t145 : SubRefuteFrom 3185 (inpA 1615) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s116
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q146 : RootFree 15179385 (inpA 1615) 7 [] := prove_rootFreeS (target := 4230161) (ngoal := 10949224) (m60 := 0xfffffffffffffff) (guard := 2080) (binit := 2208) (lanes := [(15179328,7),(3185,5)]) (by decide +kernel) (bc t144 (bc t145 ball_nil)) (by decide +kernel)
lemma s147 : SubRefuteFrom 15179385 (inpA 1615) 7 := subRefuteFrom_of_rootFree q146
lemma t148 : SubRefuteFrom 15179385 (inpA 1903) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s147
lemma t149 : SubRefuteFrom 61203521145 (inpA 1903) 7 := transportA [(33,34),(29,35),(27,33),(25,34),(24,30),(13,16),(7,10),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s103
lemma t150 : SubRefuteFrom 64424759100 (inpA 1903) 7 := transportA [(34,35),(32,33),(29,34),(27,35),(26,32),(25,33),(23,35),(21,33),(20,34),(19,32),(16,23),(14,16),(13,14),(10,21),(8,10),(7,8),(5,20),(4,19),(3,13),(2,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s46
lemma t151 : SubRefuteFrom 64440487680 (inpA 1903) 7 := transportA [(33,34),(32,34),(29,35),(27,33),(26,32),(25,34),(23,35),(22,32),(21,33),(20,34),(19,32),(14,16),(13,14),(8,10),(7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s46
lemma t152 : SubRefuteFrom 3185 (inpA 1379) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s116
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q153 : RootFree 56908320117 (inpA 1379) 6 [] := prove_rootFreeS (target := 4294970641) (ngoal := 52613349476) (m60 := 68719476735) (guard := 32) (binit := 33) (lanes := [(3185,5)]) (by decide +kernel) (bc t152 ball_nil) (by decide +kernel)
lemma s154 : SubRefuteFrom 56908320117 (inpA 1379) 6 := subRefuteFrom_of_rootFree q153
lemma t155 : SubRefuteFrom 56908320117 (inpA 1903) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s154
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q156 : RootFree 65514495869 (inpA 1903) 10 [] := prove_rootFreeS (target := 4299197713) (ngoal := 61215298156) (m60 := 0xffffffffffffffffffffffffffffffffff) (guard := 34905131040) (binit := 38160443553) (lanes := [(48330365805,9),(15179385,8),(61203521145,8),(64424759100,8),(64440487680,8),(56908320117,7)]) (by decide +kernel) (bc t143 (bc t148 (bc t149 (bc t150 (bc t151 (bc t155 ball_nil)))))) (by decide +kernel)
lemma s157 : SubRefuteFrom 65514495869 (inpA 1903) 10 := subRefuteFrom_of_rootFree q156
lemma t158 : SubRefuteFrom 65514495869 (inpA 1919) 10 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s157
lemma t159 : SubRefuteFrom 1023663997 (inpA 1911) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s38
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q160 : RootFree 22900899861 (inpA 1393) 5 [] := prove_rootFreeS (target := 4630511633) (ngoal := 18270388228) (m60 := 1048575) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s161 : SubRefuteFrom 22900899861 (inpA 1393) 5 := subRefuteFrom_of_rootFree q160
lemma t162 : SubRefuteFrom 22900899861 (inpA 1905) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s161
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q163 : RootFree 30534533148 (inpA 1841) 4 [] := prove_rootFreeS (target := 4630511632) (ngoal := 25904021516) (m60 := 1048575) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s164 : SubRefuteFrom 30534533148 (inpA 1841) 4 := subRefuteFrom_of_rootFree q163
lemma t165 : SubRefuteFrom 30534533148 (inpA 1905) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s164
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q166 : RootFree 27262976025 (inpA 1649) 3 [] := prove_rootFreeS (target := 268435473) (ngoal := 26994540552) (m60 := 262143) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s167 : SubRefuteFrom 27262976025 (inpA 1649) 3 := subRefuteFrom_of_rootFree q166
lemma t168 : SubRefuteFrom 27262976025 (inpA 1905) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s167
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q169 : RootFree 31625052189 (inpA 1905) 6 [] := prove_rootFreeS (target := 4630511633) (ngoal := 26994540556) (m60 := 34359738367) (guard := 133152) (binit := 141408) (lanes := [(22900899861,6),(30534533148,5),(27262976025,4)]) (by decide +kernel) (bc t162 (bc t165 (bc t168 ball_nil))) (by decide +kernel)
lemma s170 : SubRefuteFrom 31625052189 (inpA 1905) 6 := subRefuteFrom_of_rootFree q169
lemma t171 : SubRefuteFrom 31625052189 (inpA 1909) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s170
lemma t172 : SubRefuteFrom 419532825 (inpA 1909) 5 := transportA [(24,25),(21,22),(19,22),(13,22),(12,22),(4,21),(3,19),(0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s84
lemma t173 : SubRefuteFrom 22900899861 (inpA 1909) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s161
lemma t174 : SubRefuteFrom 30534647808 (inpA 1909) 5 := transportA [(32,33),(28,32),(27,33),(26,28),(25,34),(22,26),(21,27),(19,28),(14,16),(13,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s84
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q175 : RootFree 13086277632 (inpA 820) 3 [] := prove_rootFreeS (target := 4362108928) (ngoal := 8724168704) (m60 := 511) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s176 : SubRefuteFrom 13086277632 (inpA 820) 3 := subRefuteFrom_of_rootFree q175
lemma t177 : SubRefuteFrom 13086277632 (inpA 885) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s176
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q178 : RootFree 14176800781 (inpA 885) 5 [] := prove_rootFreeS (target := 4362108929) (ngoal := 9814691852) (m60 := 4294967295) (guard := 32) (binit := 33) (lanes := [(13086277632,4)]) (by decide +kernel) (bc t177 ball_nil) (by decide +kernel)
lemma s179 : SubRefuteFrom 14176800781 (inpA 885) 5 := subRefuteFrom_of_rootFree q178
lemma t180 : SubRefuteFrom 14176800781 (inpA 1909) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s179
lemma t181 : SubRefuteFrom 31138631709 (inpA 1909) 5 := transportA [(33,34),(32,33),(30,32),(27,30),(26,32),(24,33),(16,26),(15,32),(14,33),(12,14),(4,24),(3,33),(2,3),(0,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s179
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q182 : RootFree 31625170973 (inpA 1909) 8 [] := prove_rootFreeS (target := 4630544401) (ngoal := 26994626572) (m60 := 0xfffffffffffffff) (guard := 34905131040) (binit := 37086701729) (lanes := [(31625052189,7),(419532825,6),(22900899861,6),(30534647808,6),(14176800781,6),(31138631709,6)]) (by decide +kernel) (bc t171 (bc t172 (bc t173 (bc t174 (bc t180 (bc t181 ball_nil)))))) (by decide +kernel)
lemma s183 : SubRefuteFrom 31625170973 (inpA 1909) 8 := subRefuteFrom_of_rootFree q182
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q184 : RootFree 66521911357 (inpA 1909) 8 [] := prove_rootFreeS (target := 4630544401) (ngoal := 61891366956) (m60 := 0xfffffffffffffffffffff) (guard := 32) (binit := 31) (lanes := [(31625170973,9)]) (by decide +kernel) (bc s183 ball_nil) (by decide +kernel)
lemma s185 : SubRefuteFrom 66521911357 (inpA 1909) 8 := subRefuteFrom_of_rootFree q184
lemma t186 : SubRefuteFrom 66521911357 (inpA 1911) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s185
lemma t187 : SubRefuteFrom 61203521145 (inpA 1911) 7 := transportA [(33,34),(29,35),(27,33),(25,34),(24,30),(13,16),(7,10),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s103
lemma t188 : SubRefuteFrom 65431392000 (inpA 1911) 7 := transportA [(32,34),(26,28),(14,16),(8,10),(5,35),(4,32),(3,33),(2,34)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s22
lemma t189 : SubRefuteFrom 48318385005 (inpA 1911) 6 := transportA [(30,33),(29,35),(27,30),(26,32),(24,33),(12,15),(6,9),(5,17),(3,15),(2,14),(0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s26
lemma t190 : SubRefuteFrom 56908320117 (inpA 1911) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s154
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q191 : RootFree 66521915261 (inpA 1911) 10 [] := prove_rootFreeS (target := 4630547729) (ngoal := 61891367532) (m60 := 0xffffffffffffffffffffffffffffffffffff) (guard := 34905131040) (binit := 38177220704) (lanes := [(1023663997,10),(66521911357,9),(61203521145,8),(65431392000,8),(48318385005,7),(56908320117,7)]) (by decide +kernel) (bc t159 (bc t186 (bc t187 (bc t188 (bc t189 (bc t190 ball_nil)))))) (by decide +kernel)
lemma s192 : SubRefuteFrom 66521915261 (inpA 1911) 10 := subRefuteFrom_of_rootFree q191
lemma t193 : SubRefuteFrom 66521915261 (inpA 1919) 10 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q194 : RootFree 66537906045 (inpA 1919) 11 [] := prove_rootFreeS (target := 4634742033) (ngoal := 61903164012) (m60 := 0xffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 2080) (binit := 2080) (lanes := [(65514495869,11),(66521915261,11)]) (by decide +kernel) (bc t158 (bc t193 ball_nil)) (by decide +kernel)
lemma s195 : SubRefuteFrom 66537906045 (inpA 1919) 11 := subRefuteFrom_of_rootFree q194
lemma t196 : SubRefuteFrom 66537906045 (inpA 2047) 11 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s195
lemma t197 : SubRefuteFrom 1056698240 (inpA 1982) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s53
lemma t198 : SubRefuteFrom 63265549952 (inpA 1982) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s127
lemma t199 : SubRefuteFrom 67628687360 (inpA 1982) 8 := transportA [(30,31),(24,25),(22,23),(21,22),(20,21),(19,20),(13,19),(12,13),(5,23),(4,22),(3,21),(2,20),(0,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s185
lemma t200 : SubRefuteFrom 49404373888 (inpA 1982) 7 := transportA [(29,35),(27,33),(26,32),(25,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s46
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q201 : RootFree 56720621568 (inpA 1336) 4 [] := prove_rootFreeS (target := 4634705920) (ngoal := 52085915648) (m60 := 1048575) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s202 : SubRefuteFrom 56720621568 (inpA 1336) 4 := subRefuteFrom_of_rootFree q201
lemma t203 : SubRefuteFrom 56720621568 (inpA 1464) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s202
lemma t204 : SubRefuteFrom 54539059200 (inpA 1464) 3 := transportA [(17,35),(16,34),(13,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s62
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q205 : RootFree 58902183936 (inpA 1464) 6 [] := prove_rootFreeS (target := 4635230208) (ngoal := 54266953728) (m60 := 34359738367) (guard := 2080) (binit := 2209) (lanes := [(56720621568,5),(54539059200,4)]) (by decide +kernel) (bc t203 (bc t204 ball_nil)) (by decide +kernel)
lemma s206 : SubRefuteFrom 58902183936 (inpA 1464) 6 := subRefuteFrom_of_rootFree q205
lemma t207 : SubRefuteFrom 58902183936 (inpA 1466) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s206
lemma t208 : SubRefuteFrom 56720621568 (inpA 1338) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s202
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q209 : RootFree 56720624896 (inpA 1338) 5 [] := prove_rootFreeS (target := 4634709248) (ngoal := 52085915648) (m60 := 34359738367) (guard := 32) (binit := 32) (lanes := [(56720621568,5)]) (by decide +kernel) (bc t208 ball_nil) (by decide +kernel)
lemma s210 : SubRefuteFrom 56720624896 (inpA 1338) 5 := subRefuteFrom_of_rootFree q209
lemma t211 : SubRefuteFrom 56720624896 (inpA 1466) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q212 : RootFree 58902187392 (inpA 1466) 7 [] := prove_rootFreeS (target := 4635233664) (ngoal := 54266953728) (m60 := 0x7fffffffffffffff) (guard := 2080) (binit := 2144) (lanes := [(58902183936,7),(56720624896,6)]) (by decide +kernel) (bc t207 (bc t211 ball_nil)) (by decide +kernel)
lemma s213 : SubRefuteFrom 58902187392 (inpA 1466) 7 := subRefuteFrom_of_rootFree q212
lemma t214 : SubRefuteFrom 58902187392 (inpA 1982) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s213
lemma t215 : SubRefuteFrom 65431392000 (inpA 1982) 7 := transportA [(32,34),(26,28),(14,16),(8,10),(5,35),(4,32),(3,33),(2,34)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s22
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q216 : RootFree 67628691328 (inpA 1982) 10 [] := prove_rootFreeS (target := 4635266432) (ngoal := 62993424896) (m60 := 0x3fffffffffffffffffffffffffffffffffffff) (guard := 34905131040) (binit := 37086697568) (lanes := [(1056698240,10),(63265549952,9),(67628687360,9),(49404373888,8),(58902187392,8),(65431392000,8)]) (by decide +kernel) (bc t197 (bc t198 (bc t199 (bc t200 (bc t214 (bc t215 ball_nil)))))) (by decide +kernel)
lemma s217 : SubRefuteFrom 67628691328 (inpA 1982) 10 := subRefuteFrom_of_rootFree q216
lemma t218 : SubRefuteFrom 67628691328 (inpA 2046) 10 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s217
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q219 : RootFree 68719476672 (inpA 2046) 11 [] := prove_rootFreeS (target := 4635266432) (ngoal := 64084210240) (m60 := 0xffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(67628691328,11)]) (by decide +kernel) (bc t218 ball_nil) (by decide +kernel)
lemma s220 : SubRefuteFrom 68719476672 (inpA 2046) 11 := subRefuteFrom_of_rootFree q219
lemma t221 : SubRefuteFrom 68719476672 (inpA 2047) 11 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s220
lemma t222 : SubRefuteFrom 50478382063 (inpA 2047) 10 := transportA [(31,34),(19,22),(13,16),(7,10),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s157
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q223 : RootFree 58902183936 (inpA 1456) 7 [] := prove_rootFreeS (target := 4635230208) (ngoal := 54266953728) (m60 := 34359738367) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s224 : SubRefuteFrom 58902183936 (inpA 1456) 7 := subRefuteFrom_of_rootFree q223
lemma t225 : SubRefuteFrom 58902183936 (inpA 1458) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s224
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q226 : RootFree 58902187392 (inpA 1458) 8 [] := prove_rootFreeS (target := 4635233664) (ngoal := 54266953728) (m60 := 0x7fffffffffffffff) (guard := 32) (binit := 32) (lanes := [(58902183936,8)]) (by decide +kernel) (bc t225 ball_nil) (by decide +kernel)
lemma s227 : SubRefuteFrom 58902187392 (inpA 1458) 8 := subRefuteFrom_of_rootFree q226
lemma t228 : SubRefuteFrom 58902187392 (inpA 1523) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s227
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q229 : RootFree 59992968695 (inpA 1523) 10 [] := prove_rootFreeS (target := 4635233683) (ngoal := 55357735012) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 33) (lanes := [(58902187392,9)]) (by decide +kernel) (bc t228 ball_nil) (by decide +kernel)
lemma t230 : SubRefuteFrom 55629843699 (inpA 1531) 8 := transportA [(17,35),(16,34),(13,31),(12,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s71
lemma t231 : SubRefuteFrom 58902187392 (inpA 1530) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s213
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q232 : RootFree 59992968640 (inpA 1530) 8 [] := prove_rootFreeS (target := 4635233664) (ngoal := 55357734976) (m60 := 0x7ffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(58902187392,8)]) (by decide +kernel) (bc t231 ball_nil) (by decide +kernel)
lemma s233 : SubRefuteFrom 59992968640 (inpA 1530) 8 := subRefuteFrom_of_rootFree q232
lemma t234 : SubRefuteFrom 59992968640 (inpA 1531) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s233
lemma t235 : SubRefuteFrom 889195893 (inpA 1395) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s8
lemma t236 : SubRefuteFrom 39728449893 (inpA 1395) 5 := transportA [(29,35),(26,32),(24,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q237 : RootFree 57797512565 (inpA 1395) 7 [] := prove_rootFreeS (target := 4630514961) (ngoal := 53166997604) (m60 := 0xffffffffffffffff) (guard := 2080) (binit := 2144) (lanes := [(889195893,7),(39728449893,6)]) (by decide +kernel) (bc t235 (bc t236 ball_nil)) (by decide +kernel)
lemma s238 : SubRefuteFrom 57797512565 (inpA 1395) 7 := subRefuteFrom_of_rootFree q237
lemma t239 : SubRefuteFrom 57797512565 (inpA 1531) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s238
lemma t240 : SubRefuteFrom 58888031670 (inpA 1531) 7 := transportA [(5,23),(4,22),(2,20),(1,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s213
lemma t241 : SubRefuteFrom 58888028214 (inpA 1521) 6 := transportA [(5,23),(4,22),(2,20),(1,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s206
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q242 : RootFree 59978547255 (inpA 1521) 7 [] := prove_rootFreeS (target := 4630511635) (ngoal := 55348035620) (m60 := 0x3fffffffffffff) (guard := 32) (binit := 32) (lanes := [(58888028214,7)]) (by decide +kernel) (bc t241 ball_nil) (by decide +kernel)
lemma s243 : SubRefuteFrom 59978547255 (inpA 1521) 7 := subRefuteFrom_of_rootFree q242
lemma t244 : SubRefuteFrom 59978547255 (inpA 1531) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s243
lemma t245 : SubRefuteFrom 654313959 (inpA 1531) 6 := transportA [(32,34),(29,35),(26,34),(25,32),(24,30),(7,10),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s154
lemma t246 : SubRefuteFrom 41875933671 (inpA 1531) 6 := transportA [(31,34),(7,10),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s154
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q247 : RootFree 59992968695 (inpA 1531) 10 [16515072] := prove_rootFreeS (target := 4635233683) (ngoal := 55357735012) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (guard := 0x20820820820) (binit := 0x238e28a2861) (lanes := [(55629843699,9),(59992968640,9),(57797512565,8),(58888031670,8),(59978547255,8),(654313959,7),(41875933671,7)]) (by decide +kernel) (bc t230 (bc t234 (bc t239 (bc t240 (bc t244 (bc t245 (bc t246 ball_nil))))))) (by decide +kernel)
lemma q248 : RootFree 59992968695 (inpA 1531) 10 [] := rootFree_split 16515072 (by decide +kernel) q229 q247
lemma s249 : SubRefuteFrom 59992968695 (inpA 1531) 10 := subRefuteFrom_of_rootFree q248
lemma t250 : SubRefuteFrom 59992968695 (inpA 2047) 10 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s249
lemma t251 : SubRefuteFrom 67612438462 (inpA 2047) 10 := transportA [(5,23),(4,22),(3,21),(2,20),(1,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s217
lemma t252 : SubRefuteFrom 119275527 (inpA 1497) 5 := transportA [(27,28),(26,28),(24,27),(22,26),(21,25),(20,22),(19,24),(18,21),(16,25),(15,26),(13,24),(2,16),(1,15),(0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s84
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q253 : RootFree 391905303 (inpA 1497) 6 [] := prove_rootFreeS (target := 340262931) (ngoal := 51642372) (m60 := 34359738367) (guard := 32) (binit := 32) (lanes := [(119275527,6)]) (by decide +kernel) (bc t252 ball_nil) (by decide +kernel)
lemma s254 : SubRefuteFrom 391905303 (inpA 1497) 6 := subRefuteFrom_of_rootFree q253
lemma t255 : SubRefuteFrom 391905303 (inpA 1529) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s254
lemma t256 : SubRefuteFrom 119275527 (inpA 505) 5 := transportA [(27,28),(26,28),(24,27),(22,26),(21,25),(20,22),(19,24),(18,21),(16,25),(15,26),(13,24),(2,16),(1,15),(0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s84
lemma t257 : SubRefuteFrom 7518027783 (inpA 505) 5 := transportA [(31,32),(30,31),(28,30),(27,32),(25,31),(22,32),(21,31),(20,22),(19,30),(18,21),(16,31),(15,32),(13,30),(2,16),(1,15),(0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s84
lemma t258 : SubRefuteFrom 5452595205 (inpA 505) 3 := transportA [(30,33),(24,27),(14,15),(2,15),(0,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s176
lemma t259 : SubRefuteFrom 6543114246 (inpA 505) 3 := transportA [(31,33),(25,27),(14,15),(2,15),(1,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s176
lemma t260 : SubRefuteFrom 6544687104 (inpA 505) 3 := transportA [(31,33),(25,27),(19,20),(15,19),(14,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s176
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q261 : RootFree 7635468295 (inpA 505) 6 [] := prove_rootFreeS (target := 4362600451) (ngoal := 3272867844) (m60 := 34359738367) (guard := 545392672) (binit := 579479584) (lanes := [(119275527,6),(7518027783,6),(5452595205,4),(6543114246,4),(6544687104,4)]) (by decide +kernel) (bc t256 (bc t257 (bc t258 (bc t259 (bc t260 ball_nil))))) (by decide +kernel)
lemma s262 : SubRefuteFrom 7635468295 (inpA 505) 6 := subRefuteFrom_of_rootFree q261
lemma t263 : SubRefuteFrom 7635468295 (inpA 1529) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s262
lemma t264 : SubRefuteFrom 23991418902 (inpA 1465) 5 := transportA [(30,31),(24,25),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s161
lemma t265 : SubRefuteFrom 23997186048 (inpA 1465) 5 := transportA [(30,31),(24,25),(4,22),(2,20),(0,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s161
lemma t266 : SubRefuteFrom 102236166 (inpA 1433) 3 := transportA [(32,33),(27,33),(26,33),(25,33),(20,32),(19,27),(15,26),(14,25),(2,15),(1,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s176
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q267 : RootFree 374865942 (inpA 1433) 4 [] := prove_rootFreeS (target := 340262930) (ngoal := 34603012) (m60 := 262143) (guard := 32) (binit := 32) (lanes := [(102236166,4)]) (by decide +kernel) (bc t266 ball_nil) (by decide +kernel)
lemma s268 : SubRefuteFrom 374865942 (inpA 1433) 4 := subRefuteFrom_of_rootFree q267
lemma t269 : SubRefuteFrom 374865942 (inpA 1465) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s268
lemma t270 : SubRefuteFrom 6444023814 (inpA 1465) 3 := transportA [(32,33),(31,33),(27,32),(26,31),(20,27),(19,26),(15,32),(14,31),(2,15),(1,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s176
lemma t271 : SubRefuteFrom 21480079380 (inpA 1465) 3 := transportA [(33,34),(32,34),(27,34),(26,32),(22,27),(20,26),(15,32),(14,34),(4,15),(2,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s176
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q272 : RootFree 23997186070 (inpA 1465) 6 [] := prove_rootFreeS (target := 4635230226) (ngoal := 19361955844) (m60 := 34359738367) (guard := 545392672) (binit := 579475488) (lanes := [(23991418902,6),(23997186048,6),(374865942,5),(6444023814,4),(21480079380,4)]) (by decide +kernel) (bc t264 (bc t265 (bc t269 (bc t270 (bc t271 ball_nil))))) (by decide +kernel)
lemma s273 : SubRefuteFrom 23997186070 (inpA 1465) 6 := subRefuteFrom_of_rootFree q272
lemma t274 : SubRefuteFrom 23997186070 (inpA 1529) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s273
lemma t275 : SubRefuteFrom 25087967232 (inpA 1529) 6 := transportA [(31,33),(30,31),(25,27),(24,25),(19,20),(18,19),(4,22),(3,18),(2,20),(0,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s170
lemma t276 : SubRefuteFrom 7518027783 (inpA 1529) 5 := transportA [(31,32),(30,31),(28,30),(27,32),(25,31),(22,32),(21,31),(20,22),(19,30),(18,21),(16,31),(15,32),(13,30),(2,16),(1,15),(0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s84
lemma t277 : SubRefuteFrom 22554083349 (inpA 1529) 5 := transportA [(28,34),(27,32),(25,30),(22,34),(21,32),(20,21),(19,30),(18,19),(16,34),(15,32),(13,30),(4,16),(2,15),(0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s84
lemma t278 : SubRefuteFrom 22900899861 (inpA 1529) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s161
lemma t279 : SubRefuteFrom 23991418902 (inpA 1529) 5 := transportA [(30,31),(24,25),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s161
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q280 : RootFree 25087967255 (inpA 1529) 8 [] := prove_rootFreeS (target := 4635230227) (ngoal := 20452737028) (m60 := 0xffffffffffffffff) (guard := 0x820820820820) (binit := 0x8a28a2861861) (lanes := [(391905303,7),(7635468295,7),(23997186070,7),(25087967232,7),(7518027783,6),(22554083349,6),(22900899861,6),(23991418902,6)]) (by decide +kernel) (bc t255 (bc t263 (bc t274 (bc t275 (bc t276 (bc t277 (bc t278 (bc t279 ball_nil)))))))) (by decide +kernel)
lemma s281 : SubRefuteFrom 25087967255 (inpA 1529) 8 := subRefuteFrom_of_rootFree q280
lemma t282 : SubRefuteFrom 25087967255 (inpA 2045) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s281
lemma t283 : SubRefuteFrom 31625170973 (inpA 2045) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s183
lemma t284 : SubRefuteFrom 32723558400 (inpA 2045) 8 := transportA [(30,31),(24,25),(21,22),(20,21),(19,20),(13,19),(12,13),(4,22),(3,21),(2,20),(0,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s183
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q285 : RootFree 33814343711 (inpA 2045) 10 [] := prove_rootFreeS (target := 4635262995) (ngoal := 29179080716) (m60 := 0xffffffffffffffffffffffffffffffffffff) (guard := 133152) (binit := 137313) (lanes := [(25087967255,9),(31625170973,9),(32723558400,9)]) (by decide +kernel) (bc t282 (bc t283 (bc t284 ball_nil))) (by decide +kernel)
lemma s286 : SubRefuteFrom 33814343711 (inpA 2045) 10 := subRefuteFrom_of_rootFree q285
lemma t287 : SubRefuteFrom 33814343711 (inpA 2047) 10 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s286
abbrev L288 : List (ℕ × ℕ) := [(1073741823,12),(64356335355,12),(66537906045,12),(68719476672,12),(50478382063,11),(59992968695,11),(67612438462,11),(33814343711,11)]
abbrev I288 : List W := mkInpwA 68719476735 4635266451 L288 (inpA 2047)
abbrev f288 (k : ℕ) (s : St) : Bool := !noptF 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820 k s.ls s.pz s.ws
abbrev r288 : List St := (I288.sublists.filter (fun l => reqIn 68719476735 [] l && okRoot 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820 0x8a28a2861861 13 l)).map (fun l => ⟨0, Nat.sub 0x8a28a2861861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c288 : checkNodeS 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820 0x8a28a2861861 13 L288 = true := by decide +kernel
def o288_0k : List St := ((r288).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_0s_0 : ((o288_0k).take 2).all (f288 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_0s_1 : (((o288_0k).drop 2).take 2).all (f288 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_0s_2 : (((o288_0k).drop 4).take 5).all (f288 12) = true := by decide +kernel
def o288_0s_3k : List St := (((o288_0k).drop 9).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_0s_3s_0 : ((o288_0s_3k).take 12).all (f288 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_0s_3s_1 : ((o288_0s_3k).drop 12).all (f288 11) = true := by decide +kernel
lemma o288_0s_3s : (o288_0s_3k).all (f288 11) = true := all_first (o288_0s_3k) (f288 11) 12 o288_0s_3s_0 o288_0s_3s_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_0s_3 : (((o288_0k).drop 9).take 1).all (f288 12) = true := expand_refute 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820 9 (((o288_0k).drop 9).take 1) (by decide +kernel) o288_0s_3s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_0s_4 : (((o288_0k).drop 10).take 4).all (f288 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_0s_5 : ((o288_0k).drop 14).all (f288 12) = true := by decide +kernel
lemma o288_0s : (o288_0k).all (f288 12) = true := all_first (o288_0k) (f288 12) 2 o288_0s_0 (all_next (o288_0k) (f288 12) 2 2 o288_0s_1 (all_next (o288_0k) (f288 12) 4 5 o288_0s_2 (all_next (o288_0k) (f288 12) 9 1 o288_0s_3 (all_next (o288_0k) (f288 12) 10 4 o288_0s_4 o288_0s_5))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_0 : ((r288).take 1).all (f288 13) = true := expand_refute 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820 10 ((r288).take 1) (by decide +kernel) o288_0s
def o288_1k : List St := (((r288).drop 1).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_1s_0 : ((o288_1k).take 1).all (f288 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_1s_1 : (((o288_1k).drop 1).take 3).all (f288 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_1s_2 : (((o288_1k).drop 4).take 3).all (f288 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_1s_3 : (((o288_1k).drop 7).take 2).all (f288 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_1s_4 : (((o288_1k).drop 9).take 4).all (f288 12) = true := by decide +kernel
def o288_1s_5k : List St := (((o288_1k).drop 13).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_1s_5s_0 : ((o288_1s_5k).take 7).all (f288 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_1s_5s_1 : (((o288_1s_5k).drop 7).take 5).all (f288 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_1s_5s_2 : ((o288_1s_5k).drop 12).all (f288 11) = true := by decide +kernel
lemma o288_1s_5s : (o288_1s_5k).all (f288 11) = true := all_first (o288_1s_5k) (f288 11) 7 o288_1s_5s_0 (all_next (o288_1s_5k) (f288 11) 7 5 o288_1s_5s_1 o288_1s_5s_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_1s_5 : (((o288_1k).drop 13).take 1).all (f288 12) = true := expand_refute 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820 9 (((o288_1k).drop 13).take 1) (by decide +kernel) o288_1s_5s
def o288_1s_6k : List St := (((o288_1k).drop 14).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_1s_6s_0 : ((o288_1s_6k).take 14).all (f288 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_1s_6s_1 : ((o288_1s_6k).drop 14).all (f288 11) = true := by decide +kernel
lemma o288_1s_6s : (o288_1s_6k).all (f288 11) = true := all_first (o288_1s_6k) (f288 11) 14 o288_1s_6s_0 o288_1s_6s_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_1s_6 : (((o288_1k).drop 14).take 1).all (f288 12) = true := expand_refute 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820 9 (((o288_1k).drop 14).take 1) (by decide +kernel) o288_1s_6s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_1s_7 : (((o288_1k).drop 15).take 1).all (f288 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_1s_8 : (((o288_1k).drop 16).take 2).all (f288 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_1s_9 : (((o288_1k).drop 18).take 5).all (f288 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_1s_10 : ((o288_1k).drop 23).all (f288 12) = true := by decide +kernel
lemma o288_1s : (o288_1k).all (f288 12) = true := all_first (o288_1k) (f288 12) 1 o288_1s_0 (all_next (o288_1k) (f288 12) 1 3 o288_1s_1 (all_next (o288_1k) (f288 12) 4 3 o288_1s_2 (all_next (o288_1k) (f288 12) 7 2 o288_1s_3 (all_next (o288_1k) (f288 12) 9 4 o288_1s_4 (all_next (o288_1k) (f288 12) 13 1 o288_1s_5 (all_next (o288_1k) (f288 12) 14 1 o288_1s_6 (all_next (o288_1k) (f288 12) 15 1 o288_1s_7 (all_next (o288_1k) (f288 12) 16 2 o288_1s_8 (all_next (o288_1k) (f288 12) 18 5 o288_1s_9 o288_1s_10)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_1 : (((r288).drop 1).take 1).all (f288 13) = true := expand_refute 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820 10 (((r288).drop 1).take 1) (by decide +kernel) o288_1s
def o288_2k : List St := (((r288).drop 2).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_2s_0 : ((o288_2k).take 1).all (f288 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_2s_1 : (((o288_2k).drop 1).take 2).all (f288 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_2s_2 : (((o288_2k).drop 3).take 1).all (f288 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_2s_3 : (((o288_2k).drop 4).take 2).all (f288 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_2s_4 : (((o288_2k).drop 6).take 2).all (f288 12) = true := by decide +kernel
def o288_2s_5k : List St := (((o288_2k).drop 8).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_2s_5s_0 : ((o288_2s_5k).take 9).all (f288 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_2s_5s_1 : ((o288_2s_5k).drop 9).all (f288 11) = true := by decide +kernel
lemma o288_2s_5s : (o288_2s_5k).all (f288 11) = true := all_first (o288_2s_5k) (f288 11) 9 o288_2s_5s_0 o288_2s_5s_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_2s_5 : (((o288_2k).drop 8).take 1).all (f288 12) = true := expand_refute 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820 9 (((o288_2k).drop 8).take 1) (by decide +kernel) o288_2s_5s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_2s_6 : (((o288_2k).drop 9).take 2).all (f288 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_2s_7 : (((o288_2k).drop 11).take 2).all (f288 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_2s_8 : (((o288_2k).drop 13).take 1).all (f288 12) = true := by decide +kernel
def o288_2s_9k : List St := (((o288_2k).drop 14).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_2s_9s_0 : ((o288_2s_9k).take 21).all (f288 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_2s_9s_1 : ((o288_2s_9k).drop 21).all (f288 11) = true := by decide +kernel
lemma o288_2s_9s : (o288_2s_9k).all (f288 11) = true := all_first (o288_2s_9k) (f288 11) 21 o288_2s_9s_0 o288_2s_9s_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_2s_9 : (((o288_2k).drop 14).take 1).all (f288 12) = true := expand_refute 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820 9 (((o288_2k).drop 14).take 1) (by decide +kernel) o288_2s_9s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_2s_10 : (((o288_2k).drop 15).take 1).all (f288 12) = true := by decide +kernel
def o288_2s_11k : List St := (((o288_2k).drop 16).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_2s_11s_0 : ((o288_2s_11k).take 12).all (f288 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_2s_11s_1 : ((o288_2s_11k).drop 12).all (f288 11) = true := by decide +kernel
lemma o288_2s_11s : (o288_2s_11k).all (f288 11) = true := all_first (o288_2s_11k) (f288 11) 12 o288_2s_11s_0 o288_2s_11s_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_2s_11 : (((o288_2k).drop 16).take 1).all (f288 12) = true := expand_refute 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820 9 (((o288_2k).drop 16).take 1) (by decide +kernel) o288_2s_11s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_2s_12 : (((o288_2k).drop 17).take 1).all (f288 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_2s_13 : (((o288_2k).drop 18).take 2).all (f288 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_2s_14 : (((o288_2k).drop 20).take 2).all (f288 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_2s_15 : (((o288_2k).drop 22).take 2).all (f288 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_2s_16 : ((o288_2k).drop 24).all (f288 12) = true := by decide +kernel
lemma o288_2s : (o288_2k).all (f288 12) = true := all_first (o288_2k) (f288 12) 1 o288_2s_0 (all_next (o288_2k) (f288 12) 1 2 o288_2s_1 (all_next (o288_2k) (f288 12) 3 1 o288_2s_2 (all_next (o288_2k) (f288 12) 4 2 o288_2s_3 (all_next (o288_2k) (f288 12) 6 2 o288_2s_4 (all_next (o288_2k) (f288 12) 8 1 o288_2s_5 (all_next (o288_2k) (f288 12) 9 2 o288_2s_6 (all_next (o288_2k) (f288 12) 11 2 o288_2s_7 (all_next (o288_2k) (f288 12) 13 1 o288_2s_8 (all_next (o288_2k) (f288 12) 14 1 o288_2s_9 (all_next (o288_2k) (f288 12) 15 1 o288_2s_10 (all_next (o288_2k) (f288 12) 16 1 o288_2s_11 (all_next (o288_2k) (f288 12) 17 1 o288_2s_12 (all_next (o288_2k) (f288 12) 18 2 o288_2s_13 (all_next (o288_2k) (f288 12) 20 2 o288_2s_14 (all_next (o288_2k) (f288 12) 22 2 o288_2s_15 o288_2s_16)))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_2 : (((r288).drop 2).take 1).all (f288 13) = true := expand_refute 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820 10 (((r288).drop 2).take 1) (by decide +kernel) o288_2s
def o288_3k : List St := (((r288).drop 3).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820 12)
def o288_3s_0k : List St := ((o288_3k).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_3s_0s_0 : ((o288_3s_0k).take 18).all (f288 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_3s_0s_1 : ((o288_3s_0k).drop 18).all (f288 11) = true := by decide +kernel
lemma o288_3s_0s : (o288_3s_0k).all (f288 11) = true := all_first (o288_3s_0k) (f288 11) 18 o288_3s_0s_0 o288_3s_0s_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_3s_0 : ((o288_3k).take 1).all (f288 12) = true := expand_refute 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820 9 ((o288_3k).take 1) (by decide +kernel) o288_3s_0s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_3s_1 : (((o288_3k).drop 1).take 1).all (f288 12) = true := by decide +kernel
def o288_3s_2k : List St := (((o288_3k).drop 2).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_3s_2s_0 : ((o288_3s_2k).take 16).all (f288 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_3s_2s_1 : ((o288_3s_2k).drop 16).all (f288 11) = true := by decide +kernel
lemma o288_3s_2s : (o288_3s_2k).all (f288 11) = true := all_first (o288_3s_2k) (f288 11) 16 o288_3s_2s_0 o288_3s_2s_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_3s_2 : (((o288_3k).drop 2).take 1).all (f288 12) = true := expand_refute 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820 9 (((o288_3k).drop 2).take 1) (by decide +kernel) o288_3s_2s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_3s_3 : (((o288_3k).drop 3).take 2).all (f288 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_3s_4 : (((o288_3k).drop 5).take 5).all (f288 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_3s_5 : (((o288_3k).drop 10).take 1).all (f288 12) = true := by decide +kernel
def o288_3s_6k : List St := (((o288_3k).drop 11).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_3s_6s_0 : ((o288_3s_6k).take 20).all (f288 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_3s_6s_1 : ((o288_3s_6k).drop 20).all (f288 11) = true := by decide +kernel
lemma o288_3s_6s : (o288_3s_6k).all (f288 11) = true := all_first (o288_3s_6k) (f288 11) 20 o288_3s_6s_0 o288_3s_6s_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_3s_6 : (((o288_3k).drop 11).take 1).all (f288 12) = true := expand_refute 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820 9 (((o288_3k).drop 11).take 1) (by decide +kernel) o288_3s_6s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_3s_7 : (((o288_3k).drop 12).take 1).all (f288 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_3s_8 : ((o288_3k).drop 13).all (f288 12) = true := by decide +kernel
lemma o288_3s : (o288_3k).all (f288 12) = true := all_first (o288_3k) (f288 12) 1 o288_3s_0 (all_next (o288_3k) (f288 12) 1 1 o288_3s_1 (all_next (o288_3k) (f288 12) 2 1 o288_3s_2 (all_next (o288_3k) (f288 12) 3 2 o288_3s_3 (all_next (o288_3k) (f288 12) 5 5 o288_3s_4 (all_next (o288_3k) (f288 12) 10 1 o288_3s_5 (all_next (o288_3k) (f288 12) 11 1 o288_3s_6 (all_next (o288_3k) (f288 12) 12 1 o288_3s_7 o288_3s_8)))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_3 : (((r288).drop 3).take 1).all (f288 13) = true := expand_refute 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820 10 (((r288).drop 3).take 1) (by decide +kernel) o288_3s
def o288_4k : List St := (((r288).drop 4).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_4s_0 : ((o288_4k).take 5).all (f288 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_4s_1 : ((o288_4k).drop 5).all (f288 12) = true := by decide +kernel
lemma o288_4s : (o288_4k).all (f288 12) = true := all_first (o288_4k) (f288 12) 5 o288_4s_0 o288_4s_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_4 : (((r288).drop 4).take 1).all (f288 13) = true := expand_refute 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820 10 (((r288).drop 4).take 1) (by decide +kernel) o288_4s
def o288_5k : List St := (((r288).drop 5).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_5s_0 : ((o288_5k).take 5).all (f288 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_5s_1 : (((o288_5k).drop 5).take 4).all (f288 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_5s_2 : (((o288_5k).drop 9).take 4).all (f288 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_5s_3 : ((o288_5k).drop 13).all (f288 12) = true := by decide +kernel
lemma o288_5s : (o288_5k).all (f288 12) = true := all_first (o288_5k) (f288 12) 5 o288_5s_0 (all_next (o288_5k) (f288 12) 5 4 o288_5s_1 (all_next (o288_5k) (f288 12) 9 4 o288_5s_2 o288_5s_3))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_5 : (((r288).drop 5).take 1).all (f288 13) = true := expand_refute 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820 10 (((r288).drop 5).take 1) (by decide +kernel) o288_5s
def o288_6k : List St := ((r288).drop 6).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_6s_0 : ((o288_6k).take 13).all (f288 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_6s_1 : (((o288_6k).drop 13).take 7).all (f288 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_6s_2 : ((o288_6k).drop 20).all (f288 12) = true := by decide +kernel
lemma o288_6s : (o288_6k).all (f288 12) = true := all_first (o288_6k) (f288 12) 13 o288_6s_0 (all_next (o288_6k) (f288 12) 13 7 o288_6s_1 o288_6s_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_6 : ((r288).drop 6).all (f288 13) = true := expand_refute 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820 10 ((r288).drop 6) (by decide +kernel) o288_6s
lemma o288 : (r288).all (f288 13) = true := all_first (r288) (f288 13) 1 o288_0 (all_next (r288) (f288 13) 1 1 o288_1 (all_next (r288) (f288 13) 2 1 o288_2 (all_next (r288) (f288 13) 3 1 o288_3 (all_next (r288) (f288 13) 4 1 o288_4 (all_next (r288) (f288 13) 5 1 o288_5 o288_6)))))
lemma q288 : RootFree 68719476735 (inpA 2047) 13 [] := prove_rootFreeS c288 (bc t60 (bc t138 (bc t196 (bc t221 (bc t222 (bc t250 (bc t251 (bc t287 ball_nil)))))))) o288
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q289 : RootFree 102236160 (inpA 264) 3 [] := prove_rootFreeS (target := 67633152) (ngoal := 34603008) (m60 := 15) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s290 : SubRefuteFrom 102236160 (inpA 264) 3 := subRefuteFrom_of_rootFree q289
lemma t291 : SubRefuteFrom 102236160 (inpA 780) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s290
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q292 : RootFree 238608384 (inpA 780) 7 [] := prove_rootFreeS (target := 67665920) (ngoal := 170942464) (m60 := 262143) (guard := 32) (binit := 35) (lanes := [(102236160,4)]) (by decide +kernel) (bc t291 ball_nil) (by decide +kernel)
lemma s293 : SubRefuteFrom 238608384 (inpA 780) 7 := subRefuteFrom_of_rootFree q292
lemma t294 : SubRefuteFrom 238608384 (inpA 2828) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s293
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q295 : RootFree 783998976 (inpA 2828) 8 [] := prove_rootFreeS (target := 67665920) (ngoal := 716333056) (m60 := 134217727) (guard := 32) (binit := 32) (lanes := [(238608384,8)]) (by decide +kernel) (bc t294 ball_nil) (by decide +kernel)
lemma s296 : SubRefuteFrom 783998976 (inpA 2828) 8 := subRefuteFrom_of_rootFree q295
lemma t297 : SubRefuteFrom 783998976 (inpA 3886) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s296
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q298 : RootFree 67628691328 (inpA 3886) 11 [] := prove_rootFreeS (target := 4635266432) (ngoal := 62993424896) (m60 := 0x3fffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 34) (lanes := [(783998976,9)]) (by decide +kernel) (bc t297 ball_nil) (by decide +kernel)
lemma t299 : SubRefuteFrom 49404370944 (inpA 3870) 8 := transportA [(29,35),(27,33),(26,32),(25,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s296
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q300 : RootFree 67628691328 (inpA 3870) 11 [1056964608] := prove_rootFreeS (target := 4635266432) (ngoal := 62993424896) (m60 := 0x3fffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 34) (lanes := [(49404370944,9)]) (by decide +kernel) (bc t299 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q301 : RootFree 238551040 (inpA 784) 4 [] := prove_rootFreeS (target := 67633152) (ngoal := 170917888) (m60 := 255) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s302 : SubRefuteFrom 238551040 (inpA 784) 4 := subRefuteFrom_of_rootFree q301
lemma t303 : SubRefuteFrom 238551040 (inpA 2834) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s302
lemma t304 : SubRefuteFrom 647495680 (inpA 2834) 4 := transportA [(27,29),(21,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s302
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q305 : RootFree 11012736 (inpA 2562) 3 [] := prove_rootFreeS (target := 526464) (ngoal := 10486272) (m60 := 511) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s306 : SubRefuteFrom 11012736 (inpA 2562) 3 := subRefuteFrom_of_rootFree q305
lemma t307 : SubRefuteFrom 11012736 (inpA 2834) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s306
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q308 : RootFree 783813504 (inpA 2834) 7 [] := prove_rootFreeS (target := 67635584) (ngoal := 716177920) (m60 := 34359738367) (guard := 133152) (binit := 145570) (lanes := [(238551040,5),(647495680,5),(11012736,4)]) (by decide +kernel) (bc t303 (bc t304 (bc t307 ball_nil))) (by decide +kernel)
lemma s309 : SubRefuteFrom 783813504 (inpA 2834) 7 := subRefuteFrom_of_rootFree q308
lemma t310 : SubRefuteFrom 783813504 (inpA 3858) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s309
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q311 : RootFree 1056444288 (inpA 3858) 8 [] := prove_rootFreeS (target := 340266368) (ngoal := 716177920) (m60 := 0xffffffffffffff) (guard := 32) (binit := 32) (lanes := [(783813504,8)]) (by decide +kernel) (bc t310 ball_nil) (by decide +kernel)
lemma s312 : SubRefuteFrom 1056444288 (inpA 3858) 8 := subRefuteFrom_of_rootFree q311
lemma t313 : SubRefuteFrom 1056444288 (inpA 3890) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s312
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q314 : RootFree 374865920 (inpA 1296) 4 [] := prove_rootFreeS (target := 340262912) (ngoal := 34603008) (m60 := 255) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s315 : SubRefuteFrom 374865920 (inpA 1296) 4 := subRefuteFrom_of_rootFree q314
lemma t316 : SubRefuteFrom 374865920 (inpA 1328) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s315
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q317 : RootFree 6544687104 (inpA 304) 4 [] := prove_rootFreeS (target := 4362600448) (ngoal := 2182086656) (m60 := 511) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s318 : SubRefuteFrom 6544687104 (inpA 304) 4 := subRefuteFrom_of_rootFree q317
lemma t319 : SubRefuteFrom 6544687104 (inpA 1328) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s318
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q320 : RootFree 23997186048 (inpA 1328) 6 [] := prove_rootFreeS (target := 4635230208) (ngoal := 19361955840) (m60 := 1048575) (guard := 2080) (binit := 2145) (lanes := [(374865920,5),(6544687104,5)]) (by decide +kernel) (bc t316 (bc t319 ball_nil)) (by decide +kernel)
lemma s321 : SubRefuteFrom 23997186048 (inpA 1328) 6 := subRefuteFrom_of_rootFree q320
lemma t322 : SubRefuteFrom 23997186048 (inpA 1840) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s321
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q323 : RootFree 32723435520 (inpA 1840) 7 [] := prove_rootFreeS (target := 4635230208) (ngoal := 28088205312) (m60 := 34359738367) (guard := 32) (binit := 32) (lanes := [(23997186048,7)]) (by decide +kernel) (bc t322 ball_nil) (by decide +kernel)
lemma s324 : SubRefuteFrom 32723435520 (inpA 1840) 7 := subRefuteFrom_of_rootFree q323
lemma t325 : SubRefuteFrom 32723435520 (inpA 3890) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s324
lemma t326 : SubRefuteFrom 49404185472 (inpA 3890) 7 := transportA [(29,35),(27,33),(26,32),(25,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s309
lemma t327 : SubRefuteFrom 58902183936 (inpA 3890) 7 := transportA [(33,35),(27,29),(21,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s324
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q328 : RootFree 15036056448 (inpA 802) 5 [] := prove_rootFreeS (target := 4295491968) (ngoal := 10740564480) (m60 := 1048575) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s329 : SubRefuteFrom 15036056448 (inpA 802) 5 := subRefuteFrom_of_rootFree q328
lemma t330 : SubRefuteFrom 15036056448 (inpA 3890) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s329
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q331 : RootFree 920125440 (inpA 3344) 5 [] := prove_rootFreeS (target := 340262912) (ngoal := 579862528) (m60 := 65535) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s332 : SubRefuteFrom 920125440 (inpA 3344) 5 := subRefuteFrom_of_rootFree q331
lemma t333 : SubRefuteFrom 920125440 (inpA 3890) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s332
lemma t334 : SubRefuteFrom 40812150784 (inpA 2848) 4 := transportA [(27,35),(26,32),(25,31),(21,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s302
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q335 : RootFree 49404182528 (inpA 2848) 5 [] := prove_rootFreeS (target := 4295491584) (ngoal := 45108690944) (m60 := 4095) (guard := 32) (binit := 32) (lanes := [(40812150784,5)]) (by decide +kernel) (bc t334 ball_nil) (by decide +kernel)
lemma s336 : SubRefuteFrom 49404182528 (inpA 2848) 5 := subRefuteFrom_of_rootFree q335
lemma t337 : SubRefuteFrom 49404182528 (inpA 3890) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s336
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q338 : RootFree 67628437376 (inpA 3890) 10 [] := prove_rootFreeS (target := 4635233664) (ngoal := 62993203712) (m60 := 0x7ffffffffffffffffffffffff) (guard := 0x20820820820) (binit := 0x249248a28a1) (lanes := [(1056444288,9),(32723435520,8),(49404185472,8),(58902183936,8),(15036056448,6),(920125440,6),(49404182528,6)]) (by decide +kernel) (bc t313 (bc t325 (bc t326 (bc t327 (bc t330 (bc t333 (bc t337 ball_nil))))))) (by decide +kernel)
lemma s339 : SubRefuteFrom 67628437376 (inpA 3890) 10 := subRefuteFrom_of_rootFree q338
lemma t340 : SubRefuteFrom 67628437376 (inpA 3894) 10 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s339
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q341 : RootFree 67628691328 (inpA 3894) 11 [67645734912, 1056964608] := prove_rootFreeS (target := 4635266432) (ngoal := 62993424896) (m60 := 0x3fffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(67628437376,11)]) (by decide +kernel) (bc t340 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q342 : RootFree 2663040 (inpA 524) 3 [] := prove_rootFreeS (target := 557184) (ngoal := 2105856) (m60 := 511) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s343 : SubRefuteFrom 2663040 (inpA 524) 3 := subRefuteFrom_of_rootFree q342
lemma t344 : SubRefuteFrom 2663040 (inpA 780) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s343
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q345 : RootFree 3728256 (inpA 780) 5 [] := prove_rootFreeS (target := 557440) (ngoal := 3170816) (m60 := 1048575) (guard := 32) (binit := 33) (lanes := [(2663040,4)]) (by decide +kernel) (bc t344 ball_nil) (by decide +kernel)
lemma s346 : SubRefuteFrom 3728256 (inpA 780) 5 := subRefuteFrom_of_rootFree q345
lemma t347 : SubRefuteFrom 3728256 (inpA 796) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s346
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q348 : RootFree 102236544 (inpA 280) 4 [] := prove_rootFreeS (target := 67633536) (ngoal := 34603008) (m60 := 255) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s349 : SubRefuteFrom 102236544 (inpA 280) 4 := subRefuteFrom_of_rootFree q348
lemma t350 : SubRefuteFrom 102236544 (inpA 792) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s349
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q351 : RootFree 238551936 (inpA 792) 5 [] := prove_rootFreeS (target := 67633536) (ngoal := 170918400) (m60 := 1048575) (guard := 32) (binit := 32) (lanes := [(102236544,5)]) (by decide +kernel) (bc t350 ball_nil) (by decide +kernel)
lemma s352 : SubRefuteFrom 238551936 (inpA 792) 5 := subRefuteFrom_of_rootFree q351
lemma t353 : SubRefuteFrom 238551936 (inpA 796) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s352
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q354 : RootFree 102261120 (inpA 284) 5 [] := prove_rootFreeS (target := 67633536) (ngoal := 34627584) (m60 := 65535) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s355 : SubRefuteFrom 102261120 (inpA 284) 5 := subRefuteFrom_of_rootFree q354
lemma t356 : SubRefuteFrom 102261120 (inpA 796) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s355
lemma t357 : SubRefuteFrom 167813760 (inpA 796) 4 := transportA [(21,25),(20,21),(15,26),(13,21),(9,20),(7,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s302
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q358 : RootFree 238609280 (inpA 796) 7 [] := prove_rootFreeS (target := 67666304) (ngoal := 170942976) (m60 := 34359738367) (guard := 8521760) (binit := 9050209) (lanes := [(3728256,6),(238551936,6),(102261120,6),(167813760,5)]) (by decide +kernel) (bc t347 (bc t353 (bc t356 (bc t357 ball_nil)))) (by decide +kernel)
lemma s359 : SubRefuteFrom 238609280 (inpA 796) 7 := subRefuteFrom_of_rootFree q358
lemma t360 : SubRefuteFrom 238609280 (inpA 1820) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s359
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q361 : RootFree 511305600 (inpA 1820) 8 [] := prove_rootFreeS (target := 340297088) (ngoal := 171008512) (m60 := 0xffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(238609280,8)]) (by decide +kernel) (bc t360 ball_nil) (by decide +kernel)
lemma s362 : SubRefuteFrom 511305600 (inpA 1820) 8 := subRefuteFrom_of_rootFree q361
lemma t363 : SubRefuteFrom 511305600 (inpA 1852) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s362
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q364 : RootFree 369190272 (inpA 1300) 4 [] := prove_rootFreeS (target := 335545728) (ngoal := 33644544) (m60 := 1048575) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s365 : SubRefuteFrom 369190272 (inpA 1300) 4 := subRefuteFrom_of_rootFree q364
lemma t366 : SubRefuteFrom 369190272 (inpA 1332) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s365
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q367 : RootFree 23991420288 (inpA 1328) 4 [] := prove_rootFreeS (target := 4630513024) (ngoal := 19360907264) (m60 := 262143) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s368 : SubRefuteFrom 23991420288 (inpA 1328) 4 := subRefuteFrom_of_rootFree q367
lemma t369 : SubRefuteFrom 23991420288 (inpA 1332) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s368
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q370 : RootFree 19629417600 (inpA 1076) 4 [] := prove_rootFreeS (target := 268436608) (ngoal := 19360980992) (m60 := 32767) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s371 : SubRefuteFrom 19629417600 (inpA 1076) 4 := subRefuteFrom_of_rootFree q370
lemma t372 : SubRefuteFrom 19629417600 (inpA 1332) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s371
lemma t373 : SubRefuteFrom 6442475904 (inpA 1332) 3 := transportA [(31,32),(23,31),(21,32),(14,19),(13,32),(11,32),(9,14),(8,9),(7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s306
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q374 : RootFree 23991510400 (inpA 1332) 6 [] := prove_rootFreeS (target := 4630513024) (ngoal := 19360997376) (m60 := 68719476735) (guard := 8521760) (binit := 9050209) (lanes := [(369190272,5),(23991420288,5),(19629417600,5),(6442475904,4)]) (by decide +kernel) (bc t366 (bc t369 (bc t372 (bc t373 ball_nil)))) (by decide +kernel)
lemma s375 : SubRefuteFrom 23991510400 (inpA 1332) 6 := subRefuteFrom_of_rootFree q374
lemma t376 : SubRefuteFrom 23991510400 (inpA 1844) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s375
lemma t377 : SubRefuteFrom 167813760 (inpA 1844) 4 := transportA [(21,25),(20,21),(15,26),(13,21),(9,20),(7,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s302
lemma t378 : SubRefuteFrom 10737459840 (inpA 1844) 4 := transportA [(27,33),(26,31),(25,31),(21,31),(20,21),(15,25),(13,21),(9,20),(7,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s302
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q379 : RootFree 32715696000 (inpA 1844) 8 [] := prove_rootFreeS (target := 4630545792) (ngoal := 28085150208) (m60 := 0x7fffffffffffffff) (guard := 133152) (binit := 145633) (lanes := [(23991510400,7),(167813760,5),(10737459840,5)]) (by decide +kernel) (bc t376 (bc t377 (bc t378 ball_nil))) (by decide +kernel)
lemma s380 : SubRefuteFrom 32715696000 (inpA 1844) 8 := subRefuteFrom_of_rootFree q379
lemma t381 : SubRefuteFrom 32715696000 (inpA 1852) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s380
lemma t382 : SubRefuteFrom 102236544 (inpA 1304) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s349
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q383 : RootFree 374867328 (inpA 1304) 5 [] := prove_rootFreeS (target := 340264320) (ngoal := 34603008) (m60 := 16383) (guard := 32) (binit := 32) (lanes := [(102236544,5)]) (by decide +kernel) (bc t382 ball_nil) (by decide +kernel)
lemma s384 : SubRefuteFrom 374867328 (inpA 1304) 5 := subRefuteFrom_of_rootFree q383
lemma t385 : SubRefuteFrom 374867328 (inpA 1336) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s384
lemma t386 : SubRefuteFrom 6444024192 (inpA 1336) 4 := transportA [(26,32),(25,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s349
lemma t387 : SubRefuteFrom 19629343872 (inpA 1336) 3 := transportA [(28,34),(25,28),(23,25),(21,31),(19,34),(11,28),(10,34),(9,34),(7,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s306
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q388 : RootFree 23997187456 (inpA 1336) 7 [] := prove_rootFreeS (target := 4635231616) (ngoal := 19361955840) (m60 := 4294967295) (guard := 133152) (binit := 145569) (lanes := [(374867328,6),(6444024192,5),(19629343872,4)]) (by decide +kernel) (bc t385 (bc t386 (bc t387 ball_nil))) (by decide +kernel)
lemma s389 : SubRefuteFrom 23997187456 (inpA 1336) 7 := subRefuteFrom_of_rootFree q388
lemma t390 : SubRefuteFrom 23997187456 (inpA 1848) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s389
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q391 : RootFree 32723437440 (inpA 1848) 8 [] := prove_rootFreeS (target := 4635231616) (ngoal := 28088205824) (m60 := 0xffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(23997187456,8)]) (by decide +kernel) (bc t390 ball_nil) (by decide +kernel)
lemma s392 : SubRefuteFrom 32723437440 (inpA 1848) 8 := subRefuteFrom_of_rootFree q391
lemma t393 : SubRefuteFrom 32723437440 (inpA 1852) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s392
lemma t394 : SubRefuteFrom 23997187456 (inpA 1340) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s389
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q395 : RootFree 23997277568 (inpA 1340) 8 [] := prove_rootFreeS (target := 4635231616) (ngoal := 19362045952) (m60 := 0xffffffffffffff) (guard := 32) (binit := 32) (lanes := [(23997187456,8)]) (by decide +kernel) (bc t394 ball_nil) (by decide +kernel)
lemma s396 : SubRefuteFrom 23997277568 (inpA 1340) 8 := subRefuteFrom_of_rootFree q395
lemma t397 : SubRefuteFrom 23997277568 (inpA 1852) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s396
lemma t398 : SubRefuteFrom 15036113792 (inpA 1852) 7 := transportA [(27,33),(26,32),(25,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s359
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q399 : RootFree 436315776 (inpA 1556) 5 [] := prove_rootFreeS (target := 268469376) (ngoal := 167846400) (m60 := 1048575) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s400 : SubRefuteFrom 436315776 (inpA 1556) 5 := subRefuteFrom_of_rootFree q399
lemma t401 : SubRefuteFrom 436315776 (inpA 1852) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s400
lemma t402 : SubRefuteFrom 102261120 (inpA 1852) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s355
lemma t403 : SubRefuteFrom 10905232000 (inpA 1852) 5 := transportA [(33,35),(31,32),(27,35),(25,32),(23,31),(21,25),(20,21),(15,23),(13,21),(9,20),(7,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s336
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q404 : RootFree 32723560320 (inpA 1852) 10 [] := prove_rootFreeS (target := 4635264384) (ngoal := 28088295936) (m60 := 0x7ffffffffffffffffffffffff) (guard := 0x820820820820) (binit := 0x924922861861) (lanes := [(511305600,9),(32715696000,9),(32723437440,9),(23997277568,9),(15036113792,8),(436315776,6),(102261120,6),(10905232000,6)]) (by decide +kernel) (bc t363 (bc t381 (bc t393 (bc t397 (bc t398 (bc t401 (bc t402 (bc t403 ball_nil)))))))) (by decide +kernel)
lemma s405 : SubRefuteFrom 32723560320 (inpA 1852) 10 := subRefuteFrom_of_rootFree q404
lemma t406 : SubRefuteFrom 32723560320 (inpA 3900) 10 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s405
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q407 : RootFree 67628691328 (inpA 3900) 11 [16515072, 67645734912, 1056964608] := prove_rootFreeS (target := 4635266432) (ngoal := 62993424896) (m60 := 0x3fffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(32723560320,11)]) (by decide +kernel) (bc t406 ball_nil) (by decide +kernel)
lemma t408 : SubRefuteFrom 15036055552 (inpA 828) 4 := transportA [(31,33),(19,21),(17,31),(15,32),(12,33),(11,19),(9,20),(6,21)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q409 : RootFree 6544687104 (inpA 312) 3 [] := prove_rootFreeS (target := 4362600448) (ngoal := 2182086656) (m60 := 511) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s410 : SubRefuteFrom 6544687104 (inpA 312) 3 := subRefuteFrom_of_rootFree q409
lemma t411 : SubRefuteFrom 6544687104 (inpA 828) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s410
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q412 : RootFree 15270993920 (inpA 828) 6 [] := prove_rootFreeS (target := 4362633216) (ngoal := 10908360704) (m60 := 4294967295) (guard := 2080) (binit := 2209) (lanes := [(15036055552,5),(6544687104,4)]) (by decide +kernel) (bc t408 (bc t411 ball_nil)) (by decide +kernel)
lemma s413 : SubRefuteFrom 15270993920 (inpA 828) 6 := subRefuteFrom_of_rootFree q412
lemma t414 : SubRefuteFrom 15270993920 (inpA 1852) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s413
lemma t415 : SubRefuteFrom 443129856 (inpA 1852) 5 := transportA [(28,29),(27,28),(26,28),(25,27),(24,27),(21,22),(19,21),(15,16),(13,15),(11,19),(8,22),(6,21),(5,13),(2,16),(0,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s5
lemma t416 : SubRefuteFrom 374865920 (inpA 1336) 4 := transportA [(26,28),(25,28),(22,25),(20,28),(19,26),(11,19),(10,22),(6,20),(5,25),(4,28),(0,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s116
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q417 : RootFree 23628087296 (inpA 1320) 3 [] := prove_rootFreeS (target := 4299685888) (ngoal := 19328401408) (m60 := 511) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s418 : SubRefuteFrom 23628087296 (inpA 1320) 3 := subRefuteFrom_of_rootFree q417
lemma t419 : SubRefuteFrom 23628087296 (inpA 1336) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s418
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q420 : RootFree 23997186048 (inpA 1336) 5 [] := prove_rootFreeS (target := 4635230208) (ngoal := 19361955840) (m60 := 1048575) (guard := 2080) (binit := 2144) (lanes := [(374865920,5),(23628087296,4)]) (by decide +kernel) (bc t416 (bc t419 ball_nil)) (by decide +kernel)
lemma s421 : SubRefuteFrom 23997186048 (inpA 1336) 5 := subRefuteFrom_of_rootFree q420
lemma t422 : SubRefuteFrom 23997186048 (inpA 1852) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s421
lemma t423 : SubRefuteFrom 3727360 (inpA 1852) 4 := transportA [(20,21),(17,20),(14,21),(13,20),(12,14),(11,19),(9,21),(6,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s32
lemma t424 : SubRefuteFrom 374865920 (inpA 1852) 4 := transportA [(26,28),(25,28),(22,25),(20,28),(19,26),(11,19),(10,22),(6,20),(5,25),(4,28),(0,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s116
lemma t425 : SubRefuteFrom 15036055552 (inpA 1852) 4 := transportA [(31,33),(19,21),(17,31),(15,32),(12,33),(11,19),(9,20),(6,21)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q426 : RootFree 32723558400 (inpA 1852) 8 [] := prove_rootFreeS (target := 4635262976) (ngoal := 28088295424) (m60 := 0xfffffffffffffff) (guard := 34905131040) (binit := 38177482913) (lanes := [(15270993920,7),(443129856,6),(23997186048,6),(3727360,5),(374865920,5),(15036055552,5)]) (by decide +kernel) (bc t414 (bc t415 (bc t422 (bc t423 (bc t424 (bc t425 ball_nil)))))) (by decide +kernel)
lemma s427 : SubRefuteFrom 32723558400 (inpA 1852) 8 := subRefuteFrom_of_rootFree q426
lemma t428 : SubRefuteFrom 32723558400 (inpA 1854) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s427
lemma t429 : SubRefuteFrom 102236160 (inpA 282) 3 := transportA [(20,25),(19,26),(11,19),(6,20),(5,25),(0,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q430 : RootFree 102236544 (inpA 282) 4 [] := prove_rootFreeS (target := 67633536) (ngoal := 34603008) (m60 := 255) (guard := 32) (binit := 32) (lanes := [(102236160,4)]) (by decide +kernel) (bc t429 ball_nil) (by decide +kernel)
lemma s431 : SubRefuteFrom 102236544 (inpA 282) 4 := subRefuteFrom_of_rootFree q430
lemma t432 : SubRefuteFrom 102236544 (inpA 1306) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s431
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q433 : RootFree 374867328 (inpA 1306) 5 [] := prove_rootFreeS (target := 340264320) (ngoal := 34603008) (m60 := 16383) (guard := 32) (binit := 32) (lanes := [(102236544,5)]) (by decide +kernel) (bc t432 ball_nil) (by decide +kernel)
lemma s434 : SubRefuteFrom 374867328 (inpA 1306) 5 := subRefuteFrom_of_rootFree q433
lemma t435 : SubRefuteFrom 374867328 (inpA 1854) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s434
lemma t436 : SubRefuteFrom 436315776 (inpA 1854) 5 := transportA [(28,29),(27,28),(26,28),(25,27),(24,27),(15,16),(13,16),(11,15),(10,13),(9,16),(8,10),(7,15),(6,9),(5,13),(2,16),(0,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s5
lemma t437 : SubRefuteFrom 15032443776 (inpA 1854) 5 := transportA [(31,33),(29,31),(26,32),(24,33),(11,15),(9,14),(7,15),(6,9),(5,13),(2,14),(0,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q438 : RootFree 32723560320 (inpA 1854) 9 [] := prove_rootFreeS (target := 4635264384) (ngoal := 28088295936) (m60 := 0x7ffffffffffffffffffffffff) (guard := 8521760) (binit := 9320672) (lanes := [(32723558400,9),(374867328,6),(436315776,6),(15032443776,6)]) (by decide +kernel) (bc t428 (bc t435 (bc t436 (bc t437 ball_nil)))) (by decide +kernel)
lemma s439 : SubRefuteFrom 32723560320 (inpA 1854) 9 := subRefuteFrom_of_rootFree q438
lemma t440 : SubRefuteFrom 32723560320 (inpA 3902) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s439
lemma t441 : SubRefuteFrom 32723558400 (inpA 3900) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s427
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q442 : RootFree 67628687360 (inpA 3900) 9 [] := prove_rootFreeS (target := 4635262976) (ngoal := 62993424384) (m60 := 0xfffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(32723558400,9)]) (by decide +kernel) (bc t441 ball_nil) (by decide +kernel)
lemma s443 : SubRefuteFrom 67628687360 (inpA 3900) 9 := subRefuteFrom_of_rootFree q442
lemma t444 : SubRefuteFrom 67628687360 (inpA 3902) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s443
lemma t445 : SubRefuteFrom 11182080 (inpA 2590) 4 := transportA [(19,21),(17,23),(13,23),(12,17),(11,19),(9,21),(6,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q446 : RootFree 2663040 (inpA 526) 3 [] := prove_rootFreeS (target := 557184) (ngoal := 2105856) (m60 := 511) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s447 : SubRefuteFrom 2663040 (inpA 526) 3 := subRefuteFrom_of_rootFree q446
lemma t448 : SubRefuteFrom 2663040 (inpA 2590) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s447
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q449 : RootFree 715827840 (inpA 2590) 6 [] := prove_rootFreeS (target := 559232) (ngoal := 715268608) (m60 := 4294967295) (guard := 2080) (binit := 2209) (lanes := [(11182080,5),(2663040,4)]) (by decide +kernel) (bc t445 (bc t448 ball_nil)) (by decide +kernel)
lemma s450 : SubRefuteFrom 715827840 (inpA 2590) 6 := subRefuteFrom_of_rootFree q449
lemma t451 : SubRefuteFrom 715827840 (inpA 2846) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s450
lemma t452 : SubRefuteFrom 11182080 (inpA 2574) 4 := transportA [(19,21),(17,23),(13,23),(12,17),(11,19),(9,21),(6,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s32
lemma t453 : SubRefuteFrom 174720 (inpA 2574) 3 := transportA [(17,34),(15,32),(13,31),(11,22),(9,20),(7,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s418
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q454 : RootFree 11184768 (inpA 2574) 5 [] := prove_rootFreeS (target := 559232) (ngoal := 10625536) (m60 := 1048575) (guard := 2080) (binit := 2144) (lanes := [(11182080,5),(174720,4)]) (by decide +kernel) (bc t452 (bc t453 ball_nil)) (by decide +kernel)
lemma s455 : SubRefuteFrom 11184768 (inpA 2574) 5 := subRefuteFrom_of_rootFree q454
lemma t456 : SubRefuteFrom 11184768 (inpA 2846) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s455
lemma t457 : SubRefuteFrom 234939264 (inpA 2846) 5 := transportA [(27,29),(25,27),(24,27),(11,15),(9,14),(7,15),(6,9),(5,13),(2,14),(0,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s5
lemma t458 : SubRefuteFrom 102236544 (inpA 2330) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s431
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q459 : RootFree 647498112 (inpA 2330) 5 [] := prove_rootFreeS (target := 67635584) (ngoal := 579862528) (m60 := 1048575) (guard := 32) (binit := 32) (lanes := [(102236544,5)]) (by decide +kernel) (bc t458 ball_nil) (by decide +kernel)
lemma s460 : SubRefuteFrom 647498112 (inpA 2330) 5 := subRefuteFrom_of_rootFree q459
lemma t461 : SubRefuteFrom 647498112 (inpA 2846) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s460
lemma t462 : SubRefuteFrom 3727360 (inpA 2846) 4 := transportA [(20,21),(17,20),(14,21),(13,20),(12,14),(11,19),(9,21),(6,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s32
lemma t463 : SubRefuteFrom 238551040 (inpA 2846) 4 := transportA [(25,27),(19,21),(17,25),(15,26),(12,27),(11,19),(9,20),(6,21)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q464 : RootFree 784001920 (inpA 2846) 8 [] := prove_rootFreeS (target := 67668352) (ngoal := 716333568) (m60 := 0xfffffffffffffff) (guard := 34905131040) (binit := 38177220769) (lanes := [(715827840,7),(11184768,6),(234939264,6),(647498112,6),(3727360,5),(238551040,5)]) (by decide +kernel) (bc t451 (bc t456 (bc t457 (bc t461 (bc t462 (bc t463 ball_nil)))))) (by decide +kernel)
lemma s465 : SubRefuteFrom 784001920 (inpA 2846) 8 := subRefuteFrom_of_rootFree q464
lemma t466 : SubRefuteFrom 784001920 (inpA 3902) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s465
lemma t467 : SubRefuteFrom 49404373888 (inpA 3902) 8 := transportA [(29,35),(27,33),(26,32),(25,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s465
lemma t468 : SubRefuteFrom 503441280 (inpA 3902) 6 := transportA [(25,29),(13,17),(7,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s18
abbrev L469 : List (ℕ × ℕ) := [(32723560320,10),(67628687360,10),(784001920,9),(49404373888,9),(503441280,7)]
abbrev I469 : List W := mkInpwA 67628691328 4635266432 L469 (inpA 3902)
abbrev f469 (k : ℕ) (s : St) : Bool := !noptF 67628691328 4635266432 62993424896 0x3fffffffffffffffffffffffffffffffffffff 545392672 k s.ls s.pz s.ws
abbrev r469 : List St := (I469.sublists.filter (fun l => reqIn 67628691328 [4032, 16515072, 67645734912, 1056964608] l && okRoot 0x3fffffffffffffffffffffffffffffffffffff 545392672 613034081 11 l)).map (fun l => ⟨0, Nat.sub 613034081 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c469 : checkNodeS 67628691328 4635266432 62993424896 0x3fffffffffffffffffffffffffffffffffffff 545392672 613034081 11 L469 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o469_0 : ((r469).take 1).all (f469 11) = true := by decide +kernel
def o469_1k : List St := ((r469).drop 1).flatMap (kidsL 67628691328 0x3fffffffffffffffffffffffffffffffffffff 545392672 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o469_1s_0 : ((o469_1k).take 27).all (f469 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o469_1s_1 : ((o469_1k).drop 27).all (f469 10) = true := by decide +kernel
lemma o469_1s : (o469_1k).all (f469 10) = true := all_first (o469_1k) (f469 10) 27 o469_1s_0 o469_1s_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o469_1 : ((r469).drop 1).all (f469 11) = true := expand_refute 67628691328 4635266432 62993424896 0x3fffffffffffffffffffffffffffffffffffff 545392672 8 ((r469).drop 1) (by decide +kernel) o469_1s
lemma o469 : (r469).all (f469 11) = true := all_first (r469) (f469 11) 1 o469_0 o469_1
lemma q469 : RootFree 67628691328 (inpA 3902) 11 [4032, 16515072, 67645734912, 1056964608] := prove_rootFreeS c469 (bc t440 (bc t444 (bc t466 (bc t467 (bc t468 ball_nil))))) o469
lemma q470 : RootFree 67628691328 (inpA 3902) 11 [16515072, 67645734912, 1056964608] := rootFree_split 4032 (by decide +kernel) q407 q469
lemma q471 : RootFree 67628691328 (inpA 3902) 11 [67645734912, 1056964608] := rootFree_split 16515072 (by decide +kernel) q341 q470
lemma q472 : RootFree 67628691328 (inpA 3902) 11 [1056964608] := rootFree_split 67645734912 (by decide +kernel) q300 q471
lemma q473 : RootFree 67628691328 (inpA 3902) 11 [] := rootFree_split 1056964608 (by decide +kernel) q298 q472
lemma s474 : SubRefuteFrom 67628691328 (inpA 3902) 11 := subRefuteFrom_of_rootFree q473
lemma t475 : SubRefuteFrom 67628691328 (inpA 3966) 11 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s474
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q476 : RootFree 68719476672 (inpA 3966) 12 [] := prove_rootFreeS (target := 4635266432) (ngoal := 64084210240) (m60 := 0xffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(67628691328,12)]) (by decide +kernel) (bc t475 ball_nil) (by decide +kernel)
lemma s477 : SubRefuteFrom 68719476672 (inpA 3966) 12 := subRefuteFrom_of_rootFree q476
lemma t478 : SubRefuteFrom 68719476672 (inpA 3967) 12 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s477
lemma t479 : SubRefuteFrom 45771 (inpA 839) 5 := transportA [(21,23),(19,23),(17,23),(12,23),(9,19),(7,17),(6,21),(3,19),(1,17),(0,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s455
lemma t480 : SubRefuteFrom 58254 (inpA 839) 5 := transportA [(19,21),(17,23),(14,23),(11,21),(8,21),(3,19),(2,17),(1,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s455
lemma t481 : SubRefuteFrom 45760 (inpA 839) 4 := transportA [(13,17),(7,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s32
lemma t482 : SubRefuteFrom 57358 (inpA 839) 4 := transportA [(14,17),(13,14),(12,14),(9,11),(6,9),(3,11),(2,9),(1,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q483 : RootFree 62415 (inpA 839) 7 [] := prove_rootFreeS (target := 33155) (ngoal := 29260) (m60 := 34359738367) (guard := 8521760) (binit := 9054305) (lanes := [(45771,6),(58254,6),(45760,5),(57358,5)]) (by decide +kernel) (bc t479 (bc t480 (bc t481 (bc t482 ball_nil)))) (by decide +kernel)
lemma s484 : SubRefuteFrom 62415 (inpA 839) 7 := subRefuteFrom_of_rootFree q483
lemma t485 : SubRefuteFrom 62415 (inpA 855) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s484
lemma t486 : SubRefuteFrom 184595147 (inpA 855) 6 := transportA [(24,29),(21,23),(19,23),(17,23),(12,23),(9,19),(7,17),(6,21),(3,19),(1,17),(0,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s450
lemma t487 : SubRefuteFrom 251720640 (inpA 855) 6 := transportA [(25,29),(13,17),(7,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s26
lemma t488 : SubRefuteFrom 100663302 (inpA 339) 3 := transportA [(11,26),(6,25),(5,25),(2,5),(1,26),(0,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q489 : RootFree 117440967 (inpA 339) 5 [] := prove_rootFreeS (target := 67109251) (ngoal := 50331716) (m60 := 1048575) (guard := 32) (binit := 33) (lanes := [(100663302,4)]) (by decide +kernel) (bc t488 ball_nil) (by decide +kernel)
lemma s490 : SubRefuteFrom 117440967 (inpA 339) 5 := subRefuteFrom_of_rootFree q489
lemma t491 : SubRefuteFrom 117440967 (inpA 855) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s490
lemma t492 : SubRefuteFrom 234881038 (inpA 855) 4 := transportA [(25,27),(17,25),(15,26),(12,27),(6,11),(3,11),(2,9),(1,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q493 : RootFree 251720655 (inpA 855) 8 [] := prove_rootFreeS (target := 67142019) (ngoal := 184578636) (m60 := 0xfffffffffffffff) (guard := 545392672) (binit := 596252768) (lanes := [(62415,8),(184595147,7),(251720640,7),(117440967,6),(234881038,5)]) (by decide +kernel) (bc t485 (bc t486 (bc t487 (bc t491 (bc t492 ball_nil))))) (by decide +kernel)
lemma s494 : SubRefuteFrom 251720655 (inpA 855) 8 := subRefuteFrom_of_rootFree q493
lemma t495 : SubRefuteFrom 251720655 (inpA 2903) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s494
lemma t496 : SubRefuteFrom 178923 (inpA 2647) 7 := transportA [(14,17),(8,11),(2,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s484
lemma t497 : SubRefuteFrom 184595147 (inpA 2647) 6 := transportA [(24,29),(21,23),(19,23),(17,23),(12,23),(9,19),(7,17),(6,21),(3,19),(1,17),(0,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s450
lemma t498 : SubRefuteFrom 704817834 (inpA 2647) 6 := transportA [(5,23),(3,21),(1,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s450
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q499 : RootFree 587204835 (inpA 2131) 4 [] := prove_rootFreeS (target := 2179) (ngoal := 587202656) (m60 := 1048575) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s500 : SubRefuteFrom 587204835 (inpA 2131) 4 := subRefuteFrom_of_rootFree q499
lemma t501 : SubRefuteFrom 587204835 (inpA 2647) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s500
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q502 : RootFree 721599211 (inpA 2647) 8 [] := prove_rootFreeS (target := 34947) (ngoal := 721564264) (m60 := 0x7fffffffffffff) (guard := 8521760) (binit := 9312352) (lanes := [(178923,8),(184595147,7),(704817834,7),(587204835,5)]) (by decide +kernel) (bc t496 (bc t497 (bc t498 (bc t501 ball_nil)))) (by decide +kernel)
lemma s503 : SubRefuteFrom 721599211 (inpA 2647) 8 := subRefuteFrom_of_rootFree q502
lemma t504 : SubRefuteFrom 721599211 (inpA 2903) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s503
lemma t505 : SubRefuteFrom 771943342 (inpA 2903) 8 := transportA [(5,23),(3,21),(2,20),(1,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s465
lemma t506 : SubRefuteFrom 178923 (inpA 2887) 7 := transportA [(14,17),(8,11),(2,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s484
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q507 : RootFree 195567 (inpA 2887) 8 [] := prove_rootFreeS (target := 35203) (ngoal := 160364) (m60 := 0x3fffffffffffff) (guard := 32) (binit := 32) (lanes := [(178923,8)]) (by decide +kernel) (bc t506 ball_nil) (by decide +kernel)
lemma s508 : SubRefuteFrom 195567 (inpA 2887) 8 := subRefuteFrom_of_rootFree q507
lemma t509 : SubRefuteFrom 195567 (inpA 2903) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s508
lemma t510 : SubRefuteFrom 251720640 (inpA 2903) 6 := transportA [(25,29),(13,17),(7,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s26
lemma t511 : SubRefuteFrom 117440967 (inpA 2903) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s490
lemma t512 : SubRefuteFrom 637536678 (inpA 2903) 5 := transportA [(5,23),(2,20),(1,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s460
lemma t513 : SubRefuteFrom 637534246 (inpA 2833) 4 := transportA [(25,29),(17,25),(15,26),(12,29),(6,11),(5,11),(2,9),(1,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q514 : RootFree 771751982 (inpA 2833) 5 [] := prove_rootFreeS (target := 67108866) (ngoal := 704643116) (m60 := 4095) (guard := 32) (binit := 32) (lanes := [(637534246,5)]) (by decide +kernel) (bc t513 ball_nil) (by decide +kernel)
lemma s515 : SubRefuteFrom 771751982 (inpA 2833) 5 := subRefuteFrom_of_rootFree q514
lemma t516 : SubRefuteFrom 771751982 (inpA 2903) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s515
abbrev L517 : List (ℕ × ℕ) := [(251720655,9),(721599211,9),(771943342,9),(195567,9),(251720640,7),(117440967,6),(637536678,6),(771751982,6)]
abbrev I517 : List W := mkInpwA 788724719 67144067 L517 (inpA 2903)
abbrev f517 (k : ℕ) (s : St) : Bool := !noptF 788724719 67144067 721580652 0x7ffffffffffffffffffffff 0x820820820820 k s.ls s.pz s.ws
abbrev r517 : List St := (I517.sublists.filter (fun l => reqIn 788724719 [] l && okRoot 0x7ffffffffffffffffffffff 0x820820820820 0x924923861861 10 l)).map (fun l => ⟨0, Nat.sub 0x924923861861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c517 : checkNodeS 788724719 67144067 721580652 0x7ffffffffffffffffffffff 0x820820820820 0x924923861861 10 L517 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o517_0 : ((r517).take 2).all (f517 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o517_1 : (((r517).drop 2).take 1).all (f517 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o517_2 : (((r517).drop 3).take 1).all (f517 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o517_3 : ((r517).drop 4).all (f517 10) = true := by decide +kernel
lemma o517 : (r517).all (f517 10) = true := all_first (r517) (f517 10) 2 o517_0 (all_next (r517) (f517 10) 2 1 o517_1 (all_next (r517) (f517 10) 3 1 o517_2 o517_3))
lemma q517 : RootFree 788724719 (inpA 2903) 10 [] := prove_rootFreeS c517 (bc t495 (bc t504 (bc t505 (bc t509 (bc t510 (bc t511 (bc t512 (bc t516 ball_nil)))))))) o517
lemma s518 : SubRefuteFrom 788724719 (inpA 2903) 10 := subRefuteFrom_of_rootFree q517
lemma t519 : SubRefuteFrom 788724719 (inpA 3927) 10 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s518
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q520 : RootFree 1057226751 (inpA 3927) 11 [] := prove_rootFreeS (target := 335580563) (ngoal := 721646188) (m60 := 0xfffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(788724719,11)]) (by decide +kernel) (bc t519 ball_nil) (by decide +kernel)
lemma s521 : SubRefuteFrom 1057226751 (inpA 3927) 11 := subRefuteFrom_of_rootFree q520
lemma t522 : SubRefuteFrom 1057226751 (inpA 3967) 11 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s521
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q523 : RootFree 68719476735 (inpA 3967) 13 [34905131040] := prove_rootFreeS (target := 4635266451) (ngoal := 64084210284) (m60 := 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 2080) (binit := 2144) (lanes := [(68719476672,13),(1057226751,12)]) (by decide +kernel) (bc t478 (bc t522 ball_nil)) (by decide +kernel)
lemma t524 : SubRefuteFrom 25087967232 (inpA 1457) 7 := transportA [(30,35),(24,29),(18,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s224
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q525 : RootFree 119275527 (inpA 401) 5 [] := prove_rootFreeS (target := 67633155) (ngoal := 51642372) (m60 := 1048575) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s526 : SubRefuteFrom 119275527 (inpA 401) 5 := subRefuteFrom_of_rootFree q525
lemma t527 : SubRefuteFrom 119275527 (inpA 1457) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s526
lemma t528 : SubRefuteFrom 7518027783 (inpA 1457) 5 := transportA [(26,32),(25,31),(24,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s526
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q529 : RootFree 25087967255 (inpA 1457) 9 [] := prove_rootFreeS (target := 4635230227) (ngoal := 20452737028) (m60 := 0xffffffffffffffff) (guard := 133152) (binit := 145633) (lanes := [(25087967232,8),(119275527,6),(7518027783,6)]) (by decide +kernel) (bc t524 (bc t527 (bc t528 ball_nil))) (by decide +kernel)
lemma s530 : SubRefuteFrom 25087967255 (inpA 1457) 9 := subRefuteFrom_of_rootFree q529
lemma t531 : SubRefuteFrom 25087967255 (inpA 3505) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s530
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q532 : RootFree 59992965175 (inpA 3505) 10 [] := prove_rootFreeS (target := 4635230227) (ngoal := 55357734948) (m60 := 0xffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(25087967255,10)]) (by decide +kernel) (bc t531 ball_nil) (by decide +kernel)
lemma s533 : SubRefuteFrom 59992965175 (inpA 3505) 10 := subRefuteFrom_of_rootFree q532
lemma t534 : SubRefuteFrom 59992965175 (inpA 3507) 10 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s533
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q535 : RootFree 59992968695 (inpA 3507) 11 [] := prove_rootFreeS (target := 4635233683) (ngoal := 55357735012) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(59992965175,11)]) (by decide +kernel) (bc t534 ball_nil) (by decide +kernel)
lemma t536 : SubRefuteFrom 83886085 (inpA 393) 3 := transportA [(24,25),(2,20),(0,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s290
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q537 : RootFree 119275527 (inpA 393) 6 [] := prove_rootFreeS (target := 67633155) (ngoal := 51642372) (m60 := 1048575) (guard := 32) (binit := 34) (lanes := [(83886085,4)]) (by decide +kernel) (bc t536 ball_nil) (by decide +kernel)
lemma s538 : SubRefuteFrom 119275527 (inpA 393) 6 := subRefuteFrom_of_rootFree q537
lemma t539 : SubRefuteFrom 119275527 (inpA 395) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s538
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q540 : RootFree 119275975 (inpA 395) 7 [] := prove_rootFreeS (target := 67633539) (ngoal := 51642436) (m60 := 68719476735) (guard := 32) (binit := 32) (lanes := [(119275527,7)]) (by decide +kernel) (bc t539 ball_nil) (by decide +kernel)
lemma s541 : SubRefuteFrom 119275975 (inpA 395) 7 := subRefuteFrom_of_rootFree q540
lemma t542 : SubRefuteFrom 119275975 (inpA 2443) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s541
lemma t543 : SubRefuteFrom 620759397 (inpA 2315) 6 := transportA [(25,29),(19,20),(18,29),(11,20),(8,19),(6,18),(5,8),(1,8),(0,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s538
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q544 : RootFree 630458725 (inpA 2315) 7 [] := prove_rootFreeS (target := 67111169) (ngoal := 563347556) (m60 := 4294967295) (guard := 32) (binit := 32) (lanes := [(620759397,7)]) (by decide +kernel) (bc t543 ball_nil) (by decide +kernel)
lemma s545 : SubRefuteFrom 630458725 (inpA 2315) 7 := subRefuteFrom_of_rootFree q544
lemma t546 : SubRefuteFrom 630458725 (inpA 2443) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s545
lemma t547 : SubRefuteFrom 654313959 (inpA 2443) 7 := transportA [(20,29),(18,29),(11,19),(6,25),(5,18),(1,8),(0,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s541
lemma t548 : SubRefuteFrom 664535079 (inpA 2443) 7 := transportA [(19,25),(18,29),(11,19),(8,25),(6,25),(5,20),(1,6),(0,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s545
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q549 : RootFree 596379875 (inpA 2187) 6 [] := prove_rootFreeS (target := 526467) (ngoal := 595853408) (m60 := 34359738367) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s550 : SubRefuteFrom 596379875 (inpA 2187) 6 := subRefuteFrom_of_rootFree q549
lemma t551 : SubRefuteFrom 596379875 (inpA 2443) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s550
lemma t552 : SubRefuteFrom 664537536 (inpA 2443) 6 := transportA [(20,26),(18,29),(11,19),(8,26),(6,25),(5,20),(1,8),(0,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s550
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q553 : RootFree 664537575 (inpA 2443) 9 [] := prove_rootFreeS (target := 67635587) (ngoal := 596901988) (m60 := 0x7fffffffffffffff) (guard := 34905131040) (binit := 37086435425) (lanes := [(119275975,8),(630458725,8),(654313959,8),(664535079,8),(596379875,7),(664537536,7)]) (by decide +kernel) (bc t542 (bc t546 (bc t547 (bc t548 (bc t551 (bc t552 ball_nil)))))) (by decide +kernel)
lemma s554 : SubRefuteFrom 664537575 (inpA 2443) 9 := subRefuteFrom_of_rootFree q553
lemma t555 : SubRefuteFrom 664537575 (inpA 3467) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s554
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q556 : RootFree 937168375 (inpA 3467) 10 [] := prove_rootFreeS (target := 340266387) (ngoal := 596901988) (m60 := 0x7ffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(664537575,10)]) (by decide +kernel) (bc t555 ball_nil) (by decide +kernel)
lemma s557 : SubRefuteFrom 937168375 (inpA 3467) 10 := subRefuteFrom_of_rootFree q556
lemma t558 : SubRefuteFrom 937168375 (inpA 3499) 10 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s557
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q559 : RootFree 59992968695 (inpA 3499) 11 [16515072] := prove_rootFreeS (target := 4635233683) (ngoal := 55357735012) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(937168375,11)]) (by decide +kernel) (bc t558 ball_nil) (by decide +kernel)
lemma t560 : SubRefuteFrom 352321557 (inpA 1337) 4 := transportA [(26,28),(11,26),(10,28),(6,24),(5,24),(4,28),(2,5),(0,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s116
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q561 : RootFree 22906404885 (inpA 1337) 6 [] := prove_rootFreeS (target := 4634705937) (ngoal := 18271698948) (m60 := 68719476735) (guard := 32) (binit := 33) (lanes := [(352321557,5)]) (by decide +kernel) (bc t560 ball_nil) (by decide +kernel)
lemma s562 : SubRefuteFrom 22906404885 (inpA 1337) 6 := subRefuteFrom_of_rootFree q561
lemma t563 : SubRefuteFrom 22906404885 (inpA 1465) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s562
lemma t564 : SubRefuteFrom 24702091287 (inpA 1465) 6 := transportA [(31,34),(30,32),(29,31),(28,30),(27,34),(26,32),(22,30),(20,34),(19,32),(18,31),(17,30),(16,34),(15,32),(14,31),(10,11),(9,10),(8,9),(4,11),(2,10),(1,9),(0,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s18
lemma t565 : SubRefuteFrom 25087967232 (inpA 1465) 6 := transportA [(30,35),(24,29),(18,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s206
lemma t566 : SubRefuteFrom 119275527 (inpA 1465) 5 := transportA [(25,29),(24,26),(20,26),(19,24),(18,25),(11,26),(8,24),(6,25),(5,24),(2,25),(1,5),(0,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s5
lemma t567 : SubRefuteFrom 22900899861 (inpA 1465) 5 := transportA [(30,31),(24,25),(4,22),(2,20),(0,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s421
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q568 : RootFree 25087967255 (inpA 1465) 8 [] := prove_rootFreeS (target := 4635230227) (ngoal := 20452737028) (m60 := 0xffffffffffffffff) (guard := 545392672) (binit := 579475553) (lanes := [(22906404885,7),(24702091287,7),(25087967232,7),(119275527,6),(22900899861,6)]) (by decide +kernel) (bc t563 (bc t564 (bc t565 (bc t566 (bc t567 ball_nil))))) (by decide +kernel)
lemma s569 : SubRefuteFrom 25087967255 (inpA 1465) 8 := subRefuteFrom_of_rootFree q568
lemma t570 : SubRefuteFrom 25087967255 (inpA 1467) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s569
lemma t571 : SubRefuteFrom 25087967232 (inpA 1466) 6 := transportA [(30,35),(24,29),(18,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s206
lemma t572 : SubRefuteFrom 119275968 (inpA 1434) 4 := transportA [(34,35),(29,34),(26,34),(25,35),(24,34),(23,24),(22,26),(20,25),(19,32),(18,29),(8,28),(7,23),(6,22)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s202
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q573 : RootFree 391906752 (inpA 1434) 5 [] := prove_rootFreeS (target := 340264320) (ngoal := 51642432) (m60 := 34359738367) (guard := 32) (binit := 32) (lanes := [(119275968,5)]) (by decide +kernel) (bc t572 ball_nil) (by decide +kernel)
lemma s574 : SubRefuteFrom 391906752 (inpA 1434) 5 := subRefuteFrom_of_rootFree q573
lemma t575 : SubRefuteFrom 391906752 (inpA 1466) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s574
lemma t576 : SubRefuteFrom 7518028224 (inpA 1466) 4 := transportA [(34,35),(31,35),(30,34),(29,32),(28,30),(26,30),(23,30),(22,32),(20,31),(19,29),(18,28),(8,26),(7,23),(6,22)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s202
lemma t577 : SubRefuteFrom 22554084672 (inpA 1466) 4 := transportA [(30,35),(23,29),(18,29),(10,28),(8,26),(6,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s202
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q578 : RootFree 25087968704 (inpA 1466) 7 [] := prove_rootFreeS (target := 4635231616) (ngoal := 20452737088) (m60 := 0xffffffffffffffff) (guard := 8521760) (binit := 9054304) (lanes := [(25087967232,7),(391906752,6),(7518028224,5),(22554084672,5)]) (by decide +kernel) (bc t571 (bc t575 (bc t576 (bc t577 ball_nil)))) (by decide +kernel)
lemma s579 : SubRefuteFrom 25087968704 (inpA 1466) 7 := subRefuteFrom_of_rootFree q578
lemma t580 : SubRefuteFrom 25087968704 (inpA 1467) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s579
lemma t581 : SubRefuteFrom 7516193223 (inpA 1467) 5 := transportA [(31,34),(30,34),(26,28),(20,22),(8,28),(7,26),(6,25),(2,22),(1,20),(0,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s421
lemma t582 : SubRefuteFrom 22548579669 (inpA 1467) 5 := transportA [(30,31),(10,28),(8,26),(6,25),(4,22),(2,20),(0,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s421
lemma t583 : SubRefuteFrom 1365 (inpA 1411) 4 := transportA [(8,11),(5,6),(4,10),(2,5),(0,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s116
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q584 : RootFree 1495 (inpA 1411) 5 [] := prove_rootFreeS (target := 1427) (ngoal := 68) (m60 := 4095) (guard := 32) (binit := 32) (lanes := [(1365,5)]) (by decide +kernel) (bc t583 ball_nil) (by decide +kernel)
lemma s585 : SubRefuteFrom 1495 (inpA 1411) 5 := subRefuteFrom_of_rootFree q584
lemma t586 : SubRefuteFrom 1495 (inpA 1467) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s585
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q587 : RootFree 25087968727 (inpA 1467) 9 [] := prove_rootFreeS (target := 4635231635) (ngoal := 20452737092) (m60 := 0x7ffffffffffffffffffffffff) (guard := 545392672) (binit := 596523104) (lanes := [(25087967255,9),(25087968704,8),(7516193223,6),(22548579669,6),(1495,6)]) (by decide +kernel) (bc t570 (bc t580 (bc t581 (bc t582 (bc t586 ball_nil))))) (by decide +kernel)
lemma s588 : SubRefuteFrom 25087968727 (inpA 1467) 9 := subRefuteFrom_of_rootFree q587
lemma t589 : SubRefuteFrom 25087968727 (inpA 3515) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s588
lemma t590 : SubRefuteFrom 25087967255 (inpA 3513) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s569
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q591 : RootFree 59992965175 (inpA 3513) 9 [] := prove_rootFreeS (target := 4635230227) (ngoal := 55357734948) (m60 := 0xffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(25087967255,9)]) (by decide +kernel) (bc t590 ball_nil) (by decide +kernel)
lemma s592 : SubRefuteFrom 59992965175 (inpA 3513) 9 := subRefuteFrom_of_rootFree q591
lemma t593 : SubRefuteFrom 59992965175 (inpA 3515) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s592
lemma t594 : SubRefuteFrom 25087968704 (inpA 3514) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s579
lemma t595 : SubRefuteFrom 119275968 (inpA 2458) 4 := transportA [(34,35),(29,34),(26,34),(25,35),(24,34),(23,24),(22,26),(20,25),(19,32),(18,29),(8,28),(7,23),(6,22)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s202
lemma t596 : SubRefuteFrom 596379840 (inpA 2458) 3 := transportA [(25,29),(24,28),(23,29),(22,25),(19,24),(18,22),(17,24),(16,25),(13,29),(11,17),(7,16),(6,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s62
lemma t597 : SubRefuteFrom 630458688 (inpA 2458) 3 := transportA [(26,28),(25,29),(24,25),(20,22),(18,19),(17,18),(16,20),(13,23),(11,17),(8,16),(6,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s62
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q598 : RootFree 664537536 (inpA 2458) 6 [] := prove_rootFreeS (target := 67635584) (ngoal := 596901952) (m60 := 34359738367) (guard := 133152) (binit := 141473) (lanes := [(119275968,5),(596379840,4),(630458688,4)]) (by decide +kernel) (bc t595 (bc t596 (bc t597 ball_nil))) (by decide +kernel)
lemma s599 : SubRefuteFrom 664537536 (inpA 2458) 6 := subRefuteFrom_of_rootFree q598
lemma t600 : SubRefuteFrom 664537536 (inpA 3514) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s599
lemma t601 : SubRefuteFrom 25087967232 (inpA 3514) 6 := transportA [(30,35),(24,29),(18,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s206
lemma t602 : SubRefuteFrom 41886157248 (inpA 3514) 6 := transportA [(29,35),(26,32),(25,31),(24,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s599
lemma t603 : SubRefuteFrom 56922213696 (inpA 3514) 6 := transportA [(32,34),(29,35),(26,32),(25,34),(24,30),(19,22),(7,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s599
lemma t604 : SubRefuteFrom 55629843648 (inpA 3514) 6 := transportA [(30,35),(24,29),(18,23),(17,30),(16,34),(13,31),(12,35),(6,11),(5,6),(4,10),(1,7),(0,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s81
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q605 : RootFree 59992968640 (inpA 3514) 9 [] := prove_rootFreeS (target := 4635233664) (ngoal := 55357734976) (m60 := 0x7ffffffffffffffffffffffff) (guard := 34905131040) (binit := 37086701729) (lanes := [(25087968704,8),(664537536,7),(25087967232,7),(41886157248,7),(56922213696,7),(55629843648,7)]) (by decide +kernel) (bc t594 (bc t600 (bc t601 (bc t602 (bc t603 (bc t604 ball_nil)))))) (by decide +kernel)
lemma s606 : SubRefuteFrom 59992968640 (inpA 3514) 9 := subRefuteFrom_of_rootFree q605
lemma t607 : SubRefuteFrom 59992968640 (inpA 3515) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s606
lemma t608 : SubRefuteFrom 325 (inpA 2323) 3 := transportA [(8,11),(5,6),(2,5),(0,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
lemma t609 : SubRefuteFrom 2145 (inpA 2323) 3 := transportA [(5,6),(0,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
lemma t610 : SubRefuteFrom 83886085 (inpA 2323) 3 := transportA [(11,26),(6,24),(5,24),(2,5),(0,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q611 : RootFree 620759397 (inpA 2323) 6 [] := prove_rootFreeS (target := 67111169) (ngoal := 553648228) (m60 := 1048575) (guard := 133152) (binit := 141474) (lanes := [(325,4),(2145,4),(83886085,4)]) (by decide +kernel) (bc t608 (bc t609 (bc t610 ball_nil))) (by decide +kernel)
lemma s612 : SubRefuteFrom 620759397 (inpA 2323) 6 := subRefuteFrom_of_rootFree q611
lemma t613 : SubRefuteFrom 620759397 (inpA 3347) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s612
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q614 : RootFree 889195893 (inpA 3347) 7 [] := prove_rootFreeS (target := 335547665) (ngoal := 553648228) (m60 := 34359738367) (guard := 32) (binit := 32) (lanes := [(620759397,7)]) (by decide +kernel) (bc t613 ball_nil) (by decide +kernel)
lemma s615 : SubRefuteFrom 889195893 (inpA 3347) 7 := subRefuteFrom_of_rootFree q614
lemma t616 : SubRefuteFrom 889195893 (inpA 3515) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s615
lemma t617 : SubRefuteFrom 39728449893 (inpA 2467) 6 := transportA [(29,35),(26,32),(24,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s612
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q618 : RootFree 41875933671 (inpA 2467) 7 [] := prove_rootFreeS (target := 4294969731) (ngoal := 37580963940) (m60 := 68719476735) (guard := 32) (binit := 32) (lanes := [(39728449893,7)]) (by decide +kernel) (bc t617 ball_nil) (by decide +kernel)
lemma s619 : SubRefuteFrom 41875933671 (inpA 2467) 7 := subRefuteFrom_of_rootFree q618
lemma t620 : SubRefuteFrom 41875933671 (inpA 3515) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s619
lemma t621 : SubRefuteFrom 56908320117 (inpA 3515) 7 := transportA [(31,34),(7,10),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s619
lemma t622 : SubRefuteFrom 55629843699 (inpA 3515) 8 := transportA [(30,35),(24,29),(18,23),(17,30),(16,34),(13,31),(12,35),(5,6),(4,10),(1,7),(0,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s71
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q623 : RootFree 59992968695 (inpA 3515) 11 [1056964608, 16515072] := prove_rootFreeS (target := 4635233683) (ngoal := 55357735012) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (guard := 0x20820820820) (binit := 0x228e38e1861) (lanes := [(25087968727,10),(59992965175,10),(59992968640,10),(889195893,8),(41875933671,8),(56908320117,8),(55629843699,9)]) (by decide +kernel) (bc t589 (bc t593 (bc t607 (bc t616 (bc t620 (bc t621 (bc t622 ball_nil))))))) (by decide +kernel)
lemma q624 : RootFree 59992968695 (inpA 3515) 11 [16515072] := rootFree_split 1056964608 (by decide +kernel) q559 q623
lemma q625 : RootFree 59992968695 (inpA 3515) 11 [] := rootFree_split 16515072 (by decide +kernel) q535 q624
lemma s626 : SubRefuteFrom 59992968695 (inpA 3515) 11 := subRefuteFrom_of_rootFree q625
lemma t627 : SubRefuteFrom 59992968695 (inpA 4027) 11 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s626
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q628 : RootFree 68719218687 (inpA 4027) 12 [] := prove_rootFreeS (target := 4635233683) (ngoal := 64083985004) (m60 := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(59992968695,12)]) (by decide +kernel) (bc t627 ball_nil) (by decide +kernel)
lemma s629 : SubRefuteFrom 68719218687 (inpA 4027) 12 := subRefuteFrom_of_rootFree q628
lemma t630 : SubRefuteFrom 68719218687 (inpA 4031) 12 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s629
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q631 : RootFree 325 (inpA 258) 3 [] := prove_rootFreeS (target := 257) (ngoal := 68) (m60 := 15) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s632 : SubRefuteFrom 325 (inpA 258) 3 := subRefuteFrom_of_rootFree q631
lemma t633 : SubRefuteFrom 325 (inpA 2338) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s632
lemma t634 : SubRefuteFrom 2145 (inpA 2338) 3 := transportA [(8,11),(2,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s632
lemma t635 : SubRefuteFrom 5368709125 (inpA 2338) 3 := transportA [(8,32),(6,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s632
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q636 : RootFree 39728449893 (inpA 2338) 7 [] := prove_rootFreeS (target := 4294969601) (ngoal := 35433480292) (m60 := 1048575) (guard := 133152) (binit := 145635) (lanes := [(325,4),(2145,4),(5368709125,4)]) (by decide +kernel) (bc t633 (bc t634 (bc t635 ball_nil))) (by decide +kernel)
lemma s637 : SubRefuteFrom 39728449893 (inpA 2338) 7 := subRefuteFrom_of_rootFree q636
lemma t638 : SubRefuteFrom 39728449893 (inpA 2850) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s637
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q639 : RootFree 48318385005 (inpA 2850) 8 [] := prove_rootFreeS (target := 4294969601) (ngoal := 44023415404) (m60 := 4294967295) (guard := 32) (binit := 32) (lanes := [(39728449893,8)]) (by decide +kernel) (bc t638 ball_nil) (by decide +kernel)
lemma s640 : SubRefuteFrom 48318385005 (inpA 2850) 8 := subRefuteFrom_of_rootFree q639
lemma t641 : SubRefuteFrom 48318385005 (inpA 2854) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s640
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q642 : RootFree 48318569325 (inpA 2854) 9 [] := prove_rootFreeS (target := 4295002369) (ngoal := 44023566956) (m60 := 0x7fffffffffffff) (guard := 32) (binit := 32) (lanes := [(48318385005,9)]) (by decide +kernel) (bc t641 ball_nil) (by decide +kernel)
lemma t643 : SubRefuteFrom 48318566445 (inpA 2823) 8 := transportA [(29,35),(27,33),(26,32),(25,30),(21,23),(20,23),(19,23),(13,23),(12,23),(5,21),(3,20),(2,19),(0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s296
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q644 : RootFree 48318569325 (inpA 2823) 9 [63] := prove_rootFreeS (target := 4295002369) (ngoal := 44023566956) (m60 := 0x7fffffffffffff) (guard := 32) (binit := 32) (lanes := [(48318566445,9)]) (by decide +kernel) (bc t643 ball_nil) (by decide +kernel)
lemma t645 : SubRefuteFrom 39728449893 (inpA 2855) 6 := transportA [(29,35),(26,32),(24,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s612
lemma t646 : SubRefuteFrom 845 (inpA 2855) 4 := transportA [(15,17),(9,12),(8,17),(6,15),(3,15),(2,12),(0,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s32
lemma t647 : SubRefuteFrom 2665 (inpA 2855) 4 := transportA [(15,17),(12,17),(11,12),(9,17),(6,15),(5,17),(3,15),(0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s32
lemma t648 : SubRefuteFrom 53261 (inpA 2855) 4 := transportA [(14,17),(12,14),(9,11),(6,9),(3,11),(2,9),(0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s32
lemma t649 : SubRefuteFrom 167977 (inpA 2855) 4 := transportA [(12,17),(6,11),(5,11),(3,9),(0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q650 : RootFree 48318569325 (inpA 2855) 9 [67645734912, 63] := prove_rootFreeS (target := 4295002369) (ngoal := 44023566956) (m60 := 0x7fffffffffffff) (guard := 545392672) (binit := 613566754) (lanes := [(39728449893,7),(845,5),(2665,5),(53261,5),(167977,5)]) (by decide +kernel) (bc t645 (bc t646 (bc t647 (bc t648 (bc t649 ball_nil))))) (by decide +kernel)
lemma q651 : RootFree 48318569325 (inpA 2855) 9 [63] := rootFree_split 67645734912 (by decide +kernel) q644 q650
lemma q652 : RootFree 48318569325 (inpA 2855) 9 [] := rootFree_split 63 (by decide +kernel) q642 q651
lemma s653 : SubRefuteFrom 48318569325 (inpA 2855) 9 := subRefuteFrom_of_rootFree q652
lemma t654 : SubRefuteFrom 48318569325 (inpA 3879) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s653
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q655 : RootFree 65498505085 (inpA 3879) 10 [] := prove_rootFreeS (target := 4295003409) (ngoal := 61203501676) (m60 := 0x7ffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(48318569325,10)]) (by decide +kernel) (bc t654 ball_nil) (by decide +kernel)
lemma s656 : SubRefuteFrom 65498505085 (inpA 3879) 10 := subRefuteFrom_of_rootFree q655
lemma t657 : SubRefuteFrom 65498505085 (inpA 4031) 10 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s656
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q658 : RootFree 68719476735 (inpA 4031) 13 [2181570690, 34905131040] := prove_rootFreeS (target := 4635266451) (ngoal := 64084210284) (m60 := 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 2080) (binit := 2208) (lanes := [(68719218687,13),(65498505085,11)]) (by decide +kernel) (bc t630 (bc t657 ball_nil)) (by decide +kernel)
lemma t659 : SubRefuteFrom 53435436145 (inpA 3671) 6 := transportA [(34,35),(30,35),(28,34),(26,28),(25,30),(24,35),(23,24),(20,34),(18,30),(11,28),(10,19),(8,10),(7,8),(6,34),(5,18),(4,8),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s599
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q660 : RootFree 62159822457 (inpA 3671) 8 [] := prove_rootFreeS (target := 268471313) (ngoal := 61891351144) (m60 := 0xfffffffffffffffffffff) (guard := 32) (binit := 33) (lanes := [(53435436145,7)]) (by decide +kernel) (bc t659 ball_nil) (by decide +kernel)
lemma s661 : SubRefuteFrom 62159822457 (inpA 3671) 8 := subRefuteFrom_of_rootFree q660
lemma t662 : SubRefuteFrom 62159822457 (inpA 3799) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s661
lemma t663 : SubRefuteFrom 63250345658 (inpA 3799) 8 := transportA [(33,34),(31,33),(29,35),(28,34),(27,33),(25,34),(24,29),(23,31),(22,28),(21,27),(19,25),(18,25),(17,33),(16,27),(13,16),(12,27),(11,19),(10,18),(9,12),(7,28),(5,34),(4,10),(3,16),(1,4),(0,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q664 : RootFree 64340868859 (inpA 3799) 9 [] := prove_rootFreeS (target := 268471443) (ngoal := 64072397416) (m60 := 0xffffffffffffffffffffffffffffffffff) (guard := 2080) (binit := 2080) (lanes := [(62159822457,9),(63250345658,9)]) (by decide +kernel) (bc t662 (bc t663 ball_nil)) (by decide +kernel)
lemma s665 : SubRefuteFrom 64340868859 (inpA 3799) 9 := subRefuteFrom_of_rootFree q664
lemma t666 : SubRefuteFrom 64340868859 (inpA 3807) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s665
lemma t667 : SubRefuteFrom 53435436145 (inpA 3163) 6 := transportA [(34,35),(30,35),(28,34),(26,28),(25,30),(24,35),(23,24),(20,34),(18,30),(11,28),(10,19),(8,10),(7,8),(6,34),(5,18),(4,8),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s599
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q668 : RootFree 53448281201 (inpA 3163) 7 [] := prove_rootFreeS (target := 272632849) (ngoal := 53175648352) (m60 := 0x3fffffffffffff) (guard := 32) (binit := 32) (lanes := [(53435436145,7)]) (by decide +kernel) (bc t667 ball_nil) (by decide +kernel)
lemma s669 : SubRefuteFrom 53448281201 (inpA 3163) 7 := subRefuteFrom_of_rootFree q668
lemma t670 : SubRefuteFrom 53448281201 (inpA 3291) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s669
lemma t671 : SubRefuteFrom 37590141155 (inpA 3291) 6 := transportA [(30,35),(29,30),(26,31),(25,35),(24,35),(23,30),(20,31),(19,20),(18,30),(11,19),(8,20),(7,20),(6,31),(5,24),(1,20),(0,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s599
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q672 : RootFree 55629843699 (inpA 3291) 8 [] := prove_rootFreeS (target := 273157267) (ngoal := 55356686432) (m60 := 0x7ffffffffffffffffffffffff) (guard := 2080) (binit := 2144) (lanes := [(53448281201,8),(37590141155,7)]) (by decide +kernel) (bc t670 (bc t671 ball_nil)) (by decide +kernel)
lemma s673 : SubRefuteFrom 55629843699 (inpA 3291) 8 := subRefuteFrom_of_rootFree q672
lemma t674 : SubRefuteFrom 55629843699 (inpA 3803) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s673
lemma t675 : SubRefuteFrom 29444015835 (inpA 3803) 6 := transportA [(31,33),(30,34),(29,30),(25,27),(23,31),(22,33),(19,34),(18,25),(17,33),(16,34),(13,16),(12,27),(10,17),(9,16),(7,13),(6,12),(5,34),(3,5),(1,10),(0,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s81
lemma t676 : SubRefuteFrom 29451091995 (inpA 3803) 6 := transportA [(31,33),(30,34),(29,30),(23,31),(21,27),(18,25),(17,33),(16,34),(13,21),(12,27),(5,34),(3,5),(1,22),(0,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s81
lemma t677 : SubRefuteFrom 37590141155 (inpA 2763) 6 := transportA [(30,35),(29,30),(26,31),(25,35),(24,35),(23,30),(20,31),(19,20),(18,30),(11,19),(8,20),(7,20),(6,31),(5,24),(1,20),(0,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s599
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q678 : RootFree 46182173419 (inpA 2763) 6 [] := prove_rootFreeS (target := 526467) (ngoal := 46181646952) (m60 := 0x7fffffffffffff) (guard := 32) (binit := 31) (lanes := [(37590141155,7)]) (by decide +kernel) (bc t677 ball_nil) (by decide +kernel)
lemma s679 : SubRefuteFrom 46182173419 (inpA 2763) 6 := subRefuteFrom_of_rootFree q678
lemma t680 : SubRefuteFrom 46182173419 (inpA 3803) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s679
lemma t681 : SubRefuteFrom 62159588985 (inpA 3803) 6 := transportA [(31,34),(27,28),(23,29),(21,27),(19,28),(18,24),(7,10),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s679
lemma t682 : SubRefuteFrom 63250108090 (inpA 3803) 6 := transportA [(33,34),(31,33),(29,35),(28,33),(27,34),(25,34),(24,29),(23,31),(22,27),(19,28),(18,25),(17,33),(16,28),(13,28),(12,27),(11,17),(10,16),(9,13),(7,12),(5,34),(4,10),(3,28),(1,4),(0,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s81
lemma t683 : SubRefuteFrom 63265312384 (inpA 3803) 6 := transportA [(31,34),(29,35),(28,34),(25,31),(24,29),(23,31),(22,28),(21,27),(18,25),(17,33),(16,22),(13,21),(12,27),(11,34),(9,22),(7,28),(5,34),(4,10),(1,22),(0,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s81
lemma t684 : SubRefuteFrom 60144225792 (inpA 3595) 3 := transportA [(33,34),(29,35),(28,33),(25,34),(23,34),(21,22),(19,22),(17,33),(16,21),(13,21),(11,17),(10,16),(9,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s62
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q685 : RootFree 60144225848 (inpA 3595) 4 [] := prove_rootFreeS (target := 4197392) (ngoal := 60140028456) (m60 := 4294967295) (guard := 32) (binit := 32) (lanes := [(60144225792,4)]) (by decide +kernel) (bc t684 ball_nil) (by decide +kernel)
lemma s686 : SubRefuteFrom 60144225848 (inpA 3595) 4 := subRefuteFrom_of_rootFree q685
lemma t687 : SubRefuteFrom 60144225848 (inpA 3723) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s686
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q688 : RootFree 62292233914 (inpA 3723) 5 [] := prove_rootFreeS (target := 4721810) (ngoal := 62287512104) (m60 := 0x7fffffffffffffff) (guard := 32) (binit := 32) (lanes := [(60144225848,5)]) (by decide +kernel) (bc t687 ball_nil) (by decide +kernel)
lemma s689 : SubRefuteFrom 62292233914 (inpA 3723) 5 := subRefuteFrom_of_rootFree q688
lemma t690 : SubRefuteFrom 62292233914 (inpA 3803) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s689
lemma t691 : SubRefuteFrom 11814044363 (inpA 3803) 4 := transportA [(34,35),(31,35),(30,34),(22,23),(19,23),(18,22),(7,11),(6,10),(5,6),(4,7),(3,9),(1,5),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s686
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q692 : RootFree 64356093691 (inpA 3803) 9 [] := prove_rootFreeS (target := 273157267) (ngoal := 64082936424) (m60 := 0xffffffffffffffffffffffffffffffffffff) (guard := 0x20820820820820) (binit := 0x248e28a28a28a0) (lanes := [(55629843699,9),(29444015835,7),(29451091995,7),(46182173419,7),(62159588985,7),(63250108090,7),(63265312384,7),(62292233914,6),(11814044363,5)]) (by decide +kernel) (bc t674 (bc t675 (bc t676 (bc t680 (bc t681 (bc t682 (bc t683 (bc t690 (bc t691 ball_nil))))))))) (by decide +kernel)
lemma s693 : SubRefuteFrom 64356093691 (inpA 3803) 9 := subRefuteFrom_of_rootFree q692
lemma t694 : SubRefuteFrom 64356093691 (inpA 3807) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s693
lemma t695 : SubRefuteFrom 29451202587 (inpA 3807) 8 := transportA [(31,33),(30,34),(29,30),(23,31),(18,25),(17,33),(13,21),(12,27),(5,34),(3,16),(1,22),(0,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s96
lemma t696 : SubRefuteFrom 46182349547 (inpA 3807) 8 := transportA [(31,34),(27,28),(23,29),(21,28),(19,27),(18,24),(13,16),(7,10),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s661
lemma t697 : SubRefuteFrom 55629843699 (inpA 3807) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s673
lemma t698 : SubRefuteFrom 63250345658 (inpA 3807) 8 := transportA [(33,34),(31,33),(29,35),(28,34),(27,33),(25,34),(24,29),(23,31),(22,28),(21,27),(19,25),(18,25),(17,33),(16,27),(13,16),(12,27),(11,19),(10,18),(9,12),(7,28),(5,34),(4,10),(3,16),(1,4),(0,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s96
lemma t699 : SubRefuteFrom 63265549952 (inpA 3807) 8 := transportA [(31,34),(29,35),(27,33),(25,31),(24,29),(23,31),(22,28),(18,25),(17,33),(16,22),(13,21),(12,27),(11,16),(10,16),(9,22),(7,28),(5,34),(4,10),(3,16),(1,22),(0,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s96
lemma t700 : SubRefuteFrom 53448281201 (inpA 3807) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s669
lemma t701 : SubRefuteFrom 29451091995 (inpA 1755) 6 := transportA [(31,33),(30,34),(29,30),(23,31),(21,27),(18,25),(17,33),(16,34),(13,21),(12,27),(5,34),(3,5),(1,22),(0,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s81
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q702 : RootFree 29451093723 (inpA 1755) 7 [] := prove_rootFreeS (target := 273155219) (ngoal := 29177938504) (m60 := 0xffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(29451091995,7)]) (by decide +kernel) (bc t701 ball_nil) (by decide +kernel)
lemma s703 : SubRefuteFrom 29451093723 (inpA 1755) 7 := subRefuteFrom_of_rootFree q702
lemma t704 : SubRefuteFrom 29451093723 (inpA 3807) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s703
lemma t705 : SubRefuteFrom 63265312442 (inpA 3807) 7 := transportA [(30,35),(24,29),(18,23),(6,11),(5,11),(4,10),(3,9),(1,7),(0,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s703
abbrev L706 : List (ℕ × ℕ) := [(64340868859,10),(64356093691,10),(29451202587,9),(46182349547,9),(55629843699,9),(63250345658,9),(63265549952,9),(53448281201,8),(29451093723,8),(63265312442,8)]
abbrev I706 : List W := mkInpwA 64356335355 273190035 L706 (inpA 3807)
abbrev f706 (k : ℕ) (s : St) : Bool := !noptF 64356335355 273190035 64083145320 0xffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820 k s.ls s.pz s.ws
abbrev r706 : List St := (I706.sublists.filter (fun l => reqIn 64356335355 [] l && okRoot 0xffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820 0x8e38e28a28a2861 11 l)).map (fun l => ⟨0, Nat.sub 0x8e38e28a28a2861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c706 : checkNodeS 64356335355 273190035 64083145320 0xffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820 0x8e38e28a28a2861 11 L706 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o706_0 : ((r706).take 5).all (f706 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o706_1 : ((r706).drop 5).all (f706 11) = true := by decide +kernel
lemma o706 : (r706).all (f706 11) = true := all_first (r706) (f706 11) 5 o706_0 o706_1
lemma q706 : RootFree 64356335355 (inpA 3807) 11 [] := prove_rootFreeS c706 (bc t666 (bc t694 (bc t695 (bc t696 (bc t697 (bc t698 (bc t699 (bc t700 (bc t704 (bc t705 ball_nil)))))))))) o706
lemma t707 : SubRefuteFrom 178923 (inpA 2639) 7 := transportA [(14,17),(8,11),(2,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s484
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q708 : RootFree 9177315 (inpA 2123) 4 [] := prove_rootFreeS (target := 526467) (ngoal := 8650848) (m60 := 1048575) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s709 : SubRefuteFrom 9177315 (inpA 2123) 4 := subRefuteFrom_of_rootFree q708
lemma t710 : SubRefuteFrom 9177315 (inpA 2635) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s709
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q711 : RootFree 11274987 (inpA 2635) 6 [] := prove_rootFreeS (target := 526467) (ngoal := 10748520) (m60 := 34359738367) (guard := 32) (binit := 33) (lanes := [(9177315,5)]) (by decide +kernel) (bc t710 ball_nil) (by decide +kernel)
lemma s712 : SubRefuteFrom 11274987 (inpA 2635) 6 := subRefuteFrom_of_rootFree q711
lemma t713 : SubRefuteFrom 11274987 (inpA 2639) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s712
lemma t714 : SubRefuteFrom 2928640 (inpA 2639) 4 := transportA [(18,21),(17,18),(13,18),(11,19),(9,21),(6,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s32
lemma t715 : SubRefuteFrom 11182080 (inpA 2639) 4 := transportA [(19,21),(17,23),(13,23),(12,17),(11,19),(9,21),(6,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q716 : RootFree 11451115 (inpA 2639) 8 [] := prove_rootFreeS (target := 559235) (ngoal := 10891880) (m60 := 0xfffffffffffffff) (guard := 8521760) (binit := 9320544) (lanes := [(178923,8),(11274987,7),(2928640,5),(11182080,5)]) (by decide +kernel) (bc t707 (bc t713 (bc t714 (bc t715 ball_nil)))) (by decide +kernel)
lemma s717 : SubRefuteFrom 11451115 (inpA 2639) 8 := subRefuteFrom_of_rootFree q716
lemma t718 : SubRefuteFrom 11451115 (inpA 2655) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s717
lemma t719 : SubRefuteFrom 721599211 (inpA 2655) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s503
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q720 : RootFree 732871403 (inpA 2655) 9 [] := prove_rootFreeS (target := 559235) (ngoal := 732312168) (m60 := 0xfffffffffffffffffffff) (guard := 2080) (binit := 2080) (lanes := [(11451115,9),(721599211,9)]) (by decide +kernel) (bc t718 (bc t719 ball_nil)) (by decide +kernel)
lemma s721 : SubRefuteFrom 732871403 (inpA 2655) 9 := subRefuteFrom_of_rootFree q720
lemma t722 : SubRefuteFrom 732871403 (inpA 3679) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s721
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q723 : RootFree 1005567739 (inpA 3679) 10 [] := prove_rootFreeS (target := 273190035) (ngoal := 732377704) (m60 := 0x3fffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(732871403,10)]) (by decide +kernel) (bc t722 ball_nil) (by decide +kernel)
lemma t724 : SubRefuteFrom 45771 (inpA 2759) 5 := transportA [(25,28),(22,28),(19,28),(16,28),(13,28),(12,28),(9,27),(7,25),(6,22),(3,21),(1,19),(0,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s84
lemma t725 : SubRefuteFrom 174762 (inpA 2759) 5 := transportA [(21,25),(19,27),(17,28),(16,17),(13,17),(11,27),(9,25),(7,22),(5,21),(3,19),(1,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s84
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q726 : RootFree 178923 (inpA 2759) 6 [] := prove_rootFreeS (target := 34947) (ngoal := 143976) (m60 := 34359738367) (guard := 2080) (binit := 2080) (lanes := [(45771,6),(174762,6)]) (by decide +kernel) (bc t724 (bc t725 ball_nil)) (by decide +kernel)
lemma s727 : SubRefuteFrom 178923 (inpA 2759) 6 := subRefuteFrom_of_rootFree q726
lemma t728 : SubRefuteFrom 178923 (inpA 2767) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s727
lemma t729 : SubRefuteFrom 2928651 (inpA 2767) 5 := transportA [(27,28),(25,28),(21,25),(19,27),(18,28),(16,27),(13,27),(12,27),(3,25),(1,22),(0,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s84
lemma t730 : SubRefuteFrom 11184768 (inpA 2767) 5 := transportA [(25,28),(23,28),(22,27),(21,22),(19,25),(17,27),(16,17),(13,17),(11,25),(9,22),(7,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s84
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q731 : RootFree 11451115 (inpA 2767) 7 [] := prove_rootFreeS (target := 559235) (ngoal := 10891880) (m60 := 0xfffffffffffffff) (guard := 133152) (binit := 137312) (lanes := [(178923,7),(2928651,6),(11184768,6)]) (by decide +kernel) (bc t728 (bc t729 (bc t730 ball_nil))) (by decide +kernel)
lemma s732 : SubRefuteFrom 11451115 (inpA 2767) 7 := subRefuteFrom_of_rootFree q731
lemma t733 : SubRefuteFrom 11451115 (inpA 3791) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s732
lemma t734 : SubRefuteFrom 15179385 (inpA 3791) 7 := transportA [(19,22),(13,16),(7,10),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s732
lemma t735 : SubRefuteFrom 178923 (inpA 3783) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s727
lemma t736 : SubRefuteFrom 237177 (inpA 3783) 6 := transportA [(13,16),(7,10),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s727
lemma t737 : SubRefuteFrom 106522 (inpA 3783) 3 := transportA [(27,32),(16,33),(14,26),(13,32),(4,27),(3,26),(1,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s176
lemma t738 : SubRefuteFrom 108160 (inpA 3783) 3 := transportA [(27,32),(16,33),(14,26),(13,32),(10,27),(9,26),(7,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s176
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q739 : RootFree 245499 (inpA 3783) 7 [] := prove_rootFreeS (target := 35987) (ngoal := 209512) (m60 := 0xffffffffffffff) (guard := 8521760) (binit := 9320480) (lanes := [(178923,7),(237177,7),(106522,4),(108160,4)]) (by decide +kernel) (bc t735 (bc t736 (bc t737 (bc t738 ball_nil)))) (by decide +kernel)
lemma s740 : SubRefuteFrom 245499 (inpA 3783) 7 := subRefuteFrom_of_rootFree q739
lemma t741 : SubRefuteFrom 245499 (inpA 3791) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s740
lemma t742 : SubRefuteFrom 6656025 (inpA 1741) 5 := transportA [(25,28),(22,25),(21,27),(19,27),(18,28),(13,27),(12,27),(4,25),(3,19),(0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s84
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q743 : RootFree 7188507 (inpA 1741) 5 [] := prove_rootFreeS (target := 4751379) (ngoal := 2437128) (m60 := 68719476735) (guard := 32) (binit := 31) (lanes := [(6656025,6)]) (by decide +kernel) (bc t742 ball_nil) (by decide +kernel)
lemma s744 : SubRefuteFrom 7188507 (inpA 1741) 5 := subRefuteFrom_of_rootFree q743
lemma t745 : SubRefuteFrom 7188507 (inpA 3791) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s744
lemma t746 : SubRefuteFrom 15445632 (inpA 3791) 5 := transportA [(18,23),(12,17),(10,11),(9,11),(7,11),(4,10),(3,9),(1,7),(0,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s744
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q747 : RootFree 13372659 (inpA 3275) 4 [] := prove_rootFreeS (target := 4721811) (ngoal := 8650848) (m60 := 4294967295) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s748 : SubRefuteFrom 13372659 (inpA 3275) 4 := subRefuteFrom_of_rootFree q747
lemma t749 : SubRefuteFrom 13372659 (inpA 3791) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s748
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q750 : RootFree 15711995 (inpA 3791) 8 [] := prove_rootFreeS (target := 4754579) (ngoal := 10957416) (m60 := 0x7ffffffffffffffffffffffff) (guard := 34905131040) (binit := 38160435232) (lanes := [(11451115,8),(15179385,8),(245499,8),(7188507,6),(15445632,6),(13372659,5)]) (by decide +kernel) (bc t733 (bc t734 (bc t741 (bc t745 (bc t746 (bc t749 ball_nil)))))) (by decide +kernel)
lemma s751 : SubRefuteFrom 15711995 (inpA 3791) 8 := subRefuteFrom_of_rootFree q750
lemma t752 : SubRefuteFrom 15711995 (inpA 3807) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s751
lemma t753 : SubRefuteFrom 11451115 (inpA 2783) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s732
lemma t754 : SubRefuteFrom 145635 (inpA 2255) 4 := transportA [(32,33),(28,33),(27,33),(26,34),(17,34),(13,33),(12,32),(11,28),(7,27),(6,26),(5,11),(4,11),(3,17),(2,5),(1,3),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s164
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q755 : RootFree 9320675 (inpA 2255) 5 [] := prove_rootFreeS (target := 526467) (ngoal := 8794208) (m60 := 34359738367) (guard := 32) (binit := 32) (lanes := [(145635,5)]) (by decide +kernel) (bc t754 ball_nil) (by decide +kernel)
lemma s756 : SubRefuteFrom 9320675 (inpA 2255) 5 := subRefuteFrom_of_rootFree q755
lemma t757 : SubRefuteFrom 9320675 (inpA 2271) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s756
lemma t758 : SubRefuteFrom 596379875 (inpA 2271) 5 := transportA [(17,29),(13,25),(12,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s756
lemma t759 : SubRefuteFrom 587204835 (inpA 2263) 4 := transportA [(32,33),(29,34),(28,33),(27,33),(26,29),(25,33),(24,32),(11,28),(7,27),(6,26),(5,11),(4,11),(3,29),(2,5),(1,3),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s164
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q760 : RootFree 587348195 (inpA 2263) 4 [] := prove_rootFreeS (target := 2179) (ngoal := 587346016) (m60 := 4294967295) (guard := 32) (binit := 31) (lanes := [(587204835,5)]) (by decide +kernel) (bc t759 ball_nil) (by decide +kernel)
lemma s761 : SubRefuteFrom 587348195 (inpA 2263) 4 := subRefuteFrom_of_rootFree q760
lemma t762 : SubRefuteFrom 587348195 (inpA 2271) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s761
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q763 : RootFree 596520995 (inpA 2269) 3 [] := prove_rootFreeS (target := 524291) (ngoal := 595996704) (m60 := 134217727) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s764 : SubRefuteFrom 596520995 (inpA 2269) 3 := subRefuteFrom_of_rootFree q763
lemma t765 : SubRefuteFrom 596520995 (inpA 2271) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s764
lemma t766 : SubRefuteFrom 596523200 (inpA 2271) 3 := transportA [(24,29),(18,23),(12,17),(6,11),(5,6),(1,7),(0,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s764
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q767 : RootFree 596523235 (inpA 2271) 6 [] := prove_rootFreeS (target := 526467) (ngoal := 595996768) (m60 := 0x3ffffffffffff) (guard := 545392672) (binit := 579475488) (lanes := [(9320675,6),(596379875,6),(587348195,5),(596520995,4),(596523200,4)]) (by decide +kernel) (bc t757 (bc t758 (bc t762 (bc t765 (bc t766 ball_nil))))) (by decide +kernel)
lemma s768 : SubRefuteFrom 596523235 (inpA 2271) 6 := subRefuteFrom_of_rootFree q767
lemma t769 : SubRefuteFrom 596523235 (inpA 2783) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s768
lemma t770 : SubRefuteFrom 2928651 (inpA 733) 5 := transportA [(27,28),(25,28),(21,25),(19,27),(18,28),(16,27),(13,27),(12,27),(3,25),(1,22),(0,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s84
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q771 : RootFree 187478027 (inpA 733) 5 [] := prove_rootFreeS (target := 557059) (ngoal := 186920968) (m60 := 4294967295) (guard := 32) (binit := 31) (lanes := [(2928651,6)]) (by decide +kernel) (bc t770 ball_nil) (by decide +kernel)
lemma s772 : SubRefuteFrom 187478027 (inpA 733) 5 := subRefuteFrom_of_rootFree q771
lemma t773 : SubRefuteFrom 187478027 (inpA 2783) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s772
lemma t774 : SubRefuteFrom 596379875 (inpA 2783) 5 := transportA [(17,29),(13,25),(12,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s756
lemma t775 : SubRefuteFrom 704817834 (inpA 2783) 5 := transportA [(24,29),(19,21),(18,19),(17,21),(12,17),(11,19),(9,18),(7,12),(5,11),(3,9),(1,7),(0,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s772
lemma t776 : SubRefuteFrom 715827840 (inpA 2783) 5 := transportA [(24,29),(18,23),(12,17),(9,11),(7,11),(3,9),(1,7),(0,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s772
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q777 : RootFree 732871403 (inpA 2783) 8 [] := prove_rootFreeS (target := 559235) (ngoal := 732312168) (m60 := 0xfffffffffffffffffffff) (guard := 34905131040) (binit := 37086701664) (lanes := [(11451115,8),(596523235,7),(187478027,6),(596379875,6),(704817834,6),(715827840,6)]) (by decide +kernel) (bc t753 (bc t769 (bc t773 (bc t774 (bc t775 (bc t776 ball_nil)))))) (by decide +kernel)
lemma s778 : SubRefuteFrom 732871403 (inpA 2783) 8 := subRefuteFrom_of_rootFree q777
lemma t779 : SubRefuteFrom 732871403 (inpA 3807) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s778
lemma t780 : SubRefuteFrom 2928651 (inpA 1757) 5 := transportA [(27,28),(25,28),(21,25),(19,27),(18,28),(16,27),(13,27),(12,27),(3,25),(1,22),(0,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s84
lemma t781 : SubRefuteFrom 6656025 (inpA 1757) 5 := transportA [(25,28),(22,25),(21,27),(19,27),(18,28),(13,27),(12,27),(4,25),(3,19),(0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s84
lemma t782 : SubRefuteFrom 419532825 (inpA 1757) 5 := transportA [(24,25),(21,22),(19,22),(13,22),(12,22),(4,21),(3,19),(0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s84
lemma t783 : SubRefuteFrom 436314138 (inpA 1757) 5 := transportA [(4,22),(3,21),(1,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s84
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q784 : RootFree 460173339 (inpA 1757) 7 [] := prove_rootFreeS (target := 273186835) (ngoal := 186986504) (m60 := 0x7fffffffffffffff) (guard := 8521760) (binit := 8788065) (lanes := [(2928651,6),(6656025,6),(419532825,6),(436314138,6)]) (by decide +kernel) (bc t780 (bc t781 (bc t782 (bc t783 ball_nil)))) (by decide +kernel)
lemma s785 : SubRefuteFrom 460173339 (inpA 1757) 7 := subRefuteFrom_of_rootFree q784
lemma t786 : SubRefuteFrom 460173339 (inpA 3805) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s785
lemma t787 : SubRefuteFrom 443129882 (inpA 3741) 5 := transportA [(25,28),(19,22),(18,25),(16,21),(13,16),(12,27),(4,22),(3,16),(1,4),(0,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s744
lemma t788 : SubRefuteFrom 988520448 (inpA 3741) 5 := transportA [(27,28),(25,27),(24,29),(23,27),(22,28),(18,25),(17,22),(16,28),(13,21),(12,27),(3,16),(1,22),(0,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s772
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q789 : RootFree 988520506 (inpA 3741) 6 [] := prove_rootFreeS (target := 273186834) (ngoal := 715333672) (m60 := 0xfffffffffffffff) (guard := 2080) (binit := 2080) (lanes := [(443129882,6),(988520448,6)]) (by decide +kernel) (bc t787 (bc t788 ball_nil)) (by decide +kernel)
lemma s790 : SubRefuteFrom 988520506 (inpA 3741) 6 := subRefuteFrom_of_rootFree q789
lemma t791 : SubRefuteFrom 988520506 (inpA 3805) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s790
lemma t792 : SubRefuteFrom 11448363 (inpA 3805) 5 := transportA [(25,27),(24,27),(23,27),(17,25),(12,21),(5,24),(3,13),(0,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s772
lemma t793 : SubRefuteFrom 956534841 (inpA 3805) 5 := transportA [(27,28),(25,29),(24,29),(21,27),(19,28),(18,24),(17,19),(16,18),(13,16),(12,27),(5,13),(3,16),(1,4),(0,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s772
lemma t794 : SubRefuteFrom 988520448 (inpA 3805) 5 := transportA [(27,28),(25,27),(24,29),(23,27),(22,28),(18,25),(17,22),(16,28),(13,21),(12,27),(3,16),(1,22),(0,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s772
lemma t795 : SubRefuteFrom 852172800 (inpA 3293) 3 := transportA [(33,34),(30,33),(29,34),(27,29),(25,33),(24,25),(23,30),(22,27),(19,24),(17,22),(16,23),(13,19),(4,22),(3,23),(0,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s167
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q796 : RootFree 869216307 (inpA 3293) 5 [] := prove_rootFreeS (target := 273154067) (ngoal := 596062240) (m60 := 0xfffffffffffffff) (guard := 32) (binit := 33) (lanes := [(852172800,4)]) (by decide +kernel) (bc t795 ball_nil) (by decide +kernel)
lemma s797 : SubRefuteFrom 869216307 (inpA 3293) 5 := subRefuteFrom_of_rootFree q796
lemma t798 : SubRefuteFrom 869216307 (inpA 3805) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s797
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q799 : RootFree 869007411 (inpA 3289) 4 [] := prove_rootFreeS (target := 273154067) (ngoal := 595853344) (m60 := 68719476735) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s800 : SubRefuteFrom 869007411 (inpA 3289) 4 := subRefuteFrom_of_rootFree q799
lemma t801 : SubRefuteFrom 869007411 (inpA 3805) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s800
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q802 : RootFree 1005563963 (inpA 3805) 8 [] := prove_rootFreeS (target := 273186835) (ngoal := 732377128) (m60 := 0x7ffffffffffffffffffffff) (guard := 0x20820820820) (binit := 0x238a28a2860) (lanes := [(460173339,8),(988520506,7),(11448363,6),(956534841,6),(988520448,6),(869216307,6),(869007411,5)]) (by decide +kernel) (bc t786 (bc t791 (bc t792 (bc t793 (bc t794 (bc t798 (bc t801 ball_nil))))))) (by decide +kernel)
lemma s803 : SubRefuteFrom 1005563963 (inpA 3805) 8 := subRefuteFrom_of_rootFree q802
lemma t804 : SubRefuteFrom 1005563963 (inpA 3807) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s803
lemma t805 : SubRefuteFrom 1005567680 (inpA 3807) 8 := transportA [(24,29),(18,23),(12,17),(6,11),(5,6),(4,10),(3,9),(1,7),(0,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s803
lemma t806 : SubRefuteFrom 15179385 (inpA 3807) 7 := transportA [(19,22),(13,16),(7,10),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s732
lemma t807 : SubRefuteFrom 460173339 (inpA 3807) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s785
lemma t808 : SubRefuteFrom 956538489 (inpA 3807) 7 := transportA [(27,28),(23,29),(21,27),(19,28),(18,24),(13,16),(7,10),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s732
lemma t809 : SubRefuteFrom 988524160 (inpA 3807) 7 := transportA [(24,29),(18,23),(12,17),(10,11),(9,11),(7,11),(4,10),(3,9),(1,7),(0,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s785
lemma t810 : SubRefuteFrom 822287473 (inpA 3287) 5 := transportA [(23,29),(19,28),(18,24),(13,16),(7,10),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s756
lemma t811 : SubRefuteFrom 587204835 (inpA 3283) 4 := transportA [(32,33),(29,34),(28,33),(27,33),(26,29),(25,33),(24,32),(11,28),(7,27),(6,26),(5,11),(4,11),(3,29),(2,5),(1,3),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s164
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q812 : RootFree 855641331 (inpA 3283) 5 [] := prove_rootFreeS (target := 268438675) (ngoal := 587202656) (m60 := 34359738367) (guard := 32) (binit := 32) (lanes := [(587204835,5)]) (by decide +kernel) (bc t811 ball_nil) (by decide +kernel)
lemma s813 : SubRefuteFrom 855641331 (inpA 3283) 5 := subRefuteFrom_of_rootFree q812
lemma t814 : SubRefuteFrom 855641331 (inpA 3287) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s813
lemma t815 : SubRefuteFrom 587348195 (inpA 3287) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s761
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q816 : RootFree 855850227 (inpA 3287) 6 [] := prove_rootFreeS (target := 268438675) (ngoal := 587411552) (m60 := 0x7fffffffffffffff) (guard := 133152) (binit := 137248) (lanes := [(822287473,6),(855641331,6),(587348195,5)]) (by decide +kernel) (bc t810 (bc t814 (bc t815 ball_nil))) (by decide +kernel)
lemma s817 : SubRefuteFrom 855850227 (inpA 3287) 6 := subRefuteFrom_of_rootFree q816
lemma t818 : SubRefuteFrom 855850227 (inpA 3807) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s817
abbrev L819 : List (ℕ × ℕ) := [(15711995,9),(732871403,9),(1005563963,9),(1005567680,9),(15179385,8),(460173339,8),(956538489,8),(988524160,8),(855850227,7)]
abbrev I819 : List W := mkInpwA 1005567739 273190035 L819 (inpA 3807)
abbrev f819 (k : ℕ) (s : St) : Bool := !noptF 1005567739 273190035 732377704 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820820 k s.ls s.pz s.ws
abbrev r819 : List St := (I819.sublists.filter (fun l => reqIn 1005567739 [2181570690] l && okRoot 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820820 0x238a28a2861861 10 l)).map (fun l => ⟨0, Nat.sub 0x238a28a2861861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c819 : checkNodeS 1005567739 273190035 732377704 0x3fffffffffffffffffffffffffffffffffffff 0x20820820820820 0x238a28a2861861 10 L819 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o819_0 : ((r819).take 18).all (f819 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o819_1 : ((r819).drop 18).all (f819 10) = true := by decide +kernel
lemma o819 : (r819).all (f819 10) = true := all_first (r819) (f819 10) 18 o819_0 o819_1
lemma q819 : RootFree 1005567739 (inpA 3807) 10 [2181570690] := prove_rootFreeS c819 (bc t752 (bc t779 (bc t804 (bc t805 (bc t806 (bc t807 (bc t808 (bc t809 (bc t818 ball_nil))))))))) o819
lemma q820 : RootFree 1005567739 (inpA 3807) 10 [] := rootFree_split 2181570690 (by decide +kernel) q723 q819
lemma s821 : SubRefuteFrom 1005567739 (inpA 3807) 10 := subRefuteFrom_of_rootFree q820
lemma t822 : SubRefuteFrom 1005567739 (inpA 3839) 10 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s821
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q823 : RootFree 64356335355 (inpA 3839) 11 [67645734912] := prove_rootFreeS (target := 273190035) (ngoal := 64083145320) (m60 := 0xffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(1005567739,11)]) (by decide +kernel) (bc t822 ball_nil) (by decide +kernel)
lemma q824 : RootFree 64356335355 (inpA 3839) 11 [] := rootFree_split 67645734912 (by decide +kernel) q706 q823
lemma s825 : SubRefuteFrom 64356335355 (inpA 3839) 11 := subRefuteFrom_of_rootFree q824
lemma t826 : SubRefuteFrom 64356335355 (inpA 4095) 11 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s825
lemma t827 : SubRefuteFrom 65514495869 (inpA 3959) 10 := transportA [(18,35),(17,21),(12,33),(11,22),(9,16),(6,34),(5,20),(4,8),(3,14),(0,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s157
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q828 : RootFree 66537906045 (inpA 3959) 11 [] := prove_rootFreeS (target := 4634742033) (ngoal := 61903164012) (m60 := 0xffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(65514495869,11)]) (by decide +kernel) (bc t827 ball_nil) (by decide +kernel)
lemma t829 : SubRefuteFrom 31625170973 (inpA 3941) 8 := transportA [(32,34),(30,32),(27,33),(26,32),(25,30),(24,30),(16,34),(13,27),(12,33),(9,16),(8,26),(7,28),(6,34),(4,26),(3,14),(1,26),(0,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s494
lemma t830 : SubRefuteFrom 65431388220 (inpA 3941) 8 := transportA [(29,35),(28,32),(27,33),(26,28),(25,29),(24,34),(17,33),(16,26),(14,28),(13,27),(12,16),(11,32),(9,14),(7,26),(6,28),(5,34),(4,28),(3,16),(2,4),(1,28),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s503
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q831 : RootFree 66521911357 (inpA 3941) 9 [] := prove_rootFreeS (target := 4630544401) (ngoal := 61891366956) (m60 := 0xfffffffffffffffffffff) (guard := 2080) (binit := 2080) (lanes := [(31625170973,9),(65431388220,9)]) (by decide +kernel) (bc t829 (bc t830 ball_nil)) (by decide +kernel)
lemma s832 : SubRefuteFrom 66521911357 (inpA 3941) 9 := subRefuteFrom_of_rootFree q831
lemma t833 : SubRefuteFrom 66521911357 (inpA 3943) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s832
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q834 : RootFree 66521915261 (inpA 3943) 10 [] := prove_rootFreeS (target := 4630547729) (ngoal := 61891367532) (m60 := 0xffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(66521911357,10)]) (by decide +kernel) (bc t833 ball_nil) (by decide +kernel)
lemma t835 : SubRefuteFrom 31138633565 (inpA 3959) 8 := transportA [(10,28),(9,27),(8,26),(6,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s183
lemma t836 : SubRefuteFrom 889195893 (inpA 3415) 6 := transportA [(26,28),(25,29),(24,26),(22,28),(20,24),(19,26),(18,29),(11,22),(10,20),(8,19),(6,18),(5,8),(4,10),(2,6),(1,8),(0,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s254
lemma t837 : SubRefuteFrom 620910949 (inpA 3415) 5 := transportA [(27,29),(25,26),(21,24),(19,26),(18,29),(17,21),(15,18),(14,19),(13,15),(12,13),(11,18),(8,15),(6,13),(5,6),(3,6),(2,8),(1,8),(0,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s772
lemma t838 : SubRefuteFrom 203889 (inpA 3415) 4 := transportA [(33,34),(32,34),(28,33),(27,33),(26,28),(17,34),(16,33),(12,32),(11,28),(10,27),(6,26),(5,17),(4,11),(3,17),(2,5),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s164
lemma t839 : SubRefuteFrom 352407573 (inpA 3415) 4 := transportA [(27,33),(24,34),(16,33),(14,32),(12,27),(4,26),(3,14),(0,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s164
lemma t840 : SubRefuteFrom 872631604 (inpA 3415) 4 := transportA [(28,29),(26,29),(25,29),(24,28),(23,28),(22,28),(19,26),(17,24),(16,23),(14,22),(11,19),(10,18),(8,28),(5,16),(4,10),(2,4),(1,28),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s800
lemma t841 : SubRefuteFrom 822287424 (inpA 3415) 3 := transportA [(33,34),(30,33),(29,34),(27,29),(24,29),(17,33),(16,30),(12,27),(10,11),(6,11),(4,10),(3,6),(0,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s167
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q842 : RootFree 889412981 (inpA 3415) 7 [] := prove_rootFreeS (target := 335547665) (ngoal := 553865316) (m60 := 0x7fffffffffffffff) (guard := 34905131040) (binit := 38160443488) (lanes := [(889195893,7),(620910949,6),(203889,5),(352407573,5),(872631604,5),(822287424,4)]) (by decide +kernel) (bc t836 (bc t837 (bc t838 (bc t839 (bc t840 (bc t841 ball_nil)))))) (by decide +kernel)
lemma s843 : SubRefuteFrom 889412981 (inpA 3415) 7 := subRefuteFrom_of_rootFree q842
lemma t844 : SubRefuteFrom 889412981 (inpA 3447) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s843
lemma t845 : SubRefuteFrom 22548579669 (inpA 3427) 5 := transportA [(10,28),(8,26),(6,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s161
lemma t846 : SubRefuteFrom 39728449893 (inpA 3427) 5 := transportA [(32,35),(30,35),(28,32),(27,30),(25,35),(21,22),(19,22),(15,16),(13,16),(11,22),(8,21),(6,19),(5,16),(2,15),(0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s84
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q847 : RootFree 56908320117 (inpA 3427) 6 [] := prove_rootFreeS (target := 4294970641) (ngoal := 52613349476) (m60 := 68719476735) (guard := 2080) (binit := 2080) (lanes := [(22548579669,6),(39728449893,6)]) (by decide +kernel) (bc t845 (bc t846 ball_nil)) (by decide +kernel)
lemma s848 : SubRefuteFrom 56908320117 (inpA 3427) 6 := subRefuteFrom_of_rootFree q847
lemma t849 : SubRefuteFrom 56908320117 (inpA 3447) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s848
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q850 : RootFree 57797729653 (inpA 3447) 8 [] := prove_rootFreeS (target := 4630514961) (ngoal := 53167214692) (m60 := 0xffffffffffffffffffffffff) (guard := 2080) (binit := 2144) (lanes := [(889412981,8),(56908320117,7)]) (by decide +kernel) (bc t844 (bc t849 ball_nil)) (by decide +kernel)
lemma s851 : SubRefuteFrom 57797729653 (inpA 3447) 8 := subRefuteFrom_of_rootFree q850
lemma t852 : SubRefuteFrom 57797729653 (inpA 3959) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s851
lemma t853 : SubRefuteFrom 62159822457 (inpA 3959) 8 := transportA [(34,35),(29,35),(28,30),(27,33),(25,34),(24,30),(23,29),(21,27),(19,28),(18,24),(13,16),(7,10),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s778
lemma t854 : SubRefuteFrom 31625170973 (inpA 3957) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s183
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q855 : RootFree 66521911357 (inpA 3957) 8 [] := prove_rootFreeS (target := 4630544401) (ngoal := 61891366956) (m60 := 0xfffffffffffffffffffff) (guard := 32) (binit := 31) (lanes := [(31625170973,9)]) (by decide +kernel) (bc t854 ball_nil) (by decide +kernel)
lemma s856 : SubRefuteFrom 66521911357 (inpA 3957) 8 := subRefuteFrom_of_rootFree q855
lemma t857 : SubRefuteFrom 66521911357 (inpA 3959) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s856
lemma t858 : SubRefuteFrom 1006882620 (inpA 3959) 7 := transportA [(28,29),(26,28),(25,26),(24,28),(22,28),(21,27),(19,26),(18,29),(17,22),(14,21),(13,14),(12,17),(11,19),(10,18),(9,13),(8,12),(5,8),(4,10),(3,9),(2,11),(1,8),(0,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s785
lemma t859 : SubRefuteFrom 39728449893 (inpA 2919) 5 := transportA [(32,35),(30,35),(28,32),(27,30),(25,35),(21,22),(19,22),(15,16),(13,16),(11,22),(8,21),(6,19),(5,16),(2,15),(0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s84
lemma t860 : SubRefuteFrom 47244823296 (inpA 2919) 5 := transportA [(32,35),(28,32),(27,33),(25,35),(17,22),(16,21),(14,21),(13,17),(11,19),(9,16),(8,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s84
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q861 : RootFree 48318569325 (inpA 2919) 7 [] := prove_rootFreeS (target := 4295002369) (ngoal := 44023566956) (m60 := 0x7fffffffffffff) (guard := 2080) (binit := 2145) (lanes := [(39728449893,6),(47244823296,6)]) (by decide +kernel) (bc t859 (bc t860 ball_nil)) (by decide +kernel)
lemma s862 : SubRefuteFrom 48318569325 (inpA 2919) 7 := subRefuteFrom_of_rootFree q861
lemma t863 : SubRefuteFrom 48318569325 (inpA 3959) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s862
lemma t864 : SubRefuteFrom 64424759100 (inpA 3959) 7 := transportA [(33,34),(32,34),(23,35),(21,33),(19,32),(18,34),(17,33),(14,16),(13,14),(12,16),(11,32),(9,14),(8,10),(7,8),(6,10),(5,34),(4,10),(3,16),(2,4),(1,10),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s732
lemma t865 : SubRefuteFrom 65431392000 (inpA 3959) 7 := transportA [(34,35),(32,33),(29,32),(28,32),(27,33),(26,29),(25,34),(24,35),(22,26),(21,27),(19,28),(18,29),(16,17),(14,17),(13,16),(12,17),(9,10),(8,11),(4,8),(3,9),(1,10),(0,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s785
lemma t866 : SubRefuteFrom 889195893 (inpA 3959) 6 := transportA [(26,28),(25,29),(24,26),(22,28),(20,24),(19,26),(18,29),(11,22),(10,20),(8,19),(6,18),(5,8),(4,10),(2,6),(1,8),(0,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s254
lemma t867 : SubRefuteFrom 56908320117 (inpA 3959) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s848
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q868 : RootFree 66521915261 (inpA 3959) 10 [1056964608] := prove_rootFreeS (target := 4630547729) (ngoal := 61891367532) (m60 := 0xffffffffffffffffffffffffffffffffffff) (guard := 0x820820820820820) (binit := 0x8e38a28a2861861) (lanes := [(31138633565,9),(57797729653,9),(62159822457,9),(66521911357,9),(1006882620,8),(48318569325,8),(64424759100,8),(65431392000,8),(889195893,7),(56908320117,7)]) (by decide +kernel) (bc t835 (bc t852 (bc t853 (bc t857 (bc t858 (bc t863 (bc t864 (bc t865 (bc t866 (bc t867 ball_nil)))))))))) (by decide +kernel)
lemma q869 : RootFree 66521915261 (inpA 3959) 10 [] := rootFree_split 1056964608 (by decide +kernel) q834 q868
lemma s870 : SubRefuteFrom 66521915261 (inpA 3959) 10 := subRefuteFrom_of_rootFree q869
lemma t871 : SubRefuteFrom 66521915261 (inpA 3967) 10 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s870
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q872 : RootFree 66537906045 (inpA 3967) 11 [16515072] := prove_rootFreeS (target := 4634742033) (ngoal := 61903164012) (m60 := 0xffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(66521915261,11)]) (by decide +kernel) (bc t871 ball_nil) (by decide +kernel)
lemma q873 : RootFree 66537906045 (inpA 3967) 11 [] := rootFree_split 16515072 (by decide +kernel) q828 q872
lemma s874 : SubRefuteFrom 66537906045 (inpA 3967) 11 := subRefuteFrom_of_rootFree q873
lemma t875 : SubRefuteFrom 66537906045 (inpA 4095) 11 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s874
lemma t876 : SubRefuteFrom 374865920 (inpA 1456) 4 := transportA [(20,25),(8,28),(7,22)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s431
lemma t877 : SubRefuteFrom 6444023808 (inpA 1456) 3 := transportA [(19,32),(11,19),(6,31),(5,20),(0,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
lemma t878 : SubRefuteFrom 21480079360 (inpA 1456) 3 := transportA [(32,34),(22,32),(20,32),(11,22),(6,34),(5,20),(0,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q879 : RootFree 23997186048 (inpA 1456) 6 [] := prove_rootFreeS (target := 4635230208) (ngoal := 19361955840) (m60 := 1048575) (guard := 133152) (binit := 141473) (lanes := [(374865920,5),(6444023808,4),(21480079360,4)]) (by decide +kernel) (bc t876 (bc t877 (bc t878 ball_nil))) (by decide +kernel)
lemma s880 : SubRefuteFrom 23997186048 (inpA 1456) 6 := subRefuteFrom_of_rootFree q879
lemma t881 : SubRefuteFrom 23997186048 (inpA 1520) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s880
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q882 : RootFree 25087967232 (inpA 1520) 7 [] := prove_rootFreeS (target := 4635230208) (ngoal := 20452737024) (m60 := 34359738367) (guard := 32) (binit := 32) (lanes := [(23997186048,7)]) (by decide +kernel) (bc t881 ball_nil) (by decide +kernel)
lemma s883 : SubRefuteFrom 25087967232 (inpA 1520) 7 := subRefuteFrom_of_rootFree q882
lemma t884 : SubRefuteFrom 25087967232 (inpA 1522) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s883
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q885 : RootFree 25087968704 (inpA 1522) 8 [] := prove_rootFreeS (target := 4635231616) (ngoal := 20452737088) (m60 := 0xffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(25087967232,8)]) (by decide +kernel) (bc t884 ball_nil) (by decide +kernel)
lemma s886 : SubRefuteFrom 25087968704 (inpA 1522) 8 := subRefuteFrom_of_rootFree q885
lemma t887 : SubRefuteFrom 25087968704 (inpA 2035) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s886
lemma t888 : SubRefuteFrom 32723437440 (inpA 2035) 8 := transportA [(30,33),(24,27),(18,21),(6,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s886
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q889 : RootFree 33814218719 (inpA 2035) 10 [] := prove_rootFreeS (target := 4635231635) (ngoal := 29178987084) (m60 := 0x3ffffffffffffffffffffffffffffffffffffff) (guard := 2080) (binit := 2145) (lanes := [(25087968704,9),(32723437440,9)]) (by decide +kernel) (bc t887 (bc t888 ball_nil)) (by decide +kernel)
lemma t890 : SubRefuteFrom 32715573150 (inpA 1523) 7 := transportA [(30,33),(24,27),(20,22),(19,22),(18,19),(9,22),(6,9),(4,20),(3,19),(2,18),(1,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s579
lemma t891 : SubRefuteFrom 251659215 (inpA 1523) 6 := transportA [(32,34),(31,34),(29,32),(28,29),(27,35),(26,31),(25,28),(24,34),(20,22),(9,32),(8,31),(7,29),(6,28),(3,23),(2,22),(1,20),(0,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s206
lemma t892 : SubRefuteFrom 16106128335 (inpA 1523) 6 := transportA [(33,35),(31,34),(30,34),(26,28),(20,22),(9,29),(8,28),(7,26),(6,25),(3,23),(2,22),(1,20),(0,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s206
lemma t893 : SubRefuteFrom 31138514781 (inpA 1523) 6 := transportA [(33,35),(30,31),(28,29),(22,23),(10,29),(9,28),(8,26),(6,25),(4,23),(3,22),(2,20),(0,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s206
lemma t894 : SubRefuteFrom 32715571230 (inpA 1523) 6 := transportA [(33,35),(27,29),(22,23),(4,23),(3,22),(2,20),(1,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s206
lemma t895 : SubRefuteFrom 29444015835 (inpA 1523) 6 := transportA [(33,34),(31,33),(30,31),(29,30),(27,30),(23,34),(22,33),(19,31),(18,30),(17,33),(16,34),(13,31),(12,30),(10,17),(9,16),(7,13),(6,12),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s81
lemma t896 : SubRefuteFrom 503318430 (inpA 1523) 5 := transportA [(24,27),(20,22),(19,22),(18,19),(9,22),(6,9),(4,20),(3,19),(2,18),(1,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s574
lemma t897 : SubRefuteFrom 30064772892 (inpA 1443) 4 := transportA [(33,35),(28,29),(22,23),(10,29),(9,28),(8,26),(4,23),(3,22),(2,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s202
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q898 : RootFree 32212256670 (inpA 1443) 5 [] := prove_rootFreeS (target := 4294968722) (ngoal := 27917287948) (m60 := 68719476735) (guard := 32) (binit := 32) (lanes := [(30064772892,5)]) (by decide +kernel) (bc t897 ball_nil) (by decide +kernel)
lemma s899 : SubRefuteFrom 32212256670 (inpA 1443) 5 := subRefuteFrom_of_rootFree q898
lemma t900 : SubRefuteFrom 32212256670 (inpA 1523) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s899
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q901 : RootFree 33806092255 (inpA 1523) 9 [] := prove_rootFreeS (target := 4630513043) (ngoal := 29175579212) (m60 := 0x7ffffffffffffffffffffffff) (guard := 0x820820820820) (binit := 0x8e38a28a28a1) (lanes := [(32715573150,8),(251659215,7),(16106128335,7),(31138514781,7),(32715571230,7),(29444015835,7),(503318430,6),(32212256670,6)]) (by decide +kernel) (bc t890 (bc t891 (bc t892 (bc t893 (bc t894 (bc t895 (bc t896 (bc t900 ball_nil)))))))) (by decide +kernel)
lemma s902 : SubRefuteFrom 33806092255 (inpA 1523) 9 := subRefuteFrom_of_rootFree q901
lemma t903 : SubRefuteFrom 33806092255 (inpA 1531) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s902
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q904 : RootFree 33814218719 (inpA 1531) 10 [16515072] := prove_rootFreeS (target := 4635231635) (ngoal := 29178987084) (m60 := 0x3ffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(33806092255,10)]) (by decide +kernel) (bc t903 ball_nil) (by decide +kernel)
lemma t905 : SubRefuteFrom 25087967255 (inpA 1531) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s281
lemma t906 : SubRefuteFrom 117440967 (inpA 1491) 5 := transportA [(28,30),(26,32),(25,34),(24,28),(8,32),(7,30),(6,28),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s161
lemma t907 : SubRefuteFrom 352322901 (inpA 1491) 4 := transportA [(25,26),(24,25),(22,28),(20,24),(19,26),(10,22),(8,20),(6,19),(4,10),(2,6),(1,8),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s268
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q908 : RootFree 385877463 (inpA 1491) 6 [] := prove_rootFreeS (target := 335545747) (ngoal := 50331716) (m60 := 4294967295) (guard := 2080) (binit := 2144) (lanes := [(117440967,6),(352322901,5)]) (by decide +kernel) (bc t906 (bc t907 ball_nil)) (by decide +kernel)
lemma s909 : SubRefuteFrom 385877463 (inpA 1491) 6 := subRefuteFrom_of_rootFree q908
lemma t910 : SubRefuteFrom 385877463 (inpA 1499) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s909
lemma t911 : SubRefuteFrom 391905303 (inpA 1499) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s254
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q912 : RootFree 391906775 (inpA 1499) 7 [] := prove_rootFreeS (target := 340264339) (ngoal := 51642436) (m60 := 0xfffffffffffffff) (guard := 2080) (binit := 2080) (lanes := [(385877463,7),(391905303,7)]) (by decide +kernel) (bc t910 (bc t911 ball_nil)) (by decide +kernel)
lemma s913 : SubRefuteFrom 391906775 (inpA 1499) 7 := subRefuteFrom_of_rootFree q912
lemma t914 : SubRefuteFrom 391906775 (inpA 1531) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s913
lemma t915 : SubRefuteFrom 117440967 (inpA 1523) 5 := transportA [(28,30),(26,32),(25,34),(24,28),(8,32),(7,30),(6,28),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s161
lemma t916 : SubRefuteFrom 22548579669 (inpA 1523) 5 := transportA [(10,28),(8,26),(6,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s161
lemma t917 : SubRefuteFrom 23991418902 (inpA 1523) 5 := transportA [(30,31),(24,25),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s161
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q918 : RootFree 25081939415 (inpA 1523) 7 [] := prove_rootFreeS (target := 4630513043) (ngoal := 20451426372) (m60 := 0x7fffffffffffffff) (guard := 133152) (binit := 137313) (lanes := [(117440967,6),(22548579669,6),(23991418902,6)]) (by decide +kernel) (bc t915 (bc t916 (bc t917 ball_nil))) (by decide +kernel)
lemma s919 : SubRefuteFrom 25081939415 (inpA 1523) 7 := subRefuteFrom_of_rootFree q918
lemma t920 : SubRefuteFrom 25081939415 (inpA 1531) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s919
lemma t921 : SubRefuteFrom 23997187456 (inpA 1530) 6 := transportA [(32,34),(31,32),(26,32),(24,31),(22,26),(20,26),(19,32),(8,22),(7,28),(6,34),(4,8),(2,20),(1,26),(0,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s909
lemma t922 : SubRefuteFrom 25087967232 (inpA 1530) 6 := transportA [(31,33),(30,31),(25,27),(24,25),(19,20),(18,19),(4,22),(3,18),(2,20),(0,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s170
lemma t923 : SubRefuteFrom 119275968 (inpA 1530) 4 := transportA [(33,34),(32,33),(28,33),(27,34),(26,33),(25,34),(24,33),(20,32),(19,28),(18,27),(8,26),(7,24),(6,25),(4,26),(3,24),(2,25)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s164
lemma t924 : SubRefuteFrom 22554084672 (inpA 1530) 4 := transportA [(30,33),(22,28),(20,27),(18,26),(10,22),(8,18),(6,20),(4,22),(3,18),(2,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s164
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q925 : RootFree 25087968704 (inpA 1530) 7 [] := prove_rootFreeS (target := 4635231616) (ngoal := 20452737088) (m60 := 0xffffffffffffffff) (guard := 8521760) (binit := 9054240) (lanes := [(23997187456,7),(25087967232,7),(119275968,5),(22554084672,5)]) (by decide +kernel) (bc t921 (bc t922 (bc t923 (bc t924 ball_nil)))) (by decide +kernel)
lemma s926 : SubRefuteFrom 25087968704 (inpA 1530) 7 := subRefuteFrom_of_rootFree q925
lemma t927 : SubRefuteFrom 25087968704 (inpA 1531) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s926
lemma t928 : SubRefuteFrom 23997186070 (inpA 1467) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s273
lemma t929 : SubRefuteFrom 23997187456 (inpA 1467) 6 := transportA [(32,34),(31,32),(26,32),(24,31),(22,26),(20,26),(19,32),(8,22),(7,28),(6,34),(4,8),(2,20),(1,26),(0,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s909
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q930 : RootFree 23997187478 (inpA 1467) 7 [] := prove_rootFreeS (target := 4635231634) (ngoal := 19361955844) (m60 := 0x3ffffffffffff) (guard := 2080) (binit := 2080) (lanes := [(23997186070,7),(23997187456,7)]) (by decide +kernel) (bc t928 (bc t929 ball_nil)) (by decide +kernel)
lemma s931 : SubRefuteFrom 23997187478 (inpA 1467) 7 := subRefuteFrom_of_rootFree q930
lemma t932 : SubRefuteFrom 23997187478 (inpA 1531) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s931
lemma t933 : SubRefuteFrom 7518028231 (inpA 1531) 6 := transportA [(34,35),(31,35),(20,34),(18,20),(11,19),(10,20),(7,20),(6,31),(5,20),(4,8),(1,4),(0,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s848
lemma t934 : SubRefuteFrom 22554084693 (inpA 1531) 6 := transportA [(22,35),(20,22),(18,20),(11,22),(6,34),(5,20),(4,8),(0,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s848
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q935 : RootFree 25087968727 (inpA 1531) 9 [] := prove_rootFreeS (target := 4635231635) (ngoal := 20452737092) (m60 := 0x7ffffffffffffffffffffffff) (guard := 0x20820820820) (binit := 0x228a1861860) (lanes := [(25087967255,9),(391906775,8),(25081939415,8),(25087968704,8),(23997187478,8),(7518028231,7),(22554084693,7)]) (by decide +kernel) (bc t905 (bc t914 (bc t920 (bc t927 (bc t932 (bc t933 (bc t934 ball_nil))))))) (by decide +kernel)
lemma s936 : SubRefuteFrom 25087968727 (inpA 1531) 9 := subRefuteFrom_of_rootFree q935
lemma t937 : SubRefuteFrom 25087968727 (inpA 2043) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s936
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q938 : RootFree 33814218719 (inpA 2043) 10 [8726282760, 16515072] := prove_rootFreeS (target := 4635231635) (ngoal := 29178987084) (m60 := 0x3ffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(25087968727,10)]) (by decide +kernel) (bc t937 ball_nil) (by decide +kernel)
lemma q939 : RootFree 33814218719 (inpA 2043) 10 [16515072] := rootFree_split 8726282760 (by decide +kernel) q904 q938
lemma q940 : RootFree 33814218719 (inpA 2043) 10 [] := rootFree_split 16515072 (by decide +kernel) q889 q939
lemma s941 : SubRefuteFrom 33814218719 (inpA 2043) 10 := subRefuteFrom_of_rootFree q940
lemma t942 : SubRefuteFrom 33814218719 (inpA 4091) 10 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s941
lemma t943 : SubRefuteFrom 25087968704 (inpA 3571) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s886
lemma t944 : SubRefuteFrom 58902183936 (inpA 3506) 7 := transportA [(30,35),(24,29),(18,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s883
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q945 : RootFree 58902187392 (inpA 3506) 8 [] := prove_rootFreeS (target := 4635233664) (ngoal := 54266953728) (m60 := 0x7fffffffffffffff) (guard := 32) (binit := 32) (lanes := [(58902183936,8)]) (by decide +kernel) (bc t944 ball_nil) (by decide +kernel)
lemma s946 : SubRefuteFrom 58902187392 (inpA 3506) 8 := subRefuteFrom_of_rootFree q945
lemma t947 : SubRefuteFrom 58902187392 (inpA 3571) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s946
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q948 : RootFree 59992968695 (inpA 3571) 10 [] := prove_rootFreeS (target := 4635233683) (ngoal := 55357735012) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (guard := 2080) (binit := 2145) (lanes := [(25087968704,9),(58902187392,9)]) (by decide +kernel) (bc t943 (bc t947 ball_nil)) (by decide +kernel)
lemma t949 : SubRefuteFrom 25087968727 (inpA 3579) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s936
lemma t950 : SubRefuteFrom 23997186070 (inpA 3513) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s273
lemma t951 : SubRefuteFrom 58902183936 (inpA 3513) 6 := transportA [(33,35),(30,31),(27,29),(24,25),(22,23),(4,22),(3,23),(2,20),(0,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s170
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q952 : RootFree 58902183990 (inpA 3513) 7 [] := prove_rootFreeS (target := 4635230226) (ngoal := 54266953764) (m60 := 0x7fffffffffffffff) (guard := 2080) (binit := 2080) (lanes := [(23997186070,7),(58902183936,7)]) (by decide +kernel) (bc t950 (bc t951 ball_nil)) (by decide +kernel)
lemma s953 : SubRefuteFrom 58902183990 (inpA 3513) 7 := subRefuteFrom_of_rootFree q952
lemma t954 : SubRefuteFrom 58902183990 (inpA 3515) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s953
lemma t955 : SubRefuteFrom 23997187456 (inpA 3514) 6 := transportA [(32,34),(31,32),(26,32),(24,31),(22,26),(20,26),(19,32),(8,22),(7,28),(6,34),(4,8),(2,20),(1,26),(0,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s909
lemma t956 : SubRefuteFrom 58902183936 (inpA 3514) 6 := transportA [(33,35),(30,31),(27,29),(24,25),(22,23),(4,22),(3,23),(2,20),(0,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s170
lemma t957 : SubRefuteFrom 56720624896 (inpA 3514) 5 := transportA [(34,35),(29,34),(28,32),(26,34),(25,29),(24,35),(23,26),(22,32),(20,26),(11,22),(8,32),(7,28),(6,34),(5,20),(4,8),(1,26),(0,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s813
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q958 : RootFree 58902187392 (inpA 3514) 7 [] := prove_rootFreeS (target := 4635233664) (ngoal := 54266953728) (m60 := 0x7fffffffffffffff) (guard := 133152) (binit := 137248) (lanes := [(23997187456,7),(58902183936,7),(56720624896,6)]) (by decide +kernel) (bc t955 (bc t956 (bc t957 ball_nil))) (by decide +kernel)
lemma s959 : SubRefuteFrom 58902187392 (inpA 3514) 7 := subRefuteFrom_of_rootFree q958
lemma t960 : SubRefuteFrom 58902187392 (inpA 3515) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s959
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q961 : RootFree 58902187446 (inpA 3515) 8 [] := prove_rootFreeS (target := 4635233682) (ngoal := 54266953764) (m60 := 0x7ffffffffffffffffffffffff) (guard := 2080) (binit := 2080) (lanes := [(58902183990,8),(58902187392,8)]) (by decide +kernel) (bc t954 (bc t960 ball_nil)) (by decide +kernel)
lemma s962 : SubRefuteFrom 58902187446 (inpA 3515) 8 := subRefuteFrom_of_rootFree q961
lemma t963 : SubRefuteFrom 58902187446 (inpA 3579) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s962
lemma t964 : SubRefuteFrom 25087967255 (inpA 3577) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s281
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q965 : RootFree 59992965175 (inpA 3577) 8 [] := prove_rootFreeS (target := 4635230227) (ngoal := 55357734948) (m60 := 0xffffffffffffffffffffffff) (guard := 32) (binit := 31) (lanes := [(25087967255,9)]) (by decide +kernel) (bc t964 ball_nil) (by decide +kernel)
lemma s966 : SubRefuteFrom 59992965175 (inpA 3577) 8 := subRefuteFrom_of_rootFree q965
lemma t967 : SubRefuteFrom 59992965175 (inpA 3579) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s966
lemma t968 : SubRefuteFrom 25087968704 (inpA 3578) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s926
lemma t969 : SubRefuteFrom 58902187392 (inpA 3578) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s959
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q970 : RootFree 59992968640 (inpA 3578) 8 [] := prove_rootFreeS (target := 4635233664) (ngoal := 55357734976) (m60 := 0x7ffffffffffffffffffffffff) (guard := 2080) (binit := 2080) (lanes := [(25087968704,8),(58902187392,8)]) (by decide +kernel) (bc t968 (bc t969 ball_nil)) (by decide +kernel)
lemma s971 : SubRefuteFrom 59992968640 (inpA 3578) 8 := subRefuteFrom_of_rootFree q970
lemma t972 : SubRefuteFrom 59992968640 (inpA 3579) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s971
lemma t973 : SubRefuteFrom 889195893 (inpA 3443) 6 := transportA [(26,28),(25,29),(24,26),(22,28),(20,24),(19,26),(18,29),(11,22),(10,20),(8,19),(6,18),(5,8),(4,10),(2,6),(1,8),(0,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s254
lemma t974 : SubRefuteFrom 56908320117 (inpA 3443) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s848
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q975 : RootFree 57797512565 (inpA 3443) 7 [] := prove_rootFreeS (target := 4630514961) (ngoal := 53166997604) (m60 := 0xffffffffffffffff) (guard := 2080) (binit := 2080) (lanes := [(889195893,7),(56908320117,7)]) (by decide +kernel) (bc t973 (bc t974 ball_nil)) (by decide +kernel)
lemma s976 : SubRefuteFrom 57797512565 (inpA 3443) 7 := subRefuteFrom_of_rootFree q975
lemma t977 : SubRefuteFrom 57797512565 (inpA 3579) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s976
lemma t978 : SubRefuteFrom 654313959 (inpA 3579) 6 := transportA [(32,34),(29,35),(26,34),(25,32),(24,30),(7,10),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s848
lemma t979 : SubRefuteFrom 56908320117 (inpA 3579) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s848
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q980 : RootFree 59992968695 (inpA 3579) 10 [16515072] := prove_rootFreeS (target := 4635233683) (ngoal := 55357735012) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (guard := 0x20820820820) (binit := 0x238e2861860) (lanes := [(25087968727,10),(58902187446,9),(59992965175,9),(59992968640,9),(57797512565,8),(654313959,7),(56908320117,7)]) (by decide +kernel) (bc t949 (bc t963 (bc t967 (bc t972 (bc t977 (bc t978 (bc t979 ball_nil))))))) (by decide +kernel)
lemma q981 : RootFree 59992968695 (inpA 3579) 10 [] := rootFree_split 16515072 (by decide +kernel) q948 q980
lemma s982 : SubRefuteFrom 59992968695 (inpA 3579) 10 := subRefuteFrom_of_rootFree q981
lemma t983 : SubRefuteFrom 59992968695 (inpA 4091) 10 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s982
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q984 : RootFree 68719218687 (inpA 4091) 11 [] := prove_rootFreeS (target := 4635233683) (ngoal := 64083985004) (m60 := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 2080) (binit := 2080) (lanes := [(33814218719,11),(59992968695,11)]) (by decide +kernel) (bc t942 (bc t983 ball_nil)) (by decide +kernel)
lemma s985 : SubRefuteFrom 68719218687 (inpA 4091) 11 := subRefuteFrom_of_rootFree q984
lemma t986 : SubRefuteFrom 68719218687 (inpA 4095) 11 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s985
lemma t987 : SubRefuteFrom 251720655 (inpA 3039) 8 := transportA [(32,33),(30,33),(27,32),(26,30),(25,34),(24,33),(16,33),(13,33),(9,32),(8,30),(7,28),(6,16),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s183
lemma t988 : SubRefuteFrom 11451115 (inpA 3039) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s732
lemma t989 : SubRefuteFrom 255651855 (inpA 3039) 7 := transportA [(27,35),(26,33),(25,32),(24,30),(21,24),(20,26),(19,25),(18,27),(17,24),(15,26),(14,25),(13,14),(12,27),(11,15),(9,13),(8,12),(6,14),(5,12),(3,14),(2,13),(1,5),(0,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s862
lemma t990 : SubRefuteFrom 755161965 (inpA 3039) 7 := transportA [(29,35),(27,33),(26,32),(24,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s862
lemma t991 : SubRefuteFrom 784001920 (inpA 3039) 7 := transportA [(23,29),(21,27),(20,26),(19,26),(18,23),(17,27),(14,19),(13,14),(12,21),(11,26),(9,14),(8,19),(7,8),(6,20),(5,25),(3,13),(1,7),(0,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s732
lemma t992 : SubRefuteFrom 119275975 (inpA 3039) 6 := transportA [(32,35),(30,32),(26,35),(25,34),(24,32),(20,30),(18,20),(11,19),(10,20),(7,20),(6,25),(5,20),(4,8),(1,4),(0,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s848
lemma t993 : SubRefuteFrom 654313959 (inpA 3039) 6 := transportA [(32,34),(29,35),(26,34),(25,32),(24,30),(7,10),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s848
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q994 : RootFree 801045487 (inpA 3039) 10 [] := prove_rootFreeS (target := 67668355) (ngoal := 733377132) (m60 := 0xffffffffffffffffffffffffffffffffff) (guard := 0x20820820820) (binit := 0x238e28a28a1) (lanes := [(251720655,9),(11451115,8),(255651855,8),(755161965,8),(784001920,8),(119275975,7),(654313959,7)]) (by decide +kernel) (bc t987 (bc t988 (bc t989 (bc t990 (bc t991 (bc t992 (bc t993 ball_nil))))))) (by decide +kernel)
lemma s995 : SubRefuteFrom 801045487 (inpA 3039) 10 := subRefuteFrom_of_rootFree q994
lemma t996 : SubRefuteFrom 801045487 (inpA 4095) 10 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s995
lemma t997 : SubRefuteFrom 33814343711 (inpA 4095) 10 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s286
lemma t998 : SubRefuteFrom 50478382063 (inpA 4095) 10 := transportA [(29,35),(27,33),(26,32),(25,31),(24,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s995
lemma t999 : SubRefuteFrom 65514495869 (inpA 4095) 10 := transportA [(33,34),(32,34),(29,35),(27,33),(26,32),(25,34),(24,30),(19,22),(13,16),(7,10),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s995
lemma t1000 : SubRefuteFrom 251720655 (inpA 2007) 8 := transportA [(32,33),(30,33),(27,32),(26,30),(25,34),(24,33),(16,33),(13,33),(9,32),(8,30),(7,28),(6,16),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s183
lemma t1001 : SubRefuteFrom 385971671 (inpA 2007) 7 := transportA [(24,31),(19,26),(18,32),(16,34),(14,32),(13,31),(12,30),(8,22),(7,28),(6,16),(4,22),(2,20),(1,19),(0,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s926
lemma t1002 : SubRefuteFrom 128991 (inpA 2007) 7 := transportA [(14,17),(8,11),(2,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s740
lemma t1003 : SubRefuteFrom 251659215 (inpA 2003) 6 := transportA [(28,30),(27,33),(26,32),(25,34),(24,28),(9,33),(8,32),(7,30),(6,28),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s170
lemma t1004 : SubRefuteFrom 385877463 (inpA 2003) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s909
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q1005 : RootFree 520095711 (inpA 2003) 7 [] := prove_rootFreeS (target := 335545747) (ngoal := 184549964) (m60 := 0xffffffffffffff) (guard := 2080) (binit := 2080) (lanes := [(251659215,7),(385877463,7)]) (by decide +kernel) (bc t1003 (bc t1004 ball_nil)) (by decide +kernel)
lemma s1006 : SubRefuteFrom 520095711 (inpA 2003) 7 := subRefuteFrom_of_rootFree q1005
lemma t1007 : SubRefuteFrom 520095711 (inpA 2007) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s1006
lemma t1008 : SubRefuteFrom 486658077 (inpA 2007) 6 := transportA [(27,28),(24,27),(17,24),(16,28),(14,24),(13,16),(11,26),(9,27),(7,28),(6,24),(4,5),(2,4),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s727
lemma t1009 : SubRefuteFrom 503439390 (inpA 2007) 6 := transportA [(27,28),(25,27),(17,25),(16,28),(14,25),(13,16),(12,13),(11,26),(9,27),(7,28),(6,25),(4,5),(2,4),(1,4),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s727
lemma t1010 : SubRefuteFrom 104025 (inpA 2007) 5 := transportA [(27,28),(25,28),(22,28),(21,28),(19,28),(13,28),(12,28),(10,27),(9,25),(6,22),(4,21),(3,19),(0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s84
lemma t1011 : SubRefuteFrom 436315776 (inpA 2007) 5 := transportA [(10,22),(9,21),(7,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s84
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q1012 : RootFree 520222687 (inpA 2007) 9 [] := prove_rootFreeS (target := 335578515) (ngoal := 184644172) (m60 := 0x7ffffffffffffffffffffffff) (guard := 0x820820820820) (binit := 0x8e38a2861860) (lanes := [(251720655,9),(385971671,8),(128991,8),(520095711,8),(486658077,7),(503439390,7),(104025,6),(436315776,6)]) (by decide +kernel) (bc t1000 (bc t1001 (bc t1002 (bc t1007 (bc t1008 (bc t1009 (bc t1010 (bc t1011 ball_nil)))))))) (by decide +kernel)
lemma s1013 : SubRefuteFrom 520222687 (inpA 2007) 9 := subRefuteFrom_of_rootFree q1012
lemma t1014 : SubRefuteFrom 520222687 (inpA 4095) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s1013
lemma t1015 : SubRefuteFrom 784001920 (inpA 3998) 7 := transportA [(23,29),(21,27),(20,26),(19,26),(18,23),(17,27),(14,19),(13,14),(12,21),(11,26),(9,14),(8,19),(7,8),(6,20),(5,25),(3,13),(1,7),(0,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s732
lemma t1016 : SubRefuteFrom 511303680 (inpA 3998) 6 := transportA [(27,28),(25,27),(22,28),(21,25),(19,21),(17,19),(16,22),(14,19),(13,16),(12,13),(11,26),(9,27),(7,28),(6,25),(5,20),(3,21),(1,22),(0,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s727
lemma t1017 : SubRefuteFrom 14913024 (inpA 3998) 5 := transportA [(25,28),(23,28),(22,25),(21,27),(19,25),(17,27),(13,17),(11,25),(10,19),(9,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s84
lemma t1018 : SubRefuteFrom 939757056 (inpA 3998) 5 := transportA [(25,29),(21,22),(19,21),(17,22),(13,17),(11,21),(10,19),(9,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s84
lemma t1019 : SubRefuteFrom 783813504 (inpA 3998) 5 := transportA [(23,29),(21,25),(20,25),(19,26),(18,23),(17,27),(13,19),(12,21),(11,26),(9,19),(8,19),(7,8),(6,20),(5,25),(1,7),(0,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s756
abbrev L1020 : List (ℕ × ℕ) := [(784001920,8),(511303680,7),(14913024,6),(939757056,6),(783813504,6)]
abbrev I1020 : List W := mkInpwA 1056698240 340299136 L1020 (inpA 3998)
abbrev f1020 (k : ℕ) (s : St) : Bool := !noptF 1056698240 340299136 716399104 0x7ffffffffffffffffffffffff 545392672 k s.ls s.pz s.ws
abbrev r1020 : List St := (I1020.sublists.filter (fun l => reqIn 1056698240 [] l && okRoot 0x7ffffffffffffffffffffffff 545392672 596523169 9 l)).map (fun l => ⟨0, Nat.sub 596523169 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1020 : checkNodeS 1056698240 340299136 716399104 0x7ffffffffffffffffffffffff 545392672 596523169 9 L1020 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1020_0 : ((r1020).take 24).all (f1020 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1020_1 : ((r1020).drop 24).all (f1020 9) = true := by decide +kernel
lemma o1020 : (r1020).all (f1020 9) = true := all_first (r1020) (f1020 9) 24 o1020_0 o1020_1
lemma q1020 : RootFree 1056698240 (inpA 3998) 9 [] := prove_rootFreeS c1020 (bc t1015 (bc t1016 (bc t1017 (bc t1018 (bc t1019 ball_nil))))) o1020
lemma s1021 : SubRefuteFrom 1056698240 (inpA 3998) 9 := subRefuteFrom_of_rootFree q1020
lemma t1022 : SubRefuteFrom 1056698240 (inpA 4095) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s1021
lemma t1023 : SubRefuteFrom 25087968727 (inpA 4095) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s936
lemma t1024 : SubRefuteFrom 32715696030 (inpA 4095) 9 := transportA [(32,34),(31,32),(24,31),(13,27),(12,33),(9,16),(7,28),(6,34),(4,8),(3,14),(1,26),(0,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s1013
lemma t1025 : SubRefuteFrom 32723560320 (inpA 4095) 9 := transportA [(32,34),(31,32),(26,32),(24,31),(22,26),(21,26),(20,26),(19,32),(14,21),(13,27),(12,33),(9,16),(8,22),(7,28),(6,34),(4,8),(3,14),(2,20),(1,26),(0,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s1013
abbrev L1026 : List (ℕ × ℕ) := [(64356335355,12),(66537906045,12),(68719218687,12),(801045487,11),(33814343711,11),(50478382063,11),(65514495869,11),(520222687,10),(1056698240,10),(25087968727,10),(32715696030,10),(32723560320,10)]
abbrev I1026 : List W := mkInpwA 68719476735 4635266451 L1026 (inpA 4095)
abbrev f1026 (k : ℕ) (s : St) : Bool := !noptF 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820 k s.ls s.pz s.ws
abbrev r1026 : List St := (I1026.sublists.filter (fun l => reqIn 68719476735 [1090785345, 2181570690, 34905131040] l && okRoot 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820 0x8e38e38e28a28a1861 13 l)).map (fun l => ⟨0, Nat.sub 0x8e38e38e28a28a1861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c1026 : checkNodeS 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820 0x8e38e38e28a28a1861 13 L1026 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1026_0 : ((r1026).take 1).all (f1026 13) = true := by decide +kernel
def o1026_1k : List St := (((r1026).drop 1).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1026_1s_0 : ((o1026_1k).take 6).all (f1026 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1026_1s_1 : ((o1026_1k).drop 6).all (f1026 12) = true := by decide +kernel
lemma o1026_1s : (o1026_1k).all (f1026 12) = true := all_first (o1026_1k) (f1026 12) 6 o1026_1s_0 o1026_1s_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1026_1 : (((r1026).drop 1).take 1).all (f1026 13) = true := expand_refute 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820 10 (((r1026).drop 1).take 1) (by decide +kernel) o1026_1s
def o1026_2k : List St := (((r1026).drop 2).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1026_2s_0 : ((o1026_2k).take 3).all (f1026 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1026_2s_1 : ((o1026_2k).drop 3).all (f1026 12) = true := by decide +kernel
lemma o1026_2s : (o1026_2k).all (f1026 12) = true := all_first (o1026_2k) (f1026 12) 3 o1026_2s_0 o1026_2s_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1026_2 : (((r1026).drop 2).take 1).all (f1026 13) = true := expand_refute 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820 10 (((r1026).drop 2).take 1) (by decide +kernel) o1026_2s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1026_3 : (((r1026).drop 3).take 2).all (f1026 13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1026_4 : (((r1026).drop 5).take 1).all (f1026 13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1026_5 : (((r1026).drop 6).take 3).all (f1026 13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1026_6 : (((r1026).drop 9).take 1).all (f1026 13) = true := by decide +kernel
def o1026_7k : List St := (((r1026).drop 10).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1026_7s_0 : ((o1026_7k).take 8).all (f1026 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1026_7s_1 : ((o1026_7k).drop 8).all (f1026 12) = true := by decide +kernel
lemma o1026_7s : (o1026_7k).all (f1026 12) = true := all_first (o1026_7k) (f1026 12) 8 o1026_7s_0 o1026_7s_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1026_7 : (((r1026).drop 10).take 1).all (f1026 13) = true := expand_refute 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820 10 (((r1026).drop 10).take 1) (by decide +kernel) o1026_7s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1026_8 : (((r1026).drop 11).take 3).all (f1026 13) = true := by decide +kernel
def o1026_9k : List St := (((r1026).drop 14).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1026_9s_0 : ((o1026_9k).take 7).all (f1026 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1026_9s_1 : ((o1026_9k).drop 7).all (f1026 12) = true := by decide +kernel
lemma o1026_9s : (o1026_9k).all (f1026 12) = true := all_first (o1026_9k) (f1026 12) 7 o1026_9s_0 o1026_9s_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1026_9 : (((r1026).drop 14).take 1).all (f1026 13) = true := expand_refute 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820 10 (((r1026).drop 14).take 1) (by decide +kernel) o1026_9s
def o1026_10k : List St := (((r1026).drop 15).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1026_10s_0 : ((o1026_10k).take 4).all (f1026 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1026_10s_1 : ((o1026_10k).drop 4).all (f1026 12) = true := by decide +kernel
lemma o1026_10s : (o1026_10k).all (f1026 12) = true := all_first (o1026_10k) (f1026 12) 4 o1026_10s_0 o1026_10s_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1026_10 : (((r1026).drop 15).take 1).all (f1026 13) = true := expand_refute 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820 10 (((r1026).drop 15).take 1) (by decide +kernel) o1026_10s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1026_11 : (((r1026).drop 16).take 2).all (f1026 13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1026_12 : (((r1026).drop 18).take 3).all (f1026 13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1026_13 : (((r1026).drop 21).take 1).all (f1026 13) = true := by decide +kernel
def o1026_14k : List St := (((r1026).drop 22).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1026_14s_0 : ((o1026_14k).take 12).all (f1026 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1026_14s_1 : ((o1026_14k).drop 12).all (f1026 12) = true := by decide +kernel
lemma o1026_14s : (o1026_14k).all (f1026 12) = true := all_first (o1026_14k) (f1026 12) 12 o1026_14s_0 o1026_14s_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1026_14 : (((r1026).drop 22).take 1).all (f1026 13) = true := expand_refute 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820 10 (((r1026).drop 22).take 1) (by decide +kernel) o1026_14s
def o1026_15k : List St := (((r1026).drop 23).take 1).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1026_15s_0 : ((o1026_15k).take 7).all (f1026 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1026_15s_1 : (((o1026_15k).drop 7).take 11).all (f1026 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1026_15s_2 : ((o1026_15k).drop 18).all (f1026 12) = true := by decide +kernel
lemma o1026_15s : (o1026_15k).all (f1026 12) = true := all_first (o1026_15k) (f1026 12) 7 o1026_15s_0 (all_next (o1026_15k) (f1026 12) 7 11 o1026_15s_1 o1026_15s_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1026_15 : (((r1026).drop 23).take 1).all (f1026 13) = true := expand_refute 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820 10 (((r1026).drop 23).take 1) (by decide +kernel) o1026_15s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1026_16 : (((r1026).drop 24).take 1).all (f1026 13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1026_17 : (((r1026).drop 25).take 1).all (f1026 13) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1026_18 : (((r1026).drop 26).take 1).all (f1026 13) = true := by decide +kernel
def o1026_19k : List St := ((r1026).drop 27).flatMap (kidsL 68719476735 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820 12)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1026_19s_0 : ((o1026_19k).take 12).all (f1026 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1026_19s_1 : (((o1026_19k).drop 12).take 6).all (f1026 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1026_19s_2 : (((o1026_19k).drop 18).take 13).all (f1026 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1026_19s_3 : ((o1026_19k).drop 31).all (f1026 12) = true := by decide +kernel
lemma o1026_19s : (o1026_19k).all (f1026 12) = true := all_first (o1026_19k) (f1026 12) 12 o1026_19s_0 (all_next (o1026_19k) (f1026 12) 12 6 o1026_19s_1 (all_next (o1026_19k) (f1026 12) 18 13 o1026_19s_2 o1026_19s_3))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o1026_19 : ((r1026).drop 27).all (f1026 13) = true := expand_refute 68719476735 4635266451 64084210284 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820820 10 ((r1026).drop 27) (by decide +kernel) o1026_19s
lemma o1026 : (r1026).all (f1026 13) = true := all_first (r1026) (f1026 13) 1 o1026_0 (all_next (r1026) (f1026 13) 1 1 o1026_1 (all_next (r1026) (f1026 13) 2 1 o1026_2 (all_next (r1026) (f1026 13) 3 2 o1026_3 (all_next (r1026) (f1026 13) 5 1 o1026_4 (all_next (r1026) (f1026 13) 6 3 o1026_5 (all_next (r1026) (f1026 13) 9 1 o1026_6 (all_next (r1026) (f1026 13) 10 1 o1026_7 (all_next (r1026) (f1026 13) 11 3 o1026_8 (all_next (r1026) (f1026 13) 14 1 o1026_9 (all_next (r1026) (f1026 13) 15 1 o1026_10 (all_next (r1026) (f1026 13) 16 2 o1026_11 (all_next (r1026) (f1026 13) 18 3 o1026_12 (all_next (r1026) (f1026 13) 21 1 o1026_13 (all_next (r1026) (f1026 13) 22 1 o1026_14 (all_next (r1026) (f1026 13) 23 1 o1026_15 (all_next (r1026) (f1026 13) 24 1 o1026_16 (all_next (r1026) (f1026 13) 25 1 o1026_17 (all_next (r1026) (f1026 13) 26 1 o1026_18 o1026_19))))))))))))))))))
lemma q1026 : RootFree 68719476735 (inpA 4095) 13 [1090785345, 2181570690, 34905131040] := prove_rootFreeS c1026 (bc t826 (bc t875 (bc t986 (bc t996 (bc t997 (bc t998 (bc t999 (bc t1014 (bc t1022 (bc t1023 (bc t1024 (bc t1025 ball_nil)))))))))))) o1026
lemma q1027 : RootFree 68719476735 (inpA 4095) 13 [2181570690, 34905131040] := rootFree_split 1090785345 (by decide +kernel) q658 q1026
lemma q1028 : RootFree 68719476735 (inpA 4095) 13 [34905131040] := rootFree_split 2181570690 (by decide +kernel) q523 q1027
lemma q1029 : RootFree 68719476735 (inpA 4095) 13 [] := rootFree_split 34905131040 (by decide +kernel) q288 q1028
lemma sTop : SubRefute 68719476735 13 := subRefute_of_all (subRefuteFrom_mono (A' := inpA 4095) (by decide +kernel) (subRefuteFrom_of_rootFree q1029))
lemma main_refute : SubRefute CELL_FULL 13 := sTop

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 13)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (4635266451 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, inAvailM CELL_FULL (avM CELL_FULL) (beh X_FULL i) := by
    intro i; by_cases h : i < 12
    · have hm := List.all_eq_true.mp hINP_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · by_cases hx0 : beh X_FULL i = 0
        · exact Or.inl hx0
        · by_cases hx1 : beh X_FULL i = CELL_FULL
          · exact Or.inr (Or.inl hx1)
          · obtain ⟨u, hu, heq⟩ := List.mem_map.mp hmem
            exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, heq⟩), hx0, hx1⟩))
    · exact Or.inl (beh_beyond hX_wlen (Nat.le_of_not_lt h))
  have hfin : beh (stepAll C.gates X_FULL) C.output = TARGET_FULL := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold X_FULL; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb := build_mono (to_buildM C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 12 X_FULL (avM CELL_FULL) hX_wlen hX_len hinv C.output hfin) hs
  rw [← hTARGET_proper.2.2] at hb
  exact main_refute hb

end CircP

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem lower (C : Circuit) (hf : FanInTwo C)
    (_ : NestedCover.ReadsBack 12 C)
    (hr : PEqualNP.Represents.Represents (fun (u v : Fin 6) =>
      (4635266451 : ℕ).testBit (6 * u.val + v.val)) C) : 14 ≤ C.size := by
  by_contra h
  exact PEqualNP.Outside.V_meta_125301__k14_aux.refute_core C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 9]⟩, ⟨.or, [3, 12]⟩, ⟨.or, [1, 13]⟩, ⟨.or, [4, 14]⟩, ⟨.and, [10, 15]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [13, 17]⟩, ⟨.or, [8, 14]⟩, ⟨.not, [18]⟩, ⟨.or, [7, 20]⟩, ⟨.and, [19, 21]⟩, ⟨.or, [16, 22]⟩, ⟨.and, [12, 17]⟩, ⟨.or, [23, 24]⟩], 25⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.V_meta_125301__k14_aux


namespace PEqualNP.Outside.V_meta_125301__k14

open PEqualNP.Outside.V_meta_125301__k14_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem methodDonorExact : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4635266451 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4635266451 (6 * i.val + j.val)) C →
  14 ≤ C.size)) := by
  refine ⟨⟨witness, basis, ?_, ?_, ?_⟩, fun C hb hrb hr => lower C hb hrb hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel


def methodWitness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 9]⟩, ⟨.or, [3, 12]⟩, ⟨.or, [1, 13]⟩, ⟨.or, [4, 14]⟩, ⟨.and, [10, 15]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [13, 17]⟩, ⟨.or, [8, 14]⟩, ⟨.not, [18]⟩, ⟨.or, [7, 20]⟩, ⟨.and, [19, 21]⟩, ⟨.or, [16, 22]⟩, ⟨.and, [12, 17]⟩, ⟨.or, [23, 24]⟩], 25⟩

end PEqualNP.Outside.V_meta_125301__k14

theorem PEqualNP.Outside.V_meta_125301__k14 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4635266451 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4635266451 (6 * i.val + j.val)) C →
  14 ≤ C.size)) := by
  exact PEqualNP.Outside.V_meta_125301__k14.methodDonorExact
