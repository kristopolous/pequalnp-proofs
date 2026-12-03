import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_125440__k14_aux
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
def TARGET_FULL : ℕ := 14708399466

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
lemma hGOAL_eq : enc (allCells.map (fun p => (14708399466 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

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
lemma q1 : RootFree 2359872 (inpA 578) 3 [] := prove_rootFreeS (target := 2097216) (ngoal := 262656) (m60 := 15) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s2 : SubRefuteFrom 2359872 (inpA 578) 3 := subRefuteFrom_of_rootFree q1
lemma t3 : SubRefuteFrom 2359872 (inpA 2626) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q4 : RootFree 10750528 (inpA 2626) 4 [] := prove_rootFreeS (target := 10487872) (ngoal := 262656) (m60 := 255) (guard := 32) (binit := 32) (lanes := [(2359872,4)]) (by decide +kernel) (bc t3 ball_nil) (by decide +kernel)
lemma s5 : SubRefuteFrom 10750528 (inpA 2626) 4 := subRefuteFrom_of_rootFree q4
lemma t6 : SubRefuteFrom 10750528 (inpA 2630) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s5
lemma t7 : SubRefuteFrom 2396160 (inpA 2630) 3 := transportA [(9,15),(6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
lemma t8 : SubRefuteFrom 8785920 (inpA 2630) 3 := transportA [(21,23),(9,17),(6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q9 : RootFree 10918464 (inpA 2630) 6 [] := prove_rootFreeS (target := 10491968) (ngoal := 426496) (m60 := 1048575) (guard := 133152) (binit := 141473) (lanes := [(10750528,5),(2396160,4),(8785920,4)]) (by decide +kernel) (bc t6 (bc t7 (bc t8 ball_nil))) (by decide +kernel)
lemma s10 : SubRefuteFrom 10918464 (inpA 2630) 6 := subRefuteFrom_of_rootFree q9
lemma t11 : SubRefuteFrom 10918464 (inpA 2886) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s10
lemma t12 : SubRefuteFrom 3408704 (inpA 2886) 4 := transportA [(20,23),(8,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s5
lemma t13 : SubRefuteFrom 9850880 (inpA 2886) 4 := transportA [(21,23),(20,21),(14,17),(11,14),(9,17),(6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q14 : RootFree 11983680 (inpA 2886) 7 [] := prove_rootFreeS (target := 11557184) (ngoal := 426496) (m60 := 4294967295) (guard := 133152) (binit := 141472) (lanes := [(10918464,7),(3408704,5),(9850880,5)]) (by decide +kernel) (bc t11 (bc t12 (bc t13 ball_nil))) (by decide +kernel)
lemma s15 : SubRefuteFrom 11983680 (inpA 2886) 7 := subRefuteFrom_of_rootFree q14
lemma t16 : SubRefuteFrom 11983680 (inpA 2887) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q17 : RootFree 11983725 (inpA 2887) 8 [] := prove_rootFreeS (target := 11557224) (ngoal := 426501) (m60 := 0xfffffffffffffff) (guard := 32) (binit := 32) (lanes := [(11983680,8)]) (by decide +kernel) (bc t16 ball_nil) (by decide +kernel)
lemma s18 : SubRefuteFrom 11983725 (inpA 2887) 8 := subRefuteFrom_of_rootFree q17
lemma t19 : SubRefuteFrom 11983725 (inpA 3015) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s18
lemma t20 : SubRefuteFrom 1572870 (inpA 453) 3 := transportA [(20,21),(18,19),(2,9),(1,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q21 : RootFree 1863687 (inpA 453) 5 [] := prove_rootFreeS (target := 1069058) (ngoal := 794629) (m60 := 1048575) (guard := 32) (binit := 33) (lanes := [(1572870,4)]) (by decide +kernel) (bc t20 ball_nil) (by decide +kernel)
lemma s22 : SubRefuteFrom 1863687 (inpA 453) 5 := subRefuteFrom_of_rootFree q21
lemma t23 : SubRefuteFrom 1863687 (inpA 965) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s22
lemma t24 : SubRefuteFrom 2928651 (inpA 965) 5 := transportA [(20,21),(18,19),(14,15),(3,15),(2,15),(1,12),(0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s22
lemma t25 : SubRefuteFrom 2396160 (inpA 837) 3 := transportA [(9,15),(6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q26 : RootFree 3461133 (inpA 837) 5 [] := prove_rootFreeS (target := 3166216) (ngoal := 294917) (m60 := 1048575) (guard := 32) (binit := 33) (lanes := [(2396160,4)]) (by decide +kernel) (bc t25 ball_nil) (by decide +kernel)
lemma s27 : SubRefuteFrom 3461133 (inpA 837) 5 := subRefuteFrom_of_rootFree q26
lemma t28 : SubRefuteFrom 3461133 (inpA 965) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s27
lemma t29 : SubRefuteFrom 3727374 (inpA 965) 5 := transportA [(20,21),(18,19),(12,13),(3,14),(2,15),(1,13),(0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s27
lemma t30 : SubRefuteFrom 1572870 (inpA 965) 3 := transportA [(20,21),(18,19),(2,9),(1,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
lemma t31 : SubRefuteFrom 2396160 (inpA 965) 3 := transportA [(9,15),(6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q32 : RootFree 3993615 (inpA 965) 7 [] := prove_rootFreeS (target := 3166218) (ngoal := 827397) (m60 := 68719476735) (guard := 34905131040) (binit := 38176954465) (lanes := [(1863687,6),(2928651,6),(3461133,6),(3727374,6),(1572870,4),(2396160,4)]) (by decide +kernel) (bc t23 (bc t24 (bc t28 (bc t29 (bc t30 (bc t31 ball_nil)))))) (by decide +kernel)
lemma s33 : SubRefuteFrom 3993615 (inpA 965) 7 := subRefuteFrom_of_rootFree q32
lemma t34 : SubRefuteFrom 3993615 (inpA 967) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s33
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q35 : RootFree 3994575 (inpA 967) 8 [] := prove_rootFreeS (target := 3166538) (ngoal := 828037) (m60 := 0xffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(3993615,8)]) (by decide +kernel) (bc t34 ball_nil) (by decide +kernel)
lemma s36 : SubRefuteFrom 3994575 (inpA 967) 8 := subRefuteFrom_of_rootFree q35
lemma t37 : SubRefuteFrom 3994575 (inpA 3015) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s36
lemma t38 : SubRefuteFrom 10918464 (inpA 2758) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q39 : RootFree 11451072 (inpA 2758) 7 [] := prove_rootFreeS (target := 10491968) (ngoal := 959104) (m60 := 34359738367) (guard := 32) (binit := 32) (lanes := [(10918464,7)]) (by decide +kernel) (bc t38 ball_nil) (by decide +kernel)
lemma s40 : SubRefuteFrom 11451072 (inpA 2758) 7 := subRefuteFrom_of_rootFree q39
lemma t41 : SubRefuteFrom 11451072 (inpA 2759) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q42 : RootFree 11451115 (inpA 2759) 8 [] := prove_rootFreeS (target := 10492010) (ngoal := 959105) (m60 := 0xffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(11451072,8)]) (by decide +kernel) (bc t41 ball_nil) (by decide +kernel)
lemma s43 : SubRefuteFrom 11451115 (inpA 2759) 8 := subRefuteFrom_of_rootFree q42
lemma t44 : SubRefuteFrom 11451115 (inpA 3015) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q45 : RootFree 11714604 (inpA 2821) 4 [] := prove_rootFreeS (target := 11550760) (ngoal := 163844) (m60 := 262143) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s46 : SubRefuteFrom 11714604 (inpA 2821) 4 := subRefuteFrom_of_rootFree q45
lemma t47 : SubRefuteFrom 11714604 (inpA 2823) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s46
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q48 : RootFree 11717420 (inpA 2823) 6 [] := prove_rootFreeS (target := 11553064) (ngoal := 164356) (m60 := 4294967295) (guard := 32) (binit := 33) (lanes := [(11714604,5)]) (by decide +kernel) (bc t47 ball_nil) (by decide +kernel)
lemma s49 : SubRefuteFrom 11717420 (inpA 2823) 6 := subRefuteFrom_of_rootFree q48
lemma t50 : SubRefuteFrom 11717420 (inpA 2951) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s49
lemma t51 : SubRefuteFrom 3670926 (inpA 2947) 5 := transportA [(20,21),(18,19),(9,15),(8,14),(7,12),(3,8),(2,9),(1,7),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s27
lemma t52 : SubRefuteFrom 9961510 (inpA 2947) 4 := transportA [(20,21),(18,19),(5,11),(2,9),(1,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q53 : RootFree 12061614 (inpA 2947) 6 [] := prove_rootFreeS (target := 11536682) (ngoal := 524932) (m60 := 4294967295) (guard := 2080) (binit := 2144) (lanes := [(3670926,6),(9961510,5)]) (by decide +kernel) (bc t51 (bc t52 ball_nil)) (by decide +kernel)
lemma s54 : SubRefuteFrom 12061614 (inpA 2947) 6 := subRefuteFrom_of_rootFree q53
lemma t55 : SubRefuteFrom 12061614 (inpA 2951) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s54
lemma t56 : SubRefuteFrom 10117158 (inpA 2949) 5 := transportA [(21,23),(20,23),(18,19),(15,17),(12,13),(5,14),(3,14),(2,17),(1,13),(0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s27
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q57 : RootFree 12247086 (inpA 2949) 6 [] := prove_rootFreeS (target := 11550762) (ngoal := 696324) (m60 := 34359738367) (guard := 32) (binit := 32) (lanes := [(10117158,6)]) (by decide +kernel) (bc t56 ball_nil) (by decide +kernel)
lemma s58 : SubRefuteFrom 12247086 (inpA 2949) 6 := subRefuteFrom_of_rootFree q57
lemma t59 : SubRefuteFrom 12247086 (inpA 2951) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s58
lemma t60 : SubRefuteFrom 3727374 (inpA 2951) 5 := transportA [(20,21),(18,19),(12,13),(3,14),(2,15),(1,13),(0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s27
lemma t61 : SubRefuteFrom 10117158 (inpA 2951) 5 := transportA [(21,23),(20,23),(18,19),(15,17),(12,13),(5,14),(3,14),(2,17),(1,13),(0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s27
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q62 : RootFree 12250030 (inpA 2951) 8 [] := prove_rootFreeS (target := 11553066) (ngoal := 696964) (m60 := 0x7fffffffffffffff) (guard := 545392672) (binit := 579475553) (lanes := [(11717420,7),(12061614,7),(12247086,7),(3727374,6),(10117158,6)]) (by decide +kernel) (bc t50 (bc t55 (bc t59 (bc t60 (bc t61 ball_nil))))) (by decide +kernel)
lemma s63 : SubRefuteFrom 12250030 (inpA 2951) 8 := subRefuteFrom_of_rootFree q62
lemma t64 : SubRefuteFrom 12250030 (inpA 3015) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s63
lemma t65 : SubRefuteFrom 3933135 (inpA 3011) 7 := transportA [(9,15),(8,14),(7,13),(6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s33
lemma t66 : SubRefuteFrom 9961510 (inpA 3011) 4 := transportA [(20,21),(18,19),(5,11),(2,9),(1,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s5
lemma t67 : SubRefuteFrom 10750528 (inpA 3011) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q68 : RootFree 12323823 (inpA 3011) 8 [] := prove_rootFreeS (target := 11536746) (ngoal := 787077) (m60 := 0x3fffffffffffff) (guard := 133152) (binit := 145632) (lanes := [(3933135,8),(9961510,5),(10750528,5)]) (by decide +kernel) (bc t65 (bc t66 (bc t67 ball_nil))) (by decide +kernel)
lemma s69 : SubRefuteFrom 12323823 (inpA 3011) 8 := subRefuteFrom_of_rootFree q68
lemma t70 : SubRefuteFrom 12323823 (inpA 3015) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s69
lemma t71 : SubRefuteFrom 11451072 (inpA 3014) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s40
lemma t72 : SubRefuteFrom 11983680 (inpA 3014) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q73 : RootFree 12516288 (inpA 3014) 8 [] := prove_rootFreeS (target := 11557184) (ngoal := 959104) (m60 := 0xffffffffffffff) (guard := 2080) (binit := 2080) (lanes := [(11451072,8),(11983680,8)]) (by decide +kernel) (bc t71 (bc t72 ball_nil)) (by decide +kernel)
lemma s74 : SubRefuteFrom 12516288 (inpA 3014) 8 := subRefuteFrom_of_rootFree q73
lemma t75 : SubRefuteFrom 12516288 (inpA 3015) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s74
lemma t76 : SubRefuteFrom 10383399 (inpA 3015) 7 := transportA [(21,23),(15,17),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s33
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q77 : RootFree 12516335 (inpA 3015) 10 [] := prove_rootFreeS (target := 11557226) (ngoal := 959109) (m60 := 0x7ffffffffffffffffffffffff) (guard := 0x20820820820) (binit := 0x22861861861) (lanes := [(11983725,9),(3994575,9),(11451115,9),(12250030,9),(12323823,9),(12516288,9),(10383399,8)]) (by decide +kernel) (bc t19 (bc t37 (bc t44 (bc t64 (bc t70 (bc t75 (bc t76 ball_nil))))))) (by decide +kernel)
lemma s78 : SubRefuteFrom 12516335 (inpA 3015) 10 := subRefuteFrom_of_rootFree q77
lemma t79 : SubRefuteFrom 12516335 (inpA 3047) 10 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s78
lemma t80 : SubRefuteFrom 10918464 (inpA 2662) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s10
lemma t81 : SubRefuteFrom 44034330624 (inpA 2662) 6 := transportA [(33,35),(21,23),(15,17),(11,33),(9,35),(6,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s10
lemma t82 : SubRefuteFrom 8785920 (inpA 2118) 3 := transportA [(21,23),(9,17),(6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q83 : RootFree 8788032 (inpA 2118) 4 [] := prove_rootFreeS (target := 8394816) (ngoal := 393216) (m60 := 255) (guard := 32) (binit := 32) (lanes := [(8785920,4)]) (by decide +kernel) (bc t82 ball_nil) (by decide +kernel)
lemma s84 : SubRefuteFrom 8788032 (inpA 2118) 4 := subRefuteFrom_of_rootFree q83
lemma t85 : SubRefuteFrom 8788032 (inpA 2662) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s84
lemma t86 : SubRefuteFrom 9666036288 (inpA 2662) 4 := transportA [(30,33),(23,30),(21,30),(17,33),(12,30),(11,33),(9,11),(6,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s84
lemma t87 : SubRefuteFrom 35442133056 (inpA 2662) 4 := transportA [(17,35),(12,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s84
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q88 : RootFree 44034333248 (inpA 2662) 8 [] := prove_rootFreeS (target := 9674168384) (ngoal := 34360164864) (m60 := 34359738367) (guard := 545392672) (binit := 596523105) (lanes := [(10918464,7),(44034330624,7),(8788032,5),(9666036288,5),(35442133056,5)]) (by decide +kernel) (bc t80 (bc t81 (bc t85 (bc t86 (bc t87 ball_nil))))) (by decide +kernel)
lemma s89 : SubRefuteFrom 44034333248 (inpA 2662) 8 := subRefuteFrom_of_rootFree q88
lemma t90 : SubRefuteFrom 44034333248 (inpA 2790) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s89
lemma t91 : SubRefuteFrom 11451072 (inpA 2790) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s40
lemma t92 : SubRefuteFrom 46182346752 (inpA 2790) 7 := transportA [(33,35),(21,23),(15,17),(11,33),(9,35),(7,31),(6,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s40
lemma t93 : SubRefuteFrom 35442133056 (inpA 2786) 4 := transportA [(17,35),(12,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s84
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q94 : RootFree 46182173376 (inpA 2786) 6 [] := prove_rootFreeS (target := 9674164288) (ngoal := 36508009088) (m60 := 68719476735) (guard := 32) (binit := 33) (lanes := [(35442133056,5)]) (by decide +kernel) (bc t93 ball_nil) (by decide +kernel)
lemma s95 : SubRefuteFrom 46182173376 (inpA 2786) 6 := subRefuteFrom_of_rootFree q94
lemma t96 : SubRefuteFrom 46182173376 (inpA 2790) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s95
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q97 : RootFree 46182349504 (inpA 2790) 9 [] := prove_rootFreeS (target := 9674168384) (ngoal := 36508181120) (m60 := 0x7fffffffffffffff) (guard := 8521760) (binit := 9050208) (lanes := [(44034333248,9),(11451072,8),(46182346752,8),(46182173376,7)]) (by decide +kernel) (bc t90 (bc t91 (bc t92 (bc t96 ball_nil)))) (by decide +kernel)
lemma s98 : SubRefuteFrom 46182349504 (inpA 2790) 9 := subRefuteFrom_of_rootFree q97
lemma t99 : SubRefuteFrom 46182349504 (inpA 2791) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s98
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q100 : RootFree 46182349547 (inpA 2791) 10 [] := prove_rootFreeS (target := 9674168426) (ngoal := 36508181121) (m60 := 0xfffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(46182349504,10)]) (by decide +kernel) (bc t99 ball_nil) (by decide +kernel)
lemma s101 : SubRefuteFrom 46182349547 (inpA 2791) 10 := subRefuteFrom_of_rootFree q100
lemma t102 : SubRefuteFrom 46182349547 (inpA 3047) 10 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s101
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q103 : RootFree 10117158 (inpA 389) 6 [] := prove_rootFreeS (target := 9453602) (ngoal := 663556) (m60 := 1048575) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s104 : SubRefuteFrom 10117158 (inpA 389) 6 := subRefuteFrom_of_rootFree q103
lemma t105 : SubRefuteFrom 10117158 (inpA 903) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s104
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q106 : RootFree 12250030 (inpA 903) 8 [] := prove_rootFreeS (target := 11553066) (ngoal := 696964) (m60 := 0x7fffffffffffffff) (guard := 32) (binit := 33) (lanes := [(10117158,7)]) (by decide +kernel) (bc t105 ball_nil) (by decide +kernel)
lemma s107 : SubRefuteFrom 12250030 (inpA 903) 8 := subRefuteFrom_of_rootFree q106
lemma t108 : SubRefuteFrom 12250030 (inpA 935) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s107
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q109 : RootFree 38664142884 (inpA 289) 4 [] := prove_rootFreeS (target := 4304404512) (ngoal := 34359738372) (m60 := 255) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s110 : SubRefuteFrom 38664142884 (inpA 289) 4 := subRefuteFrom_of_rootFree q109
lemma t111 : SubRefuteFrom 38664142884 (inpA 803) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s110
lemma t112 : SubRefuteFrom 42960161280 (inpA 803) 4 := transportA [(32,33),(20,21),(5,11),(2,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s110
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q113 : RootFree 47256177452 (inpA 803) 7 [] := prove_rootFreeS (target := 12896438568) (ngoal := 34359738884) (m60 := 134217727) (guard := 2080) (binit := 2210) (lanes := [(38664142884,5),(42960161280,5)]) (by decide +kernel) (bc t111 (bc t112 ball_nil)) (by decide +kernel)
lemma s114 : SubRefuteFrom 47256177452 (inpA 803) 7 := subRefuteFrom_of_rootFree q113
lemma t115 : SubRefuteFrom 47256177452 (inpA 807) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s114
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q116 : RootFree 47256357676 (inpA 807) 8 [] := prove_rootFreeS (target := 12896454952) (ngoal := 34359902724) (m60 := 0x3ffffffffffff) (guard := 32) (binit := 32) (lanes := [(47256177452,8)]) (by decide +kernel) (bc t115 ball_nil) (by decide +kernel)
lemma s117 : SubRefuteFrom 47256357676 (inpA 807) 8 := subRefuteFrom_of_rootFree q116
lemma t118 : SubRefuteFrom 47256357676 (inpA 935) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s117
lemma t119 : SubRefuteFrom 40812150822 (inpA 421) 6 := transportA [(17,35),(14,32),(13,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s104
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q120 : RootFree 40812306470 (inpA 421) 7 [] := prove_rootFreeS (target := 4304420898) (ngoal := 36507885572) (m60 := 68719476735) (guard := 32) (binit := 32) (lanes := [(40812150822,7)]) (by decide +kernel) (bc t119 ball_nil) (by decide +kernel)
lemma s121 : SubRefuteFrom 40812306470 (inpA 421) 7 := subRefuteFrom_of_rootFree q120
lemma t122 : SubRefuteFrom 40812306470 (inpA 935) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s121
lemma t123 : SubRefuteFrom 40812150822 (inpA 929) 6 := transportA [(17,35),(14,32),(13,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s104
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q124 : RootFree 49404182574 (inpA 929) 7 [] := prove_rootFreeS (target := 12896436266) (ngoal := 36507746308) (m60 := 4294967295) (guard := 32) (binit := 32) (lanes := [(40812150822,7)]) (by decide +kernel) (bc t123 ball_nil) (by decide +kernel)
lemma s125 : SubRefuteFrom 49404182574 (inpA 929) 7 := subRefuteFrom_of_rootFree q124
lemma t126 : SubRefuteFrom 49404182574 (inpA 935) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s125
lemma t127 : SubRefuteFrom 42960161280 (inpA 674) 4 := transportA [(32,33),(20,21),(5,11),(2,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s110
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q128 : RootFree 45108169344 (inpA 674) 5 [] := prove_rootFreeS (target := 8600422400) (ngoal := 36507746944) (m60 := 1048575) (guard := 32) (binit := 32) (lanes := [(42960161280,5)]) (by decide +kernel) (bc t127 ball_nil) (by decide +kernel)
lemma s129 : SubRefuteFrom 45108169344 (inpA 674) 5 := subRefuteFrom_of_rootFree q128
lemma t130 : SubRefuteFrom 45108169344 (inpA 935) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s129
lemma t131 : SubRefuteFrom 42960161280 (inpA 802) 4 := transportA [(32,33),(20,21),(5,11),(2,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s110
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q132 : RootFree 47256177408 (inpA 802) 5 [] := prove_rootFreeS (target := 12896438528) (ngoal := 34359738880) (m60 := 16383) (guard := 32) (binit := 32) (lanes := [(42960161280,5)]) (by decide +kernel) (bc t131 ball_nil) (by decide +kernel)
lemma s133 : SubRefuteFrom 47256177408 (inpA 802) 5 := subRefuteFrom_of_rootFree q132
lemma t134 : SubRefuteFrom 47256177408 (inpA 935) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s133
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q135 : RootFree 49404373934 (inpA 935) 10 [] := prove_rootFreeS (target := 12896454954) (ngoal := 36507918980) (m60 := 0x7ffffffffffffffffffffffff) (guard := 34905131040) (binit := 39267739745) (lanes := [(12250030,9),(47256357676,9),(40812306470,8),(49404182574,8),(45108169344,6),(47256177408,6)]) (by decide +kernel) (bc t108 (bc t118 (bc t122 (bc t126 (bc t130 (bc t134 ball_nil)))))) (by decide +kernel)
lemma t136 : SubRefuteFrom 49404370990 (inpA 2471) 8 := transportA [(33,35),(21,23),(15,17),(11,33),(9,35),(8,32),(7,31),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s107
lemma t137 : SubRefuteFrom 47256357676 (inpA 2471) 8 := transportA [(21,23),(15,17),(11,33),(9,35),(8,32),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s117
lemma t138 : SubRefuteFrom 3728270 (inpA 2471) 7 := transportA [(32,35),(23,35),(21,35),(17,31),(15,32),(14,23),(13,17),(9,31),(8,23),(7,17),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s121
lemma t139 : SubRefuteFrom 12061614 (inpA 2471) 7 := transportA [(33,35),(21,23),(11,35),(9,33),(8,32),(7,31),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s125
lemma t140 : SubRefuteFrom 45108169344 (inpA 2471) 5 := transportA [(21,23),(11,33),(9,35),(7,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s129
lemma t141 : SubRefuteFrom 47256177408 (inpA 2471) 5 := transportA [(21,23),(11,33),(9,35),(8,32)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s133
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q142 : RootFree 49404373934 (inpA 2471) 10 [34905131040] := prove_rootFreeS (target := 12896454954) (ngoal := 36507918980) (m60 := 0x7ffffffffffffffffffffffff) (guard := 34905131040) (binit := 39267739745) (lanes := [(49404370990,9),(47256357676,9),(3728270,8),(12061614,8),(45108169344,6),(47256177408,6)]) (by decide +kernel) (bc t136 (bc t137 (bc t138 (bc t139 (bc t140 (bc t141 ball_nil)))))) (by decide +kernel)
lemma t143 : SubRefuteFrom 47256174636 (inpA 2597) 5 := transportA [(33,35),(32,35),(21,23),(20,21),(11,32),(9,35),(8,33),(5,11),(3,9),(2,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s133
lemma t144 : SubRefuteFrom 38664142884 (inpA 2085) 4 := transportA [(20,23),(5,32),(2,35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s110
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q145 : RootFree 38664290340 (inpA 2085) 5 [] := prove_rootFreeS (target := 4304420896) (ngoal := 34359869444) (m60 := 32767) (guard := 32) (binit := 32) (lanes := [(38664142884,5)]) (by decide +kernel) (bc t144 ball_nil) (by decide +kernel)
lemma s146 : SubRefuteFrom 38664290340 (inpA 2085) 5 := subRefuteFrom_of_rootFree q145
lemma t147 : SubRefuteFrom 38664290340 (inpA 2597) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s146
lemma t148 : SubRefuteFrom 3194892 (inpA 2597) 4 := transportA [(32,35),(23,35),(21,35),(20,21),(15,32),(14,23),(5,14),(3,5),(2,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s110
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q149 : RootFree 47256354860 (inpA 2597) 7 [] := prove_rootFreeS (target := 12896452648) (ngoal := 34359902212) (m60 := 4294967295) (guard := 133152) (binit := 141409) (lanes := [(47256174636,6),(38664290340,6),(3194892,5)]) (by decide +kernel) (bc t143 (bc t147 (bc t148 ball_nil))) (by decide +kernel)
lemma s150 : SubRefuteFrom 47256354860 (inpA 2597) 7 := subRefuteFrom_of_rootFree q149
lemma t151 : SubRefuteFrom 47256354860 (inpA 2725) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s150
lemma t152 : SubRefuteFrom 38664142884 (inpA 2209) 4 := transportA [(20,23),(5,32),(2,35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s110
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q153 : RootFree 1572870 (inpA 129) 3 [] := prove_rootFreeS (target := 1048578) (ngoal := 524292) (m60 := 15) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s154 : SubRefuteFrom 1572870 (inpA 129) 3 := subRefuteFrom_of_rootFree q153
lemma t155 : SubRefuteFrom 1572870 (inpA 2209) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s154
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q156 : RootFree 40812150822 (inpA 2209) 6 [] := prove_rootFreeS (target := 4304404514) (ngoal := 36507746308) (m60 := 1048575) (guard := 2080) (binit := 2209) (lanes := [(38664142884,5),(1572870,4)]) (by decide +kernel) (bc t152 (bc t155 ball_nil)) (by decide +kernel)
lemma s157 : SubRefuteFrom 40812150822 (inpA 2209) 6 := subRefuteFrom_of_rootFree q156
lemma t158 : SubRefuteFrom 40812150822 (inpA 2721) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s157
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q159 : RootFree 49404182574 (inpA 2721) 7 [] := prove_rootFreeS (target := 12896436266) (ngoal := 36507746308) (m60 := 4294967295) (guard := 32) (binit := 32) (lanes := [(40812150822,7)]) (by decide +kernel) (bc t158 ball_nil) (by decide +kernel)
lemma s160 : SubRefuteFrom 49404182574 (inpA 2721) 7 := subRefuteFrom_of_rootFree q159
lemma t161 : SubRefuteFrom 49404182574 (inpA 2725) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s160
lemma t162 : SubRefuteFrom 3727374 (inpA 2725) 6 := transportA [(32,35),(31,35),(23,35),(21,35),(15,32),(14,31),(13,23),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s157
lemma t163 : SubRefuteFrom 10117158 (inpA 2725) 6 := transportA [(17,35),(14,32),(13,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s157
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q164 : RootFree 49404370990 (inpA 2725) 9 [] := prove_rootFreeS (target := 12896452650) (ngoal := 36507918340) (m60 := 0x7fffffffffffffff) (guard := 8521760) (binit := 9054305) (lanes := [(47256354860,8),(49404182574,8),(3727374,7),(10117158,7)]) (by decide +kernel) (bc t151 (bc t161 (bc t162 (bc t163 ball_nil)))) (by decide +kernel)
lemma s165 : SubRefuteFrom 49404370990 (inpA 2725) 9 := subRefuteFrom_of_rootFree q164
lemma t166 : SubRefuteFrom 49404370990 (inpA 2727) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s165
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q167 : RootFree 49404373934 (inpA 2727) 10 [8726282760, 34905131040] := prove_rootFreeS (target := 12896454954) (ngoal := 36507918980) (m60 := 0x7ffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(49404370990,10)]) (by decide +kernel) (bc t166 ball_nil) (by decide +kernel)
lemma t168 : SubRefuteFrom 12250030 (inpA 2983) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s63
lemma t169 : SubRefuteFrom 12061614 (inpA 2979) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s54
lemma t170 : SubRefuteFrom 49404182574 (inpA 2979) 6 := transportA [(33,35),(21,23),(11,33),(9,35),(8,32),(7,31),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s54
lemma t171 : SubRefuteFrom 3670926 (inpA 2979) 5 := transportA [(20,21),(18,19),(9,15),(8,14),(7,12),(3,8),(2,9),(1,7),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s27
lemma t172 : SubRefuteFrom 40812150822 (inpA 2979) 5 := transportA [(32,35),(31,35),(23,32),(21,23),(20,23),(19,31),(18,19),(15,35),(14,32),(12,31),(5,32),(3,32),(2,35),(1,31),(0,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s27
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q173 : RootFree 49404185518 (inpA 2979) 8 [] := prove_rootFreeS (target := 12896438570) (ngoal := 36507746948) (m60 := 0xfffffffffffffff) (guard := 8521760) (binit := 9054305) (lanes := [(12061614,7),(49404182574,7),(3670926,6),(40812150822,6)]) (by decide +kernel) (bc t169 (bc t170 (bc t171 (bc t172 ball_nil)))) (by decide +kernel)
lemma s174 : SubRefuteFrom 49404185518 (inpA 2979) 8 := subRefuteFrom_of_rootFree q173
lemma t175 : SubRefuteFrom 49404185518 (inpA 2983) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s174
lemma t176 : SubRefuteFrom 49404370990 (inpA 2983) 8 := transportA [(33,35),(21,23),(15,17),(11,33),(9,35),(8,32),(7,31),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s63
abbrev L177 : List (ℕ × ℕ) := [(12250030,9),(49404185518,9),(49404370990,9)]
abbrev I177 : List W := mkInpwA 49404373934 12896454954 L177 (inpA 2983)
abbrev f177 (k : ℕ) (s : St) : Bool := !noptF 49404373934 12896454954 36507918980 0x7ffffffffffffffffffffffff 133152 k s.ls s.pz s.ws
abbrev r177 : List St := (I177.sublists.filter (fun l => reqIn 49404373934 [4363141380, 8726282760, 34905131040] l && okRoot 0x7ffffffffffffffffffffffff 133152 137313 10 l)).map (fun l => ⟨0, Nat.sub 137313 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c177 : checkNodeS 49404373934 12896454954 36507918980 0x7ffffffffffffffffffffffff 133152 137313 10 L177 = true := by decide +kernel
def o177_0k : List St := ((r177).take 1).flatMap (kidsL 49404373934 0x7ffffffffffffffffffffffff 133152 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o177_0s_0 : ((o177_0k).take 17).all (f177 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o177_0s_1 : ((o177_0k).drop 17).all (f177 9) = true := by decide +kernel
lemma o177_0s : (o177_0k).all (f177 9) = true := all_first (o177_0k) (f177 9) 17 o177_0s_0 o177_0s_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o177_0 : ((r177).take 1).all (f177 10) = true := expand_refute 49404373934 12896454954 36507918980 0x7ffffffffffffffffffffffff 133152 7 ((r177).take 1) (by decide +kernel) o177_0s
def o177_1k : List St := ((r177).drop 1).flatMap (kidsL 49404373934 0x7ffffffffffffffffffffffff 133152 9)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o177_1s_0 : ((o177_1k).take 24).all (f177 9) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o177_1s_1 : ((o177_1k).drop 24).all (f177 9) = true := by decide +kernel
lemma o177_1s : (o177_1k).all (f177 9) = true := all_first (o177_1k) (f177 9) 24 o177_1s_0 o177_1s_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o177_1 : ((r177).drop 1).all (f177 10) = true := expand_refute 49404373934 12896454954 36507918980 0x7ffffffffffffffffffffffff 133152 7 ((r177).drop 1) (by decide +kernel) o177_1s
lemma o177 : (r177).all (f177 10) = true := all_first (r177) (f177 10) 1 o177_0 o177_1
lemma q177 : RootFree 49404373934 (inpA 2983) 10 [4363141380, 8726282760, 34905131040] := prove_rootFreeS c177 (bc t168 (bc t175 (bc t176 ball_nil))) o177
lemma q178 : RootFree 49404373934 (inpA 2983) 10 [8726282760, 34905131040] := rootFree_split 4363141380 (by decide +kernel) q167 q177
lemma q179 : RootFree 49404373934 (inpA 2983) 10 [34905131040] := rootFree_split 8726282760 (by decide +kernel) q142 q178
lemma q180 : RootFree 49404373934 (inpA 2983) 10 [] := rootFree_split 34905131040 (by decide +kernel) q135 q179
lemma s181 : SubRefuteFrom 49404373934 (inpA 2983) 10 := subRefuteFrom_of_rootFree q180
lemma t182 : SubRefuteFrom 49404373934 (inpA 3047) 10 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s181
lemma t183 : SubRefuteFrom 3933135 (inpA 995) 7 := transportA [(9,15),(8,14),(7,13),(6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s33
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q184 : RootFree 16110060495 (inpA 995) 8 [] := prove_rootFreeS (target := 13961789770) (ngoal := 2148270725) (m60 := 0x7fffffffffffffff) (guard := 32) (binit := 32) (lanes := [(3933135,8)]) (by decide +kernel) (bc t183 ball_nil) (by decide +kernel)
lemma s185 : SubRefuteFrom 16110060495 (inpA 995) 8 := subRefuteFrom_of_rootFree q184
lemma t186 : SubRefuteFrom 16110060495 (inpA 3043) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s185
lemma t187 : SubRefuteFrom 41886157287 (inpA 3043) 8 := transportA [(33,35),(21,23),(11,35),(9,35),(8,32),(7,31),(6,30),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s185
lemma t188 : SubRefuteFrom 2884299 (inpA 2755) 5 := transportA [(20,21),(18,19),(9,14),(7,13),(6,12),(3,9),(2,9),(1,6),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s22
lemma t189 : SubRefuteFrom 10750528 (inpA 2755) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q190 : RootFree 11274987 (inpA 2755) 6 [] := prove_rootFreeS (target := 10487914) (ngoal := 787073) (m60 := 34359738367) (guard := 2080) (binit := 2144) (lanes := [(2884299,6),(10750528,5)]) (by decide +kernel) (bc t188 (bc t189 ball_nil)) (by decide +kernel)
lemma s191 : SubRefuteFrom 11274987 (inpA 2755) 6 := subRefuteFrom_of_rootFree q190
lemma t192 : SubRefuteFrom 11274987 (inpA 2787) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s191
lemma t193 : SubRefuteFrom 9666036288 (inpA 739) 4 := transportA [(30,33),(23,30),(21,30),(17,33),(12,30),(11,33),(9,11),(6,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s84
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q194 : RootFree 11814044363 (inpA 739) 6 [] := prove_rootFreeS (target := 9665773642) (ngoal := 2148270721) (m60 := 68719476735) (guard := 32) (binit := 33) (lanes := [(9666036288,5)]) (by decide +kernel) (bc t193 ball_nil) (by decide +kernel)
lemma s195 : SubRefuteFrom 11814044363 (inpA 739) 6 := subRefuteFrom_of_rootFree q194
lemma t196 : SubRefuteFrom 11814044363 (inpA 2787) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s195
lemma t197 : SubRefuteFrom 37590141155 (inpA 2787) 6 := transportA [(33,35),(21,23),(11,35),(9,35),(7,31),(6,30),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s195
lemma t198 : SubRefuteFrom 46182170667 (inpA 2787) 6 := transportA [(33,35),(21,23),(11,33),(9,35),(7,31),(6,30),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s191
lemma t199 : SubRefuteFrom 46182173376 (inpA 2787) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s95
lemma t200 : SubRefuteFrom 9666036288 (inpA 2787) 4 := transportA [(30,33),(23,30),(21,30),(17,33),(12,30),(11,33),(9,11),(6,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s84
lemma t201 : SubRefuteFrom 35442133056 (inpA 2787) 4 := transportA [(17,35),(12,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s84
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q202 : RootFree 46182173419 (inpA 2787) 8 [] := prove_rootFreeS (target := 9674164330) (ngoal := 36508009089) (m60 := 0x7fffffffffffffff) (guard := 0x20820820820) (binit := 0x238e1861861) (lanes := [(11274987,7),(11814044363,7),(37590141155,7),(46182170667,7),(46182173376,7),(9666036288,5),(35442133056,5)]) (by decide +kernel) (bc t192 (bc t196 (bc t197 (bc t198 (bc t199 (bc t200 (bc t201 ball_nil))))))) (by decide +kernel)
lemma s203 : SubRefuteFrom 46182173419 (inpA 2787) 8 := subRefuteFrom_of_rootFree q202
lemma t204 : SubRefuteFrom 46182173419 (inpA 3043) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s203
lemma t205 : SubRefuteFrom 3408717 (inpA 2915) 5 := transportA [(9,15),(8,14),(6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s27
lemma t206 : SubRefuteFrom 39738146853 (inpA 2915) 5 := transportA [(32,35),(30,32),(23,30),(21,23),(15,35),(14,32),(12,30),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s27
lemma t207 : SubRefuteFrom 39738146816 (inpA 2402) 4 := transportA [(30,35),(23,30),(21,23),(20,30),(11,32),(9,35),(6,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q208 : RootFree 39738149184 (inpA 2402) 5 [] := prove_rootFreeS (target := 5378148672) (ngoal := 34360000512) (m60 := 16383) (guard := 32) (binit := 32) (lanes := [(39738146816,5)]) (by decide +kernel) (bc t207 ball_nil) (by decide +kernel)
lemma s209 : SubRefuteFrom 39738149184 (inpA 2402) 5 := subRefuteFrom_of_rootFree q208
lemma t210 : SubRefuteFrom 39738149184 (inpA 2915) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s209
lemma t211 : SubRefuteFrom 10750528 (inpA 2915) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s5
lemma t212 : SubRefuteFrom 44034162688 (inpA 2915) 4 := transportA [(33,35),(21,23),(11,33),(9,35),(6,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q213 : RootFree 48330181485 (inpA 2915) 8 [] := prove_rootFreeS (target := 13970180456) (ngoal := 34360001029) (m60 := 0x7fffffffffffff) (guard := 545392672) (binit := 596519074) (lanes := [(3408717,6),(39738146853,6),(39738149184,6),(10750528,5),(44034162688,5)]) (by decide +kernel) (bc t205 (bc t206 (bc t210 (bc t211 (bc t212 ball_nil))))) (by decide +kernel)
lemma s214 : SubRefuteFrom 48330181485 (inpA 2915) 8 := subRefuteFrom_of_rootFree q213
lemma t215 : SubRefuteFrom 48330181485 (inpA 3043) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s214
lemma t216 : SubRefuteFrom 49404185518 (inpA 3043) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s174
lemma t217 : SubRefuteFrom 12323823 (inpA 3043) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s69
lemma t218 : SubRefuteFrom 50478186543 (inpA 3043) 8 := transportA [(33,35),(21,23),(11,33),(9,35),(8,32),(7,31),(6,30),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s69
lemma t219 : SubRefuteFrom 10226151 (inpA 3043) 6 := transportA [(20,21),(18,19),(8,9),(5,11),(3,8),(2,3),(1,6),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s191
lemma t220 : SubRefuteFrom 39738149184 (inpA 3043) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s209
lemma t221 : SubRefuteFrom 35442133056 (inpA 2658) 4 := transportA [(17,35),(12,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s84
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q222 : RootFree 44034165312 (inpA 2658) 5 [] := prove_rootFreeS (target := 9674164288) (ngoal := 34360001024) (m60 := 262143) (guard := 32) (binit := 32) (lanes := [(35442133056,5)]) (by decide +kernel) (bc t221 ball_nil) (by decide +kernel)
lemma s223 : SubRefuteFrom 44034165312 (inpA 2658) 5 := subRefuteFrom_of_rootFree q222
lemma t224 : SubRefuteFrom 44034165312 (inpA 3043) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s223
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q225 : RootFree 50478189551 (inpA 3043) 10 [] := prove_rootFreeS (target := 13970180458) (ngoal := 36508009093) (m60 := 0xffffffffffffffffffffffff) (guard := 0x820820820820820) (binit := 0x9248e1861861861) (lanes := [(16110060495,9),(41886157287,9),(46182173419,9),(48330181485,9),(49404185518,9),(12323823,9),(50478186543,9),(10226151,7),(39738149184,6),(44034165312,6)]) (by decide +kernel) (bc t186 (bc t187 (bc t204 (bc t215 (bc t216 (bc t217 (bc t218 (bc t219 (bc t220 (bc t224 ball_nil)))))))))) (by decide +kernel)
lemma s226 : SubRefuteFrom 50478189551 (inpA 3043) 10 := subRefuteFrom_of_rootFree q225
lemma t227 : SubRefuteFrom 50478189551 (inpA 3047) 10 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s226
lemma t228 : SubRefuteFrom 46182349504 (inpA 3046) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s98
lemma t229 : SubRefuteFrom 44034333248 (inpA 2918) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s89
lemma t230 : SubRefuteFrom 11983680 (inpA 2918) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s15
lemma t231 : SubRefuteFrom 48330362880 (inpA 2918) 7 := transportA [(33,35),(21,23),(15,17),(11,33),(9,35),(8,32),(6,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s15
lemma t232 : SubRefuteFrom 9853248 (inpA 2918) 5 := transportA [(17,35),(14,32),(12,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s209
lemma t233 : SubRefuteFrom 13962104832 (inpA 2918) 5 := transportA [(33,35),(21,23),(15,33),(14,32),(12,30),(11,33),(8,32),(6,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s209
lemma t234 : SubRefuteFrom 39738149184 (inpA 2918) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s209
lemma t235 : SubRefuteFrom 3408704 (inpA 2918) 4 := transportA [(20,23),(8,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q236 : RootFree 48330365760 (inpA 2918) 9 [] := prove_rootFreeS (target := 13970200896) (ngoal := 34360164864) (m60 := 0x7fffffffffffff) (guard := 0x20820820820) (binit := 0x248e38e1860) (lanes := [(44034333248,9),(11983680,8),(48330362880,8),(9853248,6),(13962104832,6),(39738149184,6),(3408704,5)]) (by decide +kernel) (bc t229 (bc t230 (bc t231 (bc t232 (bc t233 (bc t234 (bc t235 ball_nil))))))) (by decide +kernel)
lemma s237 : SubRefuteFrom 48330365760 (inpA 2918) 9 := subRefuteFrom_of_rootFree q236
lemma t238 : SubRefuteFrom 48330365760 (inpA 3046) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s237
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q239 : RootFree 50478382016 (inpA 3046) 10 [] := prove_rootFreeS (target := 13970200896) (ngoal := 36508181120) (m60 := 0x7ffffffffffffffffffffffff) (guard := 2080) (binit := 2080) (lanes := [(46182349504,10),(48330365760,10)]) (by decide +kernel) (bc t228 (bc t238 ball_nil)) (by decide +kernel)
lemma s240 : SubRefuteFrom 50478382016 (inpA 3046) 10 := subRefuteFrom_of_rootFree q239
lemma t241 : SubRefuteFrom 50478382016 (inpA 3047) 10 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s240
lemma t242 : SubRefuteFrom 13962104845 (inpA 2661) 7 := transportA [(33,35),(31,33),(30,35),(21,32),(20,23),(19,23),(18,31),(15,23),(14,19),(12,21),(5,21),(3,33),(2,15),(1,3),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s125
lemma t243 : SubRefuteFrom 47256354860 (inpA 2661) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s150
lemma t244 : SubRefuteFrom 48330178605 (inpA 2661) 7 := transportA [(30,31),(20,23),(18,19),(5,32),(3,33),(2,35),(1,30),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s125
lemma t245 : SubRefuteFrom 48330362880 (inpA 2661) 7 := transportA [(21,32),(18,30),(15,35),(14,23),(12,18),(5,12),(3,30),(2,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s150
lemma t246 : SubRefuteFrom 9850917 (inpA 2661) 6 := transportA [(20,23),(18,19),(12,13),(5,14),(2,17),(1,12),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s104
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q247 : RootFree 48330362925 (inpA 2661) 9 [] := prove_rootFreeS (target := 13970198568) (ngoal := 34360164357) (m60 := 0xfffffffffffffff) (guard := 545392672) (binit := 579213409) (lanes := [(13962104845,8),(47256354860,8),(48330178605,8),(48330362880,8),(9850917,7)]) (by decide +kernel) (bc t242 (bc t243 (bc t244 (bc t245 (bc t246 ball_nil))))) (by decide +kernel)
lemma t248 : SubRefuteFrom 3461133 (inpA 2405) 6 := transportA [(32,35),(31,32),(23,35),(21,35),(20,21),(19,32),(18,32),(15,31),(14,23),(12,19),(5,14),(3,5),(2,15),(1,12),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s157
lemma t249 : SubRefuteFrom 44034330624 (inpA 2405) 6 := transportA [(32,33),(30,31),(23,33),(20,21),(18,19),(17,30),(15,18),(5,30),(2,18),(1,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s157
lemma t250 : SubRefuteFrom 3194892 (inpA 2341) 4 := transportA [(32,35),(23,35),(21,35),(15,32),(14,23),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s110
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q251 : RootFree 47256354860 (inpA 2341) 6 [] := prove_rootFreeS (target := 12896452648) (ngoal := 34359902212) (m60 := 4294967295) (guard := 32) (binit := 33) (lanes := [(3194892,5)]) (by decide +kernel) (bc t250 ball_nil) (by decide +kernel)
lemma s252 : SubRefuteFrom 47256354860 (inpA 2341) 6 := subRefuteFrom_of_rootFree q251
lemma t253 : SubRefuteFrom 47256354860 (inpA 2405) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s252
lemma t254 : SubRefuteFrom 48330178605 (inpA 2405) 6 := transportA [(20,33),(17,30),(15,18),(14,30),(3,23),(2,35),(0,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s252
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q255 : RootFree 48330362925 (inpA 2405) 9 [4363141380] := prove_rootFreeS (target := 13970198568) (ngoal := 34360164357) (m60 := 0xfffffffffffffff) (guard := 8521760) (binit := 9054370) (lanes := [(3461133,7),(44034330624,7),(47256354860,7),(48330178605,7)]) (by decide +kernel) (bc t248 (bc t249 (bc t253 (bc t254 ball_nil)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q256 : RootFree 2396160 (inpA 516) 3 [] := prove_rootFreeS (target := 2101248) (ngoal := 294912) (m60 := 15) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s257 : SubRefuteFrom 2396160 (inpA 516) 3 := subRefuteFrom_of_rootFree q256
lemma t258 : SubRefuteFrom 2396160 (inpA 2596) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s257
lemma t259 : SubRefuteFrom 8785920 (inpA 2596) 3 := transportA [(21,23),(15,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s257
lemma t260 : SubRefuteFrom 35442130944 (inpA 2596) 3 := transportA [(30,35),(23,30),(21,23),(15,35),(12,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s257
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q261 : RootFree 44034330624 (inpA 2596) 7 [] := prove_rootFreeS (target := 9674166272) (ngoal := 34360164352) (m60 := 1048575) (guard := 133152) (binit := 145635) (lanes := [(2396160,4),(8785920,4),(35442130944,4)]) (by decide +kernel) (bc t258 (bc t259 (bc t260 ball_nil))) (by decide +kernel)
lemma s262 : SubRefuteFrom 44034330624 (inpA 2596) 7 := subRefuteFrom_of_rootFree q261
lemma t263 : SubRefuteFrom 44034330624 (inpA 2852) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s262
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q264 : RootFree 48330362880 (inpA 2852) 8 [] := prove_rootFreeS (target := 13970198528) (ngoal := 34360164352) (m60 := 4294967295) (guard := 32) (binit := 32) (lanes := [(44034330624,8)]) (by decide +kernel) (bc t263 ball_nil) (by decide +kernel)
lemma s265 : SubRefuteFrom 48330362880 (inpA 2852) 8 := subRefuteFrom_of_rootFree q264
lemma t266 : SubRefuteFrom 48330362880 (inpA 2853) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s265
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q267 : RootFree 48330362925 (inpA 2853) 9 [8726282760, 4363141380] := prove_rootFreeS (target := 13970198568) (ngoal := 34360164357) (m60 := 0xfffffffffffffff) (guard := 32) (binit := 32) (lanes := [(48330362880,9)]) (by decide +kernel) (bc t266 ball_nil) (by decide +kernel)
lemma t268 : SubRefuteFrom 44034330624 (inpA 2917) 6 := transportA [(33,35),(21,23),(15,17),(11,33),(9,35),(6,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s10
lemma t269 : SubRefuteFrom 9850917 (inpA 2885) 5 := transportA [(21,23),(15,17),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s27
lemma t270 : SubRefuteFrom 11714604 (inpA 2885) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s46
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q271 : RootFree 10915840 (inpA 2628) 3 [] := prove_rootFreeS (target := 10489856) (ngoal := 425984) (m60 := 511) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s272 : SubRefuteFrom 10915840 (inpA 2628) 3 := subRefuteFrom_of_rootFree q271
lemma t273 : SubRefuteFrom 10915840 (inpA 2885) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s272
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q274 : RootFree 11980845 (inpA 2885) 6 [] := prove_rootFreeS (target := 11554856) (ngoal := 425989) (m60 := 34359738367) (guard := 133152) (binit := 141408) (lanes := [(9850917,6),(11714604,5),(10915840,4)]) (by decide +kernel) (bc t269 (bc t270 (bc t273 ball_nil))) (by decide +kernel)
lemma s275 : SubRefuteFrom 11980845 (inpA 2885) 6 := subRefuteFrom_of_rootFree q274
lemma t276 : SubRefuteFrom 11980845 (inpA 2917) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s275
lemma t277 : SubRefuteFrom 48330178605 (inpA 2917) 6 := transportA [(33,35),(32,35),(30,33),(21,23),(20,23),(19,30),(18,30),(11,32),(9,35),(8,33),(7,30),(5,33),(3,32),(2,35),(1,30),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s54
lemma t278 : SubRefuteFrom 9850917 (inpA 2917) 5 := transportA [(21,23),(15,17),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s27
lemma t279 : SubRefuteFrom 39738146816 (inpA 2917) 4 := transportA [(30,35),(23,30),(21,23),(20,30),(11,32),(9,35),(6,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q280 : RootFree 48330362925 (inpA 2917) 9 [1090785345, 8726282760, 4363141380] := prove_rootFreeS (target := 13970198568) (ngoal := 34360164357) (m60 := 0xfffffffffffffff) (guard := 545392672) (binit := 613296290) (lanes := [(44034330624,7),(11980845,7),(48330178605,7),(9850917,6),(39738146816,5)]) (by decide +kernel) (bc t268 (bc t276 (bc t277 (bc t278 (bc t279 ball_nil))))) (by decide +kernel)
lemma q281 : RootFree 48330362925 (inpA 2917) 9 [8726282760, 4363141380] := rootFree_split 1090785345 (by decide +kernel) q267 q280
lemma q282 : RootFree 48330362925 (inpA 2917) 9 [4363141380] := rootFree_split 8726282760 (by decide +kernel) q255 q281
lemma q283 : RootFree 48330362925 (inpA 2917) 9 [] := rootFree_split 4363141380 (by decide +kernel) q247 q282
lemma s284 : SubRefuteFrom 48330362925 (inpA 2917) 9 := subRefuteFrom_of_rootFree q283
lemma t285 : SubRefuteFrom 48330362925 (inpA 3047) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s284
lemma t286 : SubRefuteFrom 10385895 (inpA 3047) 8 := transportA [(32,33),(31,33),(30,33),(23,33),(21,23),(17,32),(14,31),(13,30),(12,21),(11,17),(9,17),(8,14),(7,13),(6,12),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s185
lemma t287 : SubRefuteFrom 16110120975 (inpA 3047) 8 := transportA [(9,15),(8,14),(7,13),(6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s185
abbrev L288 : List (ℕ × ℕ) := [(12516335,11),(46182349547,11),(49404373934,11),(50478189551,11),(50478382016,11),(48330362925,10),(10385895,9),(16110120975,9)]
abbrev I288 : List W := mkInpwA 50478382063 13970200938 L288 (inpA 3047)
abbrev f288 (k : ℕ) (s : St) : Bool := !noptF 50478382063 13970200938 36508181125 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820 k s.ls s.pz s.ws
abbrev r288 : List St := (I288.sublists.filter (fun l => reqIn 50478382063 [] l && okRoot 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820 0x8e38a1861861 12 l)).map (fun l => ⟨0, Nat.sub 0x8e38a1861861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c288 : checkNodeS 50478382063 13970200938 36508181125 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820 0x8e38a1861861 12 L288 = true := by decide +kernel
def o288_0k : List St := ((r288).take 1).flatMap (kidsL 50478382063 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_0s_0 : ((o288_0k).take 2).all (f288 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_0s_1 : (((o288_0k).drop 2).take 1).all (f288 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_0s_2 : ((o288_0k).drop 3).all (f288 11) = true := by decide +kernel
lemma o288_0s : (o288_0k).all (f288 11) = true := all_first (o288_0k) (f288 11) 2 o288_0s_0 (all_next (o288_0k) (f288 11) 2 1 o288_0s_1 o288_0s_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_0 : ((r288).take 1).all (f288 12) = true := expand_refute 50478382063 13970200938 36508181125 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820 9 ((r288).take 1) (by decide +kernel) o288_0s
def o288_1k : List St := (((r288).drop 1).take 1).flatMap (kidsL 50478382063 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_1s_0 : ((o288_1k).take 4).all (f288 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_1s_1 : (((o288_1k).drop 4).take 3).all (f288 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_1s_2 : ((o288_1k).drop 7).all (f288 11) = true := by decide +kernel
lemma o288_1s : (o288_1k).all (f288 11) = true := all_first (o288_1k) (f288 11) 4 o288_1s_0 (all_next (o288_1k) (f288 11) 4 3 o288_1s_1 o288_1s_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_1 : (((r288).drop 1).take 1).all (f288 12) = true := expand_refute 50478382063 13970200938 36508181125 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820 9 (((r288).drop 1).take 1) (by decide +kernel) o288_1s
def o288_2k : List St := (((r288).drop 2).take 1).flatMap (kidsL 50478382063 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_2s_0 : ((o288_2k).take 1).all (f288 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_2s_1 : (((o288_2k).drop 1).take 3).all (f288 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_2s_2 : (((o288_2k).drop 4).take 4).all (f288 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_2s_3 : ((o288_2k).drop 8).all (f288 11) = true := by decide +kernel
lemma o288_2s : (o288_2k).all (f288 11) = true := all_first (o288_2k) (f288 11) 1 o288_2s_0 (all_next (o288_2k) (f288 11) 1 3 o288_2s_1 (all_next (o288_2k) (f288 11) 4 4 o288_2s_2 o288_2s_3))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_2 : (((r288).drop 2).take 1).all (f288 12) = true := expand_refute 50478382063 13970200938 36508181125 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820 9 (((r288).drop 2).take 1) (by decide +kernel) o288_2s
def o288_3k : List St := (((r288).drop 3).take 1).flatMap (kidsL 50478382063 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_3s_0 : ((o288_3k).take 5).all (f288 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_3s_1 : (((o288_3k).drop 5).take 6).all (f288 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_3s_2 : (((o288_3k).drop 11).take 2).all (f288 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_3s_3 : ((o288_3k).drop 13).all (f288 11) = true := by decide +kernel
lemma o288_3s : (o288_3k).all (f288 11) = true := all_first (o288_3k) (f288 11) 5 o288_3s_0 (all_next (o288_3k) (f288 11) 5 6 o288_3s_1 (all_next (o288_3k) (f288 11) 11 2 o288_3s_2 o288_3s_3))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_3 : (((r288).drop 3).take 1).all (f288 12) = true := expand_refute 50478382063 13970200938 36508181125 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820 9 (((r288).drop 3).take 1) (by decide +kernel) o288_3s
def o288_4k : List St := (((r288).drop 4).take 1).flatMap (kidsL 50478382063 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_4s_0 : ((o288_4k).take 1).all (f288 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_4s_1 : (((o288_4k).drop 1).take 1).all (f288 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_4s_2 : (((o288_4k).drop 2).take 1).all (f288 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_4s_3 : (((o288_4k).drop 3).take 2).all (f288 11) = true := by decide +kernel
def o288_4s_4k : List St := (((o288_4k).drop 5).take 1).flatMap (kidsL 50478382063 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_4s_4s_0 : ((o288_4s_4k).take 9).all (f288 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_4s_4s_1 : ((o288_4s_4k).drop 9).all (f288 10) = true := by decide +kernel
lemma o288_4s_4s : (o288_4s_4k).all (f288 10) = true := all_first (o288_4s_4k) (f288 10) 9 o288_4s_4s_0 o288_4s_4s_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_4s_4 : (((o288_4k).drop 5).take 1).all (f288 11) = true := expand_refute 50478382063 13970200938 36508181125 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820 8 (((o288_4k).drop 5).take 1) (by decide +kernel) o288_4s_4s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_4s_5 : (((o288_4k).drop 6).take 4).all (f288 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_4s_6 : ((o288_4k).drop 10).all (f288 11) = true := by decide +kernel
lemma o288_4s : (o288_4k).all (f288 11) = true := all_first (o288_4k) (f288 11) 1 o288_4s_0 (all_next (o288_4k) (f288 11) 1 1 o288_4s_1 (all_next (o288_4k) (f288 11) 2 1 o288_4s_2 (all_next (o288_4k) (f288 11) 3 2 o288_4s_3 (all_next (o288_4k) (f288 11) 5 1 o288_4s_4 (all_next (o288_4k) (f288 11) 6 4 o288_4s_5 o288_4s_6)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_4 : (((r288).drop 4).take 1).all (f288 12) = true := expand_refute 50478382063 13970200938 36508181125 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820 9 (((r288).drop 4).take 1) (by decide +kernel) o288_4s
def o288_5k : List St := ((r288).drop 5).flatMap (kidsL 50478382063 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820 11)
def o288_5s_0k : List St := ((o288_5k).take 1).flatMap (kidsL 50478382063 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_5s_0s_0 : ((o288_5s_0k).take 8).all (f288 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_5s_0s_1 : (((o288_5s_0k).drop 8).take 3).all (f288 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_5s_0s_2 : ((o288_5s_0k).drop 11).all (f288 10) = true := by decide +kernel
lemma o288_5s_0s : (o288_5s_0k).all (f288 10) = true := all_first (o288_5s_0k) (f288 10) 8 o288_5s_0s_0 (all_next (o288_5s_0k) (f288 10) 8 3 o288_5s_0s_1 o288_5s_0s_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_5s_0 : ((o288_5k).take 1).all (f288 11) = true := expand_refute 50478382063 13970200938 36508181125 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820 8 ((o288_5k).take 1) (by decide +kernel) o288_5s_0s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_5s_1 : (((o288_5k).drop 1).take 2).all (f288 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_5s_2 : (((o288_5k).drop 3).take 2).all (f288 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_5s_3 : (((o288_5k).drop 5).take 1).all (f288 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_5s_4 : (((o288_5k).drop 6).take 1).all (f288 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_5s_5 : (((o288_5k).drop 7).take 2).all (f288 11) = true := by decide +kernel
def o288_5s_6k : List St := (((o288_5k).drop 9).take 1).flatMap (kidsL 50478382063 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_5s_6s_0 : ((o288_5s_6k).take 14).all (f288 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_5s_6s_1 : ((o288_5s_6k).drop 14).all (f288 10) = true := by decide +kernel
lemma o288_5s_6s : (o288_5s_6k).all (f288 10) = true := all_first (o288_5s_6k) (f288 10) 14 o288_5s_6s_0 o288_5s_6s_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_5s_6 : (((o288_5k).drop 9).take 1).all (f288 11) = true := expand_refute 50478382063 13970200938 36508181125 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820 8 (((o288_5k).drop 9).take 1) (by decide +kernel) o288_5s_6s
def o288_5s_7k : List St := (((o288_5k).drop 10).take 1).flatMap (kidsL 50478382063 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_5s_7s_0 : ((o288_5s_7k).take 17).all (f288 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_5s_7s_1 : ((o288_5s_7k).drop 17).all (f288 10) = true := by decide +kernel
lemma o288_5s_7s : (o288_5s_7k).all (f288 10) = true := all_first (o288_5s_7k) (f288 10) 17 o288_5s_7s_0 o288_5s_7s_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_5s_7 : (((o288_5k).drop 10).take 1).all (f288 11) = true := expand_refute 50478382063 13970200938 36508181125 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820 8 (((o288_5k).drop 10).take 1) (by decide +kernel) o288_5s_7s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_5s_8 : (((o288_5k).drop 11).take 4).all (f288 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_5s_9 : (((o288_5k).drop 15).take 2).all (f288 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_5s_10 : ((o288_5k).drop 17).all (f288 11) = true := by decide +kernel
lemma o288_5s : (o288_5k).all (f288 11) = true := all_first (o288_5k) (f288 11) 1 o288_5s_0 (all_next (o288_5k) (f288 11) 1 2 o288_5s_1 (all_next (o288_5k) (f288 11) 3 2 o288_5s_2 (all_next (o288_5k) (f288 11) 5 1 o288_5s_3 (all_next (o288_5k) (f288 11) 6 1 o288_5s_4 (all_next (o288_5k) (f288 11) 7 2 o288_5s_5 (all_next (o288_5k) (f288 11) 9 1 o288_5s_6 (all_next (o288_5k) (f288 11) 10 1 o288_5s_7 (all_next (o288_5k) (f288 11) 11 4 o288_5s_8 (all_next (o288_5k) (f288 11) 15 2 o288_5s_9 o288_5s_10)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o288_5 : ((r288).drop 5).all (f288 12) = true := expand_refute 50478382063 13970200938 36508181125 0x3ffffffffffffffffffffffffffffffffffffff 0x820820820820 9 ((r288).drop 5) (by decide +kernel) o288_5s
lemma o288 : (r288).all (f288 12) = true := all_first (r288) (f288 12) 1 o288_0 (all_next (r288) (f288 12) 1 1 o288_1 (all_next (r288) (f288 12) 2 1 o288_2 (all_next (r288) (f288 12) 3 1 o288_3 (all_next (r288) (f288 12) 4 1 o288_4 o288_5))))
lemma q288 : RootFree 50478382063 (inpA 3047) 12 [] := prove_rootFreeS c288 (bc t79 (bc t102 (bc t182 (bc t227 (bc t241 (bc t285 (bc t286 (bc t287 ball_nil)))))))) o288
lemma s289 : SubRefuteFrom 50478382063 (inpA 3047) 12 := subRefuteFrom_of_rootFree q288
lemma t290 : SubRefuteFrom 50478382063 (inpA 4071) 12 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s289
lemma t291 : SubRefuteFrom 2359872 (inpA 1606) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
lemma t292 : SubRefuteFrom 2396160 (inpA 1606) 3 := transportA [(9,15),(6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
lemma t293 : SubRefuteFrom 6292992 (inpA 1606) 3 := transportA [(18,22),(6,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q294 : RootFree 6657600 (inpA 1606) 6 [] := prove_rootFreeS (target := 2102336) (ngoal := 4555264) (m60 := 1048575) (guard := 133152) (binit := 141474) (lanes := [(2359872,4),(2396160,4),(6292992,4)]) (by decide +kernel) (bc t291 (bc t292 (bc t293 ball_nil))) (by decide +kernel)
lemma s295 : SubRefuteFrom 6657600 (inpA 1606) 6 := subRefuteFrom_of_rootFree q294
lemma t296 : SubRefuteFrom 6657600 (inpA 1735) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s295
lemma t297 : SubRefuteFrom 6817434 (inpA 1671) 5 := transportA [(21,22),(20,21),(19,22),(18,19),(12,14),(10,14),(9,13),(7,12),(4,9),(3,7),(2,9),(1,10),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s22
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q298 : RootFree 6923930 (inpA 1671) 6 [] := prove_rootFreeS (target := 2098186) (ngoal := 4825744) (m60 := 4294967295) (guard := 32) (binit := 32) (lanes := [(6817434,6)]) (by decide +kernel) (bc t297 ball_nil) (by decide +kernel)
lemma s299 : SubRefuteFrom 6923930 (inpA 1671) 6 := subRefuteFrom_of_rootFree q298
lemma t300 : SubRefuteFrom 6923930 (inpA 1735) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s299
lemma t301 : SubRefuteFrom 2884299 (inpA 1735) 5 := transportA [(20,21),(18,19),(9,14),(7,13),(6,12),(3,9),(2,9),(1,6),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s22
lemma t302 : SubRefuteFrom 2928651 (inpA 1735) 5 := transportA [(20,21),(18,19),(14,15),(3,15),(2,15),(1,12),(0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s22
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q303 : RootFree 7190235 (inpA 1735) 8 [] := prove_rootFreeS (target := 2102346) (ngoal := 5087889) (m60 := 0xfffffffffffffff) (guard := 8521760) (binit := 9054305) (lanes := [(6657600,7),(6923930,7),(2884299,6),(2928651,6)]) (by decide +kernel) (bc t296 (bc t300 (bc t301 (bc t302 ball_nil)))) (by decide +kernel)
lemma s304 : SubRefuteFrom 7190235 (inpA 1735) 8 := subRefuteFrom_of_rootFree q303
lemma t305 : SubRefuteFrom 7190235 (inpA 1991) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s304
lemma t306 : SubRefuteFrom 3993615 (inpA 1989) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s33
lemma t307 : SubRefuteFrom 3461133 (inpA 1861) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s27
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q308 : RootFree 7720989 (inpA 1861) 6 [] := prove_rootFreeS (target := 3166216) (ngoal := 4554773) (m60 := 34359738367) (guard := 32) (binit := 32) (lanes := [(3461133,6)]) (by decide +kernel) (bc t307 ball_nil) (by decide +kernel)
lemma s309 : SubRefuteFrom 7720989 (inpA 1861) 6 := subRefuteFrom_of_rootFree q308
lemma t310 : SubRefuteFrom 7720989 (inpA 1989) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s309
lemma t311 : SubRefuteFrom 7987230 (inpA 1989) 6 := transportA [(20,21),(18,19),(12,13),(4,16),(3,14),(2,15),(1,13),(0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s309
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q312 : RootFree 8253471 (inpA 1989) 8 [] := prove_rootFreeS (target := 3166218) (ngoal := 5087253) (m60 := 0x3fffffffffffff) (guard := 133152) (binit := 137312) (lanes := [(3993615,8),(7720989,7),(7987230,7)]) (by decide +kernel) (bc t306 (bc t310 (bc t311 ball_nil))) (by decide +kernel)
lemma s313 : SubRefuteFrom 8253471 (inpA 1989) 8 := subRefuteFrom_of_rootFree q312
lemma t314 : SubRefuteFrom 8253471 (inpA 1991) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s313
lemma t315 : SubRefuteFrom 3933135 (inpA 1991) 7 := transportA [(9,15),(8,14),(7,13),(6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s33
lemma t316 : SubRefuteFrom 6657600 (inpA 1862) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s295
lemma t317 : SubRefuteFrom 3461120 (inpA 1862) 4 := transportA [(20,23),(14,15),(11,14),(9,15),(6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s5
lemma t318 : SubRefuteFrom 7341824 (inpA 1862) 4 := transportA [(22,23),(20,22),(18,22),(10,11),(8,10),(6,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q319 : RootFree 7722816 (inpA 1862) 7 [] := prove_rootFreeS (target := 3167552) (ngoal := 4555264) (m60 := 34359738367) (guard := 133152) (binit := 141472) (lanes := [(6657600,7),(3461120,5),(7341824,5)]) (by decide +kernel) (bc t316 (bc t317 (bc t318 ball_nil))) (by decide +kernel)
lemma s320 : SubRefuteFrom 7722816 (inpA 1862) 7 := subRefuteFrom_of_rootFree q319
lemma t321 : SubRefuteFrom 7722816 (inpA 1991) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s320
lemma t322 : SubRefuteFrom 7866270 (inpA 1991) 7 := transportA [(18,22),(14,15),(13,15),(12,15),(10,15),(9,14),(8,13),(7,12),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s33
lemma t323 : SubRefuteFrom 1863687 (inpA 455) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s22
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q324 : RootFree 1864135 (inpA 455) 6 [] := prove_rootFreeS (target := 1069378) (ngoal := 794757) (m60 := 68719476735) (guard := 32) (binit := 32) (lanes := [(1863687,6)]) (by decide +kernel) (bc t323 ball_nil) (by decide +kernel)
lemma s325 : SubRefuteFrom 1864135 (inpA 455) 6 := subRefuteFrom_of_rootFree q324
lemma t326 : SubRefuteFrom 1864135 (inpA 1991) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s325
lemma t327 : SubRefuteFrom 5768598 (inpA 1991) 5 := transportA [(18,22),(13,14),(12,14),(10,14),(8,13),(7,12),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s22
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q328 : RootFree 8255455 (inpA 1991) 10 [] := prove_rootFreeS (target := 3167562) (ngoal := 5087893) (m60 := 0x7ffffffffffffffffffffffff) (guard := 0x20820820820) (binit := 0x248e28a2861) (lanes := [(7190235,9),(8253471,9),(3933135,8),(7722816,8),(7866270,8),(1864135,7),(5768598,6)]) (by decide +kernel) (bc t305 (bc t314 (bc t315 (bc t321 (bc t322 (bc t326 (bc t327 ball_nil))))))) (by decide +kernel)
lemma s329 : SubRefuteFrom 8255455 (inpA 1991) 10 := subRefuteFrom_of_rootFree q328
lemma t330 : SubRefuteFrom 8255455 (inpA 2023) 10 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s329
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q331 : RootFree 33294251999 (inpA 2023) 11 [] := prove_rootFreeS (target := 13961811274) (ngoal := 19332440725) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(8255455,11)]) (by decide +kernel) (bc t330 ball_nil) (by decide +kernel)
lemma s332 : SubRefuteFrom 33294251999 (inpA 2023) 11 := subRefuteFrom_of_rootFree q331
lemma t333 : SubRefuteFrom 33294251999 (inpA 4071) 11 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s332
lemma t334 : SubRefuteFrom 49404185518 (inpA 4003) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s174
lemma t335 : SubRefuteFrom 14159286 (inpA 3491) 6 := transportA [(21,22),(20,22),(19,22),(18,19),(9,10),(8,10),(7,8),(6,10),(5,11),(4,8),(3,8),(2,7),(1,10),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s191
lemma t336 : SubRefuteFrom 57996214326 (inpA 3491) 6 := transportA [(34,35),(32,34),(31,35),(23,32),(21,23),(20,23),(19,31),(18,19),(16,34),(15,35),(14,32),(12,31),(5,32),(4,34),(3,32),(2,35),(1,31),(0,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s309
lemma t337 : SubRefuteFrom 5768598 (inpA 3491) 5 := transportA [(18,22),(13,14),(12,14),(10,14),(8,13),(7,12),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s22
lemma t338 : SubRefuteFrom 40812150822 (inpA 3491) 5 := transportA [(32,35),(31,35),(23,32),(21,23),(20,23),(19,31),(18,19),(15,35),(14,32),(12,31),(5,32),(3,32),(2,35),(1,31),(0,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s27
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q339 : RootFree 57996217782 (inpA 3491) 8 [] := prove_rootFreeS (target := 4304407842) (ngoal := 53691809940) (m60 := 0xffffffffffffffff) (guard := 8521760) (binit := 9054305) (lanes := [(14159286,7),(57996214326,7),(5768598,6),(40812150822,6)]) (by decide +kernel) (bc t335 (bc t336 (bc t337 (bc t338 ball_nil)))) (by decide +kernel)
lemma s340 : SubRefuteFrom 57996217782 (inpA 3491) 8 := subRefuteFrom_of_rootFree q339
lemma t341 : SubRefuteFrom 57996217782 (inpA 4003) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s340
lemma t342 : SubRefuteFrom 62292233914 (inpA 4003) 8 := transportA [(32,33),(31,34),(20,21),(19,22),(8,9),(5,11),(4,7),(3,9),(2,9),(1,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s340
lemma t343 : SubRefuteFrom 64440241980 (inpA 4003) 8 := transportA [(32,33),(31,34),(20,21),(19,22),(7,10),(5,11),(4,10),(3,8),(2,9),(1,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s174
lemma t344 : SubRefuteFrom 16256958 (inpA 4003) 8 := transportA [(18,22),(6,10),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s69
lemma t345 : SubRefuteFrom 7866270 (inpA 4003) 7 := transportA [(18,22),(14,15),(13,15),(12,15),(10,15),(9,14),(8,13),(7,12),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s33
lemma t346 : SubRefuteFrom 40812150822 (inpA 4003) 5 := transportA [(32,35),(31,35),(23,32),(21,23),(20,23),(19,31),(18,19),(15,35),(14,32),(12,31),(5,32),(3,32),(2,35),(1,31),(0,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s27
lemma t347 : SubRefuteFrom 60144225792 (inpA 4003) 5 := transportA [(34,35),(33,34),(23,33),(22,35),(20,23),(18,22),(15,34),(14,33),(12,35),(11,33),(10,35),(9,34),(3,33),(2,35),(0,34)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s27
abbrev L348 : List (ℕ × ℕ) := [(49404185518,9),(57996217782,9),(62292233914,9),(64440241980,9),(16256958,9),(7866270,8),(40812150822,6),(60144225792,6)]
abbrev I348 : List W := mkInpwA 66588250046 12896439594 L348 (inpA 4003)
abbrev f348 (k : ℕ) (s : St) : Bool := !noptF 66588250046 12896439594 53691810452 0x7ffffffffffffffffffffffff 0x820820820820 k s.ls s.pz s.ws
abbrev r348 : List St := (I348.sublists.filter (fun l => reqIn 66588250046 [] l && okRoot 0x7ffffffffffffffffffffffff 0x820820820820 0x9248a1861861 10 l)).map (fun l => ⟨0, Nat.sub 0x9248a1861861 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c348 : checkNodeS 66588250046 12896439594 53691810452 0x7ffffffffffffffffffffffff 0x820820820820 0x9248a1861861 10 L348 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o348_0 : ((r348).take 3).all (f348 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o348_1 : ((r348).drop 3).all (f348 10) = true := by decide +kernel
lemma o348 : (r348).all (f348 10) = true := all_first (r348) (f348 10) 3 o348_0 o348_1
lemma q348 : RootFree 66588250046 (inpA 4003) 10 [] := prove_rootFreeS c348 (bc t334 (bc t341 (bc t342 (bc t343 (bc t344 (bc t345 (bc t346 (bc t347 ball_nil)))))))) o348
lemma s349 : SubRefuteFrom 66588250046 (inpA 4003) 10 := subRefuteFrom_of_rootFree q348
lemma t350 : SubRefuteFrom 66588250046 (inpA 4007) 10 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s349
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q351 : RootFree 66588503998 (inpA 4007) 11 [] := prove_rootFreeS (target := 12896455978) (ngoal := 53692048020) (m60 := 0xfffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(66588250046,11)]) (by decide +kernel) (bc t350 ball_nil) (by decide +kernel)
lemma s352 : SubRefuteFrom 66588503998 (inpA 4007) 11 := subRefuteFrom_of_rootFree q351
lemma t353 : SubRefuteFrom 66588503998 (inpA 4071) 11 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s352
lemma t354 : SubRefuteFrom 35442130944 (inpA 2209) 3 := transportA [(30,35),(23,30),(21,23),(15,35),(12,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s257
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q355 : RootFree 37590138915 (inpA 2209) 6 [] := prove_rootFreeS (target := 1082130466) (ngoal := 36508008449) (m60 := 1048575) (guard := 32) (binit := 34) (lanes := [(35442130944,4)]) (by decide +kernel) (bc t354 ball_nil) (by decide +kernel)
lemma s356 : SubRefuteFrom 37590138915 (inpA 2209) 6 := subRefuteFrom_of_rootFree q355
lemma t357 : SubRefuteFrom 37590138915 (inpA 2465) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s356
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q358 : RootFree 7518027783 (inpA 417) 5 [] := prove_rootFreeS (target := 5369757698) (ngoal := 2148270085) (m60 := 1048575) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s359 : SubRefuteFrom 7518027783 (inpA 417) 5 := subRefuteFrom_of_rootFree q358
lemma t360 : SubRefuteFrom 7518027783 (inpA 2465) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s359
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q361 : RootFree 39738146816 (inpA 2336) 4 [] := prove_rootFreeS (target := 5378146304) (ngoal := 34360000512) (m60 := 255) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s362 : SubRefuteFrom 39738146816 (inpA 2336) 4 := subRefuteFrom_of_rootFree q361
lemma t363 : SubRefuteFrom 39738146816 (inpA 2465) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s362
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q364 : RootFree 41886154791 (inpA 2465) 8 [] := prove_rootFreeS (target := 5378146338) (ngoal := 36508008453) (m60 := 68719476735) (guard := 133152) (binit := 145569) (lanes := [(37590138915,7),(7518027783,6),(39738146816,5)]) (by decide +kernel) (bc t357 (bc t360 (bc t363 ball_nil))) (by decide +kernel)
lemma s365 : SubRefuteFrom 41886154791 (inpA 2465) 8 := subRefuteFrom_of_rootFree q364
lemma t366 : SubRefuteFrom 41886154791 (inpA 3489) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s365
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q367 : RootFree 59070218295 (inpA 3489) 9 [] := prove_rootFreeS (target := 5378146338) (ngoal := 53692071957) (m60 := 0x3fffffffffffff) (guard := 32) (binit := 32) (lanes := [(41886154791,9)]) (by decide +kernel) (bc t366 ball_nil) (by decide +kernel)
lemma s368 : SubRefuteFrom 59070218295 (inpA 3489) 9 := subRefuteFrom_of_rootFree q367
lemma t369 : SubRefuteFrom 59070218295 (inpA 4003) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s368
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q370 : RootFree 67662254079 (inpA 4003) 11 [] := prove_rootFreeS (target := 13970181482) (ngoal := 53692072597) (m60 := 0x7fffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 33) (lanes := [(59070218295,10)]) (by decide +kernel) (bc t369 ball_nil) (by decide +kernel)
lemma t371 : SubRefuteFrom 66588250046 (inpA 4067) 10 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s349
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q372 : RootFree 67662254079 (inpA 4067) 11 [1090785345] := prove_rootFreeS (target := 13970181482) (ngoal := 53692072597) (m60 := 0x7fffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(66588250046,11)]) (by decide +kernel) (bc t371 ball_nil) (by decide +kernel)
lemma q373 : RootFree 67662254079 (inpA 4067) 11 [] := rootFree_split 1090785345 (by decide +kernel) q370 q372
lemma s374 : SubRefuteFrom 67662254079 (inpA 4067) 11 := subRefuteFrom_of_rootFree q373
lemma t375 : SubRefuteFrom 67662254079 (inpA 4071) 11 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s374
lemma t376 : SubRefuteFrom 50478379055 (inpA 4069) 10 := transportA [(33,35),(21,23),(15,17),(11,33),(9,35),(8,32),(7,31),(6,30),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s78
lemma t377 : SubRefuteFrom 48330362925 (inpA 3941) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s284
lemma t378 : SubRefuteFrom 61218459648 (inpA 3941) 7 := transportA [(34,35),(30,35),(22,34),(21,23),(19,22),(16,30),(15,17),(13,16),(11,33),(9,35),(7,34),(6,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s40
lemma t379 : SubRefuteFrom 47256354860 (inpA 3877) 6 := transportA [(33,35),(21,23),(15,17),(11,33),(9,35),(8,32),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s49
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q380 : RootFree 7454748 (inpA 1797) 4 [] := prove_rootFreeS (target := 3162120) (ngoal := 4292628) (m60 := 1048575) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s381 : SubRefuteFrom 7454748 (inpA 1797) 4 := subRefuteFrom_of_rootFree q380
lemma t382 : SubRefuteFrom 7454748 (inpA 3877) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s381
lemma t383 : SubRefuteFrom 55848206388 (inpA 3877) 4 := transportA [(32,35),(23,32),(21,23),(16,34),(15,35),(14,32),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s381
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q384 : RootFree 64440483900 (inpA 3877) 7 [] := prove_rootFreeS (target := 12896452648) (ngoal := 51544031252) (m60 := 0xffffffffffffffff) (guard := 133152) (binit := 141472) (lanes := [(47256354860,7),(7454748,5),(55848206388,5)]) (by decide +kernel) (bc t379 (bc t382 (bc t383 ball_nil))) (by decide +kernel)
lemma s385 : SubRefuteFrom 64440483900 (inpA 3877) 7 := subRefuteFrom_of_rootFree q384
lemma t386 : SubRefuteFrom 64440483900 (inpA 3941) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s385
lemma t387 : SubRefuteFrom 7720989 (inpA 3941) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s309
lemma t388 : SubRefuteFrom 14110773 (inpA 3941) 6 := transportA [(21,23),(15,17),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s309
lemma t389 : SubRefuteFrom 56922210357 (inpA 3941) 6 := transportA [(32,35),(30,32),(23,30),(21,23),(16,34),(15,35),(14,32),(12,30),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s309
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q390 : RootFree 65514491965 (inpA 3941) 10 [] := prove_rootFreeS (target := 13970198568) (ngoal := 51544293397) (m60 := 0xfffffffffffffffffffffffff) (guard := 34905131040) (binit := 38177482912) (lanes := [(48330362925,10),(61218459648,8),(64440483900,8),(7720989,7),(14110773,7),(56922210357,7)]) (by decide +kernel) (bc t377 (bc t378 (bc t386 (bc t387 (bc t388 (bc t389 ball_nil)))))) (by decide +kernel)
lemma s391 : SubRefuteFrom 65514491965 (inpA 3941) 10 := subRefuteFrom_of_rootFree q390
lemma t392 : SubRefuteFrom 65514491965 (inpA 4069) 10 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s391
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q393 : RootFree 67662508095 (inpA 4069) 11 [] := prove_rootFreeS (target := 13970198570) (ngoal := 53692309525) (m60 := 0x7fffffffffffffffffffffffffffffffffff) (guard := 2080) (binit := 2080) (lanes := [(50478379055,11),(65514491965,11)]) (by decide +kernel) (bc t376 (bc t392 ball_nil)) (by decide +kernel)
lemma s394 : SubRefuteFrom 67662508095 (inpA 4069) 11 := subRefuteFrom_of_rootFree q393
lemma t395 : SubRefuteFrom 67662508095 (inpA 4071) 11 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s394
lemma t396 : SubRefuteFrom 11983725 (inpA 3911) 9 := transportA [(33,35),(21,23),(15,17),(11,35),(9,33),(8,32),(6,30),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s284
lemma t397 : SubRefuteFrom 7722816 (inpA 1863) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s320
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q398 : RootFree 7722845 (inpA 1863) 8 [] := prove_rootFreeS (target := 3167560) (ngoal := 4555285) (m60 := 0xffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(7722816,8)]) (by decide +kernel) (bc t397 ball_nil) (by decide +kernel)
lemma s399 : SubRefuteFrom 7722845 (inpA 1863) 8 := subRefuteFrom_of_rootFree q398
lemma t400 : SubRefuteFrom 7722845 (inpA 3911) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s399
lemma t401 : SubRefuteFrom 6657600 (inpA 3654) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s295
lemma t402 : SubRefuteFrom 14683648 (inpA 3654) 4 := transportA [(18,22),(6,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s5
lemma t403 : SubRefuteFrom 8785920 (inpA 3654) 3 := transportA [(21,23),(9,17),(6,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q404 : RootFree 15179328 (inpA 3654) 7 [] := prove_rootFreeS (target := 10492992) (ngoal := 4686336) (m60 := 68719476735) (guard := 133152) (binit := 145568) (lanes := [(6657600,7),(14683648,5),(8785920,4)]) (by decide +kernel) (bc t401 (bc t402 (bc t403 ball_nil))) (by decide +kernel)
lemma s405 : SubRefuteFrom 15179328 (inpA 3654) 7 := subRefuteFrom_of_rootFree q404
lemma t406 : SubRefuteFrom 15179328 (inpA 3911) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s405
lemma t407 : SubRefuteFrom 14110773 (inpA 3911) 6 := transportA [(21,23),(15,17),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s309
lemma t408 : SubRefuteFrom 7341852 (inpA 3911) 5 := transportA [(18,22),(14,15),(12,15),(10,15),(9,14),(8,12),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s27
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q409 : RootFree 16244605 (inpA 3911) 10 [] := prove_rootFreeS (target := 11558248) (ngoal := 4686357) (m60 := 0x7ffffffffffffffffffffffff) (guard := 545392672) (binit := 613296224) (lanes := [(11983725,10),(7722845,9),(15179328,8),(14110773,7),(7341852,6)]) (by decide +kernel) (bc t396 (bc t400 (bc t406 (bc t407 (bc t408 ball_nil))))) (by decide +kernel)
lemma s410 : SubRefuteFrom 16244605 (inpA 3911) 10 := subRefuteFrom_of_rootFree q409
lemma t411 : SubRefuteFrom 16244605 (inpA 4071) 10 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s410
lemma t412 : SubRefuteFrom 46182349504 (inpA 3814) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s98
lemma t413 : SubRefuteFrom 44034333248 (inpA 3686) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s89
lemma t414 : SubRefuteFrom 15179328 (inpA 3686) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s405
lemma t415 : SubRefuteFrom 6657600 (inpA 1638) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s295
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q416 : RootFree 26850203200 (inpA 1638) 7 [] := prove_rootFreeS (target := 9665778752) (ngoal := 17184424448) (m60 := 68719476735) (guard := 32) (binit := 32) (lanes := [(6657600,7)]) (by decide +kernel) (bc t415 ball_nil) (by decide +kernel)
lemma s417 : SubRefuteFrom 26850203200 (inpA 1638) 7 := subRefuteFrom_of_rootFree q416
lemma t418 : SubRefuteFrom 26850203200 (inpA 3686) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s417
lemma t419 : SubRefuteFrom 61218459648 (inpA 3686) 7 := transportA [(34,35),(30,35),(22,34),(21,23),(19,22),(16,30),(15,17),(13,16),(11,33),(9,35),(7,34),(6,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s40
lemma t420 : SubRefuteFrom 14683648 (inpA 3686) 4 := transportA [(18,22),(6,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q421 : RootFree 61218463296 (inpA 3686) 9 [] := prove_rootFreeS (target := 9674169408) (ngoal := 51544293888) (m60 := 0xffffffffffffffff) (guard := 545392672) (binit := 612767840) (lanes := [(44034333248,9),(15179328,8),(26850203200,8),(61218459648,8),(14683648,5)]) (by decide +kernel) (bc t413 (bc t414 (bc t418 (bc t419 (bc t420 ball_nil))))) (by decide +kernel)
lemma s422 : SubRefuteFrom 61218463296 (inpA 3686) 9 := subRefuteFrom_of_rootFree q421
lemma t423 : SubRefuteFrom 61218463296 (inpA 3814) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s422
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q424 : RootFree 63366479552 (inpA 3814) 10 [] := prove_rootFreeS (target := 9674169408) (ngoal := 53692310144) (m60 := 0xffffffffffffffffffffffff) (guard := 2080) (binit := 2080) (lanes := [(46182349504,10),(61218463296,10)]) (by decide +kernel) (bc t412 (bc t423 ball_nil)) (by decide +kernel)
lemma s425 : SubRefuteFrom 63366479552 (inpA 3814) 10 := subRefuteFrom_of_rootFree q424
lemma t426 : SubRefuteFrom 63366479552 (inpA 4071) 10 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s425
lemma t427 : SubRefuteFrom 14643255 (inpA 3527) 8 := transportA [(21,23),(15,17),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s313
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q428 : RootFree 14646775 (inpA 3527) 9 [] := prove_rootFreeS (target := 9461090) (ngoal := 5185685) (m60 := 0xfffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(14643255,9)]) (by decide +kernel) (bc t427 ball_nil) (by decide +kernel)
lemma s429 : SubRefuteFrom 14646775 (inpA 3527) 9 := subRefuteFrom_of_rootFree q428
lemma t430 : SubRefuteFrom 14646775 (inpA 4071) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s429
lemma t431 : SubRefuteFrom 8253471 (inpA 2021) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s313
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q432 : RootFree 33294250015 (inpA 2021) 9 [] := prove_rootFreeS (target := 13961809930) (ngoal := 19332440085) (m60 := 0x7ffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(8253471,9)]) (by decide +kernel) (bc t431 ball_nil) (by decide +kernel)
lemma s433 : SubRefuteFrom 33294250015 (inpA 2021) 9 := subRefuteFrom_of_rootFree q432
lemma t434 : SubRefuteFrom 33294250015 (inpA 4071) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s433
lemma t435 : SubRefuteFrom 14380470 (inpA 3495) 8 := transportA [(17,35),(16,34),(14,32),(13,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s340
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q436 : RootFree 57996438966 (inpA 3495) 9 [] := prove_rootFreeS (target := 4304424226) (ngoal := 53692014740) (m60 := 0x7ffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(14380470,9)]) (by decide +kernel) (bc t435 ball_nil) (by decide +kernel)
lemma s437 : SubRefuteFrom 57996438966 (inpA 3495) 9 := subRefuteFrom_of_rootFree q436
lemma t438 : SubRefuteFrom 57996438966 (inpA 4071) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s437
abbrev L439 : List (ℕ × ℕ) := [(50478382063,13),(33294251999,12),(66588503998,12),(67662254079,12),(67662508095,12),(16244605,11),(63366479552,11),(14646775,10),(33294250015,10),(57996438966,10)]
abbrev I439 : List W := mkInpwA 67662512127 13970201962 L439 (inpA 4071)
abbrev f439 (k : ℕ) (s : St) : Bool := !noptF 67662512127 13970201962 53692310165 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820 k s.ls s.pz s.ws
abbrev r439 : List St := (I439.sublists.filter (fun l => reqIn 67662512127 [] l && okRoot 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820 0x8e38e28a1861860 13 l)).map (fun l => ⟨0, Nat.sub 0x8e38e28a1861860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c439 : checkNodeS 67662512127 13970201962 53692310165 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820 0x8e38e28a1861860 13 L439 = true := by decide +kernel
def o439k : List St := (r439).flatMap (kidsL 67662512127 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820 12)
def o439s_0k : List St := ((o439k).take 1).flatMap (kidsL 67662512127 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o439s_0s_0 : ((o439s_0k).take 4).all (f439 11) = true := by decide +kernel
def o439s_0s_1k : List St := (((o439s_0k).drop 4).take 1).flatMap (kidsL 67662512127 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820 10)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o439s_0s_1s_0 : ((o439s_0s_1k).take 4).all (f439 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o439s_0s_1s_1 : (((o439s_0s_1k).drop 4).take 6).all (f439 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o439s_0s_1s_2 : ((o439s_0s_1k).drop 10).all (f439 10) = true := by decide +kernel
lemma o439s_0s_1s : (o439s_0s_1k).all (f439 10) = true := all_first (o439s_0s_1k) (f439 10) 4 o439s_0s_1s_0 (all_next (o439s_0s_1k) (f439 10) 4 6 o439s_0s_1s_1 o439s_0s_1s_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o439s_0s_1 : (((o439s_0k).drop 4).take 1).all (f439 11) = true := expand_refute 67662512127 13970201962 53692310165 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820 8 (((o439s_0k).drop 4).take 1) (by decide +kernel) o439s_0s_1s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o439s_0s_2 : ((o439s_0k).drop 5).all (f439 11) = true := by decide +kernel
lemma o439s_0s : (o439s_0k).all (f439 11) = true := all_first (o439s_0k) (f439 11) 4 o439s_0s_0 (all_next (o439s_0k) (f439 11) 4 1 o439s_0s_1 o439s_0s_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o439s_0 : ((o439k).take 1).all (f439 12) = true := expand_refute 67662512127 13970201962 53692310165 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820 9 ((o439k).take 1) (by decide +kernel) o439s_0s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o439s_1 : (((o439k).drop 1).take 1).all (f439 12) = true := by decide +kernel
def o439s_2k : List St := (((o439k).drop 2).take 1).flatMap (kidsL 67662512127 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o439s_2s_0 : ((o439s_2k).take 8).all (f439 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o439s_2s_1 : ((o439s_2k).drop 8).all (f439 11) = true := by decide +kernel
lemma o439s_2s : (o439s_2k).all (f439 11) = true := all_first (o439s_2k) (f439 11) 8 o439s_2s_0 o439s_2s_1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o439s_2 : (((o439k).drop 2).take 1).all (f439 12) = true := expand_refute 67662512127 13970201962 53692310165 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820 9 (((o439k).drop 2).take 1) (by decide +kernel) o439s_2s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o439s_3 : (((o439k).drop 3).take 1).all (f439 12) = true := by decide +kernel
def o439s_4k : List St := (((o439k).drop 4).take 1).flatMap (kidsL 67662512127 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820 11)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o439s_4s_0 : ((o439s_4k).take 5).all (f439 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o439s_4s_1 : (((o439s_4k).drop 5).take 3).all (f439 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o439s_4s_2 : ((o439s_4k).drop 8).all (f439 11) = true := by decide +kernel
lemma o439s_4s : (o439s_4k).all (f439 11) = true := all_first (o439s_4k) (f439 11) 5 o439s_4s_0 (all_next (o439s_4k) (f439 11) 5 3 o439s_4s_1 o439s_4s_2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o439s_4 : (((o439k).drop 4).take 1).all (f439 12) = true := expand_refute 67662512127 13970201962 53692310165 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820 9 (((o439k).drop 4).take 1) (by decide +kernel) o439s_4s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o439s_5 : (((o439k).drop 5).take 3).all (f439 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o439s_6 : (((o439k).drop 8).take 1).all (f439 12) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o439s_7 : ((o439k).drop 9).all (f439 12) = true := by decide +kernel
lemma o439s : (o439k).all (f439 12) = true := all_first (o439k) (f439 12) 1 o439s_0 (all_next (o439k) (f439 12) 1 1 o439s_1 (all_next (o439k) (f439 12) 2 1 o439s_2 (all_next (o439k) (f439 12) 3 1 o439s_3 (all_next (o439k) (f439 12) 4 1 o439s_4 (all_next (o439k) (f439 12) 5 3 o439s_5 (all_next (o439k) (f439 12) 8 1 o439s_6 o439s_7))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o439 : (r439).all (f439 13) = true := expand_refute 67662512127 13970201962 53692310165 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff 0x820820820820820 10 (r439) (by decide +kernel) o439s
lemma q439 : RootFree 67662512127 (inpA 4071) 13 [] := prove_rootFreeS c439 (bc t290 (bc t333 (bc t353 (bc t375 (bc t395 (bc t411 (bc t426 (bc t430 (bc t434 (bc t438 ball_nil)))))))))) o439
lemma s440 : SubRefuteFrom 67662512127 (inpA 4071) 13 := subRefuteFrom_of_rootFree q439
lemma t441 : SubRefuteFrom 67662512127 (inpA 4087) 13 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s440
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q442 : RootFree 68719476735 (inpA 4087) 13 [] := prove_rootFreeS (target := 14708399466) (ngoal := 54011077269) (m60 := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 31) (lanes := [(67662512127,14)]) (by decide +kernel) (bc t441 ball_nil) (by decide +kernel)
lemma t443 : SubRefuteFrom 14176800781 (inpA 753) 7 := transportA [(33,35),(32,33),(31,33),(30,35),(27,31),(24,32),(23,26),(21,32),(19,20),(15,20),(14,19),(12,27),(5,27),(3,33),(2,15),(1,3),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s160
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q444 : RootFree 57358 (inpA 641) 4 [] := prove_rootFreeS (target := 16394) (ngoal := 40964) (m60 := 511) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s445 : SubRefuteFrom 57358 (inpA 641) 4 := subRefuteFrom_of_rootFree q444
lemma t446 : SubRefuteFrom 57358 (inpA 657) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s445
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q447 : RootFree 201375756 (inpA 529) 4 [] := prove_rootFreeS (target := 201342984) (ngoal := 32772) (m60 := 255) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s448 : SubRefuteFrom 201375756 (inpA 529) 4 := subRefuteFrom_of_rootFree q447
lemma t449 : SubRefuteFrom 201375756 (inpA 657) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q450 : RootFree 234938382 (inpA 657) 6 [] := prove_rootFreeS (target := 201342986) (ngoal := 33595396) (m60 := 1048575) (guard := 2080) (binit := 2145) (lanes := [(57358,5),(201375756,5)]) (by decide +kernel) (bc t446 (bc t449 ball_nil)) (by decide +kernel)
lemma s451 : SubRefuteFrom 234938382 (inpA 657) 6 := subRefuteFrom_of_rootFree q450
lemma t452 : SubRefuteFrom 234938382 (inpA 753) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s451
lemma t453 : SubRefuteFrom 15032442894 (inpA 753) 6 := transportA [(27,33),(26,32),(25,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s451
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q454 : RootFree 100687878 (inpA 145) 3 [] := prove_rootFreeS (target := 67125250) (ngoal := 33562628) (m60 := 511) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s455 : SubRefuteFrom 100687878 (inpA 145) 3 := subRefuteFrom_of_rootFree q454
lemma t456 : SubRefuteFrom 100687878 (inpA 209) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s455
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q457 : RootFree 117469191 (inpA 209) 5 [] := prove_rootFreeS (target := 67129346) (ngoal := 50339845) (m60 := 1048575) (guard := 32) (binit := 33) (lanes := [(100687878,4)]) (by decide +kernel) (bc t456 ball_nil) (by decide +kernel)
lemma s458 : SubRefuteFrom 117469191 (inpA 209) 5 := subRefuteFrom_of_rootFree q457
lemma t459 : SubRefuteFrom 117469191 (inpA 753) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s458
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q460 : RootFree 251719680 (inpA 720) 5 [] := prove_rootFreeS (target := 201347072) (ngoal := 50372608) (m60 := 65535) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s461 : SubRefuteFrom 251719680 (inpA 720) 5 := subRefuteFrom_of_rootFree q460
lemma t462 : SubRefuteFrom 251719680 (inpA 753) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s461
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q463 : RootFree 16357847055 (inpA 753) 9 [] := prove_rootFreeS (target := 14159990794) (ngoal := 2197856261) (m60 := 0x7fffffffffffffff) (guard := 545392672) (binit := 596519073) (lanes := [(14176800781,8),(234938382,7),(15032442894,7),(117469191,6),(251719680,6)]) (by decide +kernel) (bc t443 (bc t452 (bc t453 (bc t459 (bc t462 ball_nil))))) (by decide +kernel)
lemma t464 : SubRefuteFrom 218157069 (inpA 881) 6 := transportA [(24,27),(23,24),(21,26),(18,27),(17,24),(15,27),(14,17),(12,26),(11,26),(9,24),(6,27),(3,11),(2,9),(0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q465 : RootFree 14176800781 (inpA 881) 7 [] := prove_rootFreeS (target := 14159990792) (ngoal := 16809989) (m60 := 4294967295) (guard := 32) (binit := 32) (lanes := [(218157069,7)]) (by decide +kernel) (bc t464 ball_nil) (by decide +kernel)
lemma s466 : SubRefuteFrom 14176800781 (inpA 881) 7 := subRefuteFrom_of_rootFree q465
lemma t467 : SubRefuteFrom 14176800781 (inpA 1009) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s466
lemma t468 : SubRefuteFrom 184594443 (inpA 1009) 6 := transportA [(25,27),(22,25),(21,27),(18,24),(16,25),(15,24),(13,16),(12,27),(9,10),(6,10),(3,10),(1,9),(0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s295
lemma t469 : SubRefuteFrom 12884951052 (inpA 929) 4 := transportA [(32,33),(23,32),(18,33),(17,33),(15,17),(14,32),(12,32),(11,32),(6,33),(3,11),(2,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s84
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q470 : RootFree 6442475526 (inpA 417) 3 [] := prove_rootFreeS (target := 4294983682) (ngoal := 2147491844) (m60 := 511) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s471 : SubRefuteFrom 6442475526 (inpA 417) 3 := subRefuteFrom_of_rootFree q470
lemma t472 : SubRefuteFrom 6442475526 (inpA 929) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s471
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q473 : RootFree 15032442894 (inpA 929) 5 [] := prove_rootFreeS (target := 12884918282) (ngoal := 2147524612) (m60 := 1048575) (guard := 2080) (binit := 2144) (lanes := [(12884951052,5),(6442475526,4)]) (by decide +kernel) (bc t469 (bc t472 ball_nil)) (by decide +kernel)
lemma s474 : SubRefuteFrom 15032442894 (inpA 929) 5 := subRefuteFrom_of_rootFree q473
lemma t475 : SubRefuteFrom 15032442894 (inpA 1009) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s474
lemma t476 : SubRefuteFrom 12291 (inpA 209) 3 := transportA [(18,21),(13,21),(12,18),(6,9),(1,9),(0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q477 : RootFree 50343939 (inpA 209) 4 [] := prove_rootFreeS (target := 4098) (ngoal := 50339841) (m60 := 255) (guard := 32) (binit := 32) (lanes := [(12291,4)]) (by decide +kernel) (bc t476 ball_nil) (by decide +kernel)
lemma s478 : SubRefuteFrom 50343939 (inpA 209) 4 := subRefuteFrom_of_rootFree q477
lemma t479 : SubRefuteFrom 50343939 (inpA 1009) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s478
lemma t480 : SubRefuteFrom 9814708224 (inpA 1009) 4 := transportA [(30,33),(27,30),(24,30),(23,27),(18,33),(17,24),(15,33),(12,27),(11,30),(6,33)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s84
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q481 : RootFree 16357847055 (inpA 1009) 9 [4363141380] := prove_rootFreeS (target := 14159990794) (ngoal := 2197856261) (m60 := 0x7fffffffffffffff) (guard := 545392672) (binit := 613562529) (lanes := [(14176800781,8),(184594443,7),(15032442894,6),(50343939,5),(9814708224,5)]) (by decide +kernel) (bc t467 (bc t468 (bc t475 (bc t479 (bc t480 ball_nil))))) (by decide +kernel)
lemma q482 : RootFree 16357847055 (inpA 1009) 9 [] := rootFree_split 4363141380 (by decide +kernel) q463 q481
lemma s483 : SubRefuteFrom 16357847055 (inpA 1009) 9 := subRefuteFrom_of_rootFree q482
lemma t484 : SubRefuteFrom 16357847055 (inpA 3057) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s483
lemma t485 : SubRefuteFrom 14176800781 (inpA 2417) 8 := transportA [(27,35),(26,33),(24,27),(23,33),(21,27),(20,33),(18,24),(15,24),(14,30),(3,20),(2,18),(0,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s265
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q486 : RootFree 49073541165 (inpA 2417) 9 [] := prove_rootFreeS (target := 14696861736) (ngoal := 34376679429) (m60 := 0xfffffffffffffff) (guard := 32) (binit := 32) (lanes := [(14176800781,9)]) (by decide +kernel) (bc t485 ball_nil) (by decide +kernel)
lemma t487 : SubRefuteFrom 620908581 (inpA 881) 7 := transportA [(30,35),(29,35),(26,33),(24,30),(21,23),(17,18),(15,18),(14,23),(12,21),(5,21),(2,18),(0,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s262
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q488 : RootFree 49073541165 (inpA 881) 9 [8726282760] := prove_rootFreeS (target := 14696861736) (ngoal := 34376679429) (m60 := 0xfffffffffffffff) (guard := 32) (binit := 33) (lanes := [(620908581,8)]) (by decide +kernel) (bc t487 ball_nil) (by decide +kernel)
lemma t489 : SubRefuteFrom 218157069 (inpA 2929) 6 := transportA [(24,27),(23,24),(21,26),(18,27),(17,24),(15,27),(14,17),(12,26),(11,26),(9,24),(6,27),(3,11),(2,9),(0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s10
lemma t490 : SubRefuteFrom 620908581 (inpA 2929) 6 := transportA [(23,29),(21,26),(18,24),(17,24),(15,29),(14,15),(12,26),(11,26),(9,24),(6,29),(5,11),(2,9),(0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s10
lemma t491 : SubRefuteFrom 12884951052 (inpA 2913) 4 := transportA [(32,33),(23,32),(18,33),(17,33),(15,17),(14,32),(12,32),(11,32),(6,33),(3,11),(2,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s84
lemma t492 : SubRefuteFrom 151589 (inpA 2913) 3 := transportA [(17,18),(14,23),(12,21),(5,21),(2,18),(0,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s272
lemma t493 : SubRefuteFrom 38654853156 (inpA 2913) 3 := transportA [(31,35),(13,17),(1,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s471
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q494 : RootFree 48318566445 (inpA 2913) 6 [] := prove_rootFreeS (target := 13958664232) (ngoal := 34359902213) (m60 := 34359738367) (guard := 133152) (binit := 141473) (lanes := [(12884951052,5),(151589,4),(38654853156,4)]) (by decide +kernel) (bc t491 (bc t492 (bc t493 ball_nil))) (by decide +kernel)
lemma s495 : SubRefuteFrom 48318566445 (inpA 2913) 6 := subRefuteFrom_of_rootFree q494
lemma t496 : SubRefuteFrom 48318566445 (inpA 2929) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s495
lemma t497 : SubRefuteFrom 14176800768 (inpA 2929) 5 := transportA [(33,35),(30,33),(27,33),(26,32),(24,30),(23,33),(20,32),(18,30),(15,30),(14,32),(12,33),(11,30),(8,32),(6,33)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s209
lemma t498 : SubRefuteFrom 553783296 (inpA 2129) 3 := transportA [(21,29),(18,24),(17,24),(12,29),(9,24),(6,29)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q499 : RootFree 553783329 (inpA 2129) 4 [] := prove_rootFreeS (target := 536875040) (ngoal := 16908289) (m60 := 511) (guard := 32) (binit := 32) (lanes := [(553783296,4)]) (by decide +kernel) (bc t498 ball_nil) (by decide +kernel)
lemma s500 : SubRefuteFrom 553783329 (inpA 2129) 4 := subRefuteFrom_of_rootFree q499
lemma t501 : SubRefuteFrom 553783329 (inpA 2929) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s500
lemma t502 : SubRefuteFrom 9663713289 (inpA 2929) 4 := transportA [(30,33),(23,30),(18,33),(17,33),(15,17),(12,30),(11,30),(6,33),(3,11),(0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s84
lemma t503 : SubRefuteFrom 9814708224 (inpA 2929) 4 := transportA [(30,33),(27,30),(24,30),(23,27),(18,33),(17,24),(15,33),(12,27),(11,30),(6,33)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s84
lemma t504 : SubRefuteFrom 12884951052 (inpA 2929) 4 := transportA [(32,33),(23,32),(18,33),(17,33),(15,17),(14,32),(12,32),(11,32),(6,33),(3,11),(2,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s84
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q505 : RootFree 49073541165 (inpA 2929) 9 [34905131040, 8726282760] := prove_rootFreeS (target := 14696861736) (ngoal := 34376679429) (m60 := 0xfffffffffffffff) (guard := 0x820820820820) (binit := 0x9249248e28a2) (lanes := [(218157069,7),(620908581,7),(48318566445,7),(14176800768,6),(553783329,5),(9663713289,5),(9814708224,5),(12884951052,5)]) (by decide +kernel) (bc t489 (bc t490 (bc t496 (bc t497 (bc t501 (bc t502 (bc t503 (bc t504 ball_nil)))))))) (by decide +kernel)
lemma q506 : RootFree 49073541165 (inpA 2929) 9 [8726282760] := rootFree_split 34905131040 (by decide +kernel) q488 q505
lemma q507 : RootFree 49073541165 (inpA 2929) 9 [] := rootFree_split 8726282760 (by decide +kernel) q486 q506
lemma s508 : SubRefuteFrom 49073541165 (inpA 2929) 9 := subRefuteFrom_of_rootFree q507
lemma t509 : SubRefuteFrom 49073541165 (inpA 3057) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s508
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q510 : RootFree 51254587439 (inpA 3057) 10 [] := prove_rootFreeS (target := 14696861738) (ngoal := 36557725701) (m60 := 0x7ffffffffffffffffffffffff) (guard := 2080) (binit := 2080) (lanes := [(16357847055,10),(49073541165,10)]) (by decide +kernel) (bc t484 (bc t509 ball_nil)) (by decide +kernel)
lemma s511 : SubRefuteFrom 51254587439 (inpA 3057) 10 := subRefuteFrom_of_rootFree q510
lemma t512 : SubRefuteFrom 51254587439 (inpA 4081) 10 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s511
lemma t513 : SubRefuteFrom 49073541165 (inpA 3953) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s508
lemma t514 : SubRefuteFrom 486658077 (inpA 3953) 7 := transportA [(26,28),(24,27),(23,26),(21,24),(19,28),(18,27),(17,28),(16,17),(15,27),(14,26),(13,26),(12,24),(11,26),(9,24),(7,28),(6,27),(4,11),(3,9),(2,7),(0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s40
lemma t515 : SubRefuteFrom 889409589 (inpA 3953) 7 := transportA [(28,29),(26,29),(24,28),(23,24),(21,26),(19,29),(18,28),(17,28),(16,29),(15,29),(14,24),(13,24),(12,26),(11,26),(9,24),(7,28),(6,29),(5,11),(4,9),(2,7),(0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s40
lemma t516 : SubRefuteFrom 9663713289 (inpA 3681) 4 := transportA [(30,33),(23,30),(18,33),(17,33),(15,17),(12,30),(11,30),(6,33),(3,11),(0,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s84
lemma t517 : SubRefuteFrom 35433615393 (inpA 3681) 3 := transportA [(32,35),(31,35),(30,31),(14,17),(13,17),(12,13),(2,5),(1,5),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s471
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q518 : RootFree 61203517497 (inpA 3681) 6 [] := prove_rootFreeS (target := 9663680552) (ngoal := 51539836945) (m60 := 34359738367) (guard := 2080) (binit := 2209) (lanes := [(9663713289,5),(35433615393,4)]) (by decide +kernel) (bc t516 (bc t517 ball_nil)) (by decide +kernel)
lemma s519 : SubRefuteFrom 61203517497 (inpA 3681) 6 := subRefuteFrom_of_rootFree q518
lemma t520 : SubRefuteFrom 61203517497 (inpA 3953) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s519
lemma t521 : SubRefuteFrom 62159818752 (inpA 3953) 6 := transportA [(5,29),(4,28),(3,27),(0,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s519
lemma t522 : SubRefuteFrom 64424755260 (inpA 3953) 6 := transportA [(30,32),(12,14),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s519
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q523 : RootFree 66521911357 (inpA 3953) 10 [] := prove_rootFreeS (target := 14696861736) (ngoal := 51825049621) (m60 := 0xfffffffffffffffffffffffff) (guard := 34905131040) (binit := 38177482912) (lanes := [(49073541165,10),(486658077,8),(889409589,8),(61203517497,7),(62159818752,7),(64424755260,7)]) (by decide +kernel) (bc t513 (bc t514 (bc t515 (bc t520 (bc t521 (bc t522 ball_nil)))))) (by decide +kernel)
lemma s524 : SubRefuteFrom 66521911357 (inpA 3953) 10 := subRefuteFrom_of_rootFree q523
lemma t525 : SubRefuteFrom 66521911357 (inpA 4081) 10 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s524
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q526 : RootFree 68702957631 (inpA 4081) 11 [] := prove_rootFreeS (target := 14696861738) (ngoal := 54006095893) (m60 := 0x7fffffffffffffffffffffffffffffffffff) (guard := 2080) (binit := 2080) (lanes := [(51254587439,11),(66521911357,11)]) (by decide +kernel) (bc t512 (bc t525 ball_nil)) (by decide +kernel)
lemma s527 : SubRefuteFrom 68702957631 (inpA 4081) 11 := subRefuteFrom_of_rootFree q526
lemma t528 : SubRefuteFrom 68702957631 (inpA 4083) 11 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s527
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q529 : RootFree 68702961663 (inpA 4083) 12 [] := prove_rootFreeS (target := 14696865130) (ngoal := 54006096533) (m60 := 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(68702957631,12)]) (by decide +kernel) (bc t528 ball_nil) (by decide +kernel)
lemma t530 : SubRefuteFrom 49392126894 (inpA 2739) 8 := transportA [(31,32),(30,31),(23,32),(17,31),(15,18),(12,15),(11,33),(8,21),(7,18),(6,15),(5,17),(3,15),(2,12),(1,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s89
lemma t531 : SubRefuteFrom 234881934 (inpA 2739) 6 := transportA [(26,27),(25,27),(23,26),(21,25),(18,27),(17,25),(11,27),(8,17),(7,15),(6,12),(3,12),(2,11),(1,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s10
lemma t532 : SubRefuteFrom 41439723558 (inpA 2739) 6 := transportA [(31,35),(26,31),(25,29),(23,26),(21,32),(18,35),(17,25),(15,31),(12,29),(11,29),(9,35),(6,11),(5,11),(2,9),(1,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s10
lemma t533 : SubRefuteFrom 738200364 (inpA 2739) 5 := transportA [(29,35),(27,32),(26,30),(23,29),(20,26),(18,20),(9,23),(8,29),(6,20),(5,20),(3,18),(2,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s209
lemma t534 : SubRefuteFrom 47982837804 (inpA 2739) 5 := transportA [(30,33),(29,32),(26,27),(23,32),(20,26),(18,27),(11,33),(8,27),(6,8),(5,11),(3,8),(2,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s209
lemma t535 : SubRefuteFrom 637534246 (inpA 2739) 4 := transportA [(26,29),(23,26),(18,29),(17,25),(11,29),(6,12),(5,12),(2,11),(1,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s84
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q536 : RootFree 50163878830 (inpA 2739) 9 [] := prove_rootFreeS (target := 13623101738) (ngoal := 36540777092) (m60 := 0xfffffffffffffff) (guard := 34905131040) (binit := 39251224736) (lanes := [(49392126894,9),(234881934,7),(41439723558,7),(738200364,6),(47982837804,6),(637534246,5)]) (by decide +kernel) (bc t530 (bc t531 (bc t532 (bc t533 (bc t534 (bc t535 ball_nil)))))) (by decide +kernel)
lemma s537 : SubRefuteFrom 50163878830 (inpA 2739) 9 := subRefuteFrom_of_rootFree q536
lemma t538 : SubRefuteFrom 50163878830 (inpA 2803) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s537
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q539 : RootFree 51254397935 (inpA 2803) 10 [] := prove_rootFreeS (target := 14696843626) (ngoal := 36557554309) (m60 := 0xffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(50163878830,10)]) (by decide +kernel) (bc t538 ball_nil) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q540 : RootFree 184550091 (inpA 723) 5 [] := prove_rootFreeS (target := 134217802) (ngoal := 50332289) (m60 := 1048575) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s541 : SubRefuteFrom 184550091 (inpA 723) 5 := subRefuteFrom_of_rootFree q540
lemma t542 : SubRefuteFrom 184550091 (inpA 2771) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s541
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q543 : RootFree 721423083 (inpA 2771) 6 [] := prove_rootFreeS (target := 671090794) (ngoal := 50332289) (m60 := 34359738367) (guard := 32) (binit := 32) (lanes := [(184550091,6)]) (by decide +kernel) (bc t542 ball_nil) (by decide +kernel)
lemma s544 : SubRefuteFrom 721423083 (inpA 2771) 6 := subRefuteFrom_of_rootFree q543
lemma t545 : SubRefuteFrom 721423083 (inpA 2803) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s544
lemma t546 : SubRefuteFrom 184550091 (inpA 755) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s541
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q547 : RootFree 11811160779 (inpA 739) 5 [] := prove_rootFreeS (target := 9663676490) (ngoal := 2147484289) (m60 := 1048575) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s548 : SubRefuteFrom 11811160779 (inpA 739) 5 := subRefuteFrom_of_rootFree q547
lemma t549 : SubRefuteFrom 11811160779 (inpA 755) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s548
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q550 : RootFree 11995710155 (inpA 755) 6 [] := prove_rootFreeS (target := 9797894218) (ngoal := 2197815937) (m60 := 68719476735) (guard := 2080) (binit := 2080) (lanes := [(184550091,6),(11811160779,6)]) (by decide +kernel) (bc t546 (bc t549 ball_nil)) (by decide +kernel)
lemma s551 : SubRefuteFrom 11995710155 (inpA 755) 6 := subRefuteFrom_of_rootFree q550
lemma t552 : SubRefuteFrom 11995710155 (inpA 2803) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s551
lemma t553 : SubRefuteFrom 38168168675 (inpA 2803) 6 := transportA [(33,35),(27,29),(11,35),(9,35),(7,31),(6,30),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s551
lemma t554 : SubRefuteFrom 11811160779 (inpA 2787) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s548
lemma t555 : SubRefuteFrom 37580966115 (inpA 2787) 5 := transportA [(33,35),(11,35),(9,35),(7,31),(6,30),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s548
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q556 : RootFree 46170901227 (inpA 2787) 6 [] := prove_rootFreeS (target := 9663678570) (ngoal := 36507222657) (m60 := 34359738367) (guard := 2080) (binit := 2080) (lanes := [(11811160779,6),(37580966115,6)]) (by decide +kernel) (bc t554 (bc t555 ball_nil)) (by decide +kernel)
lemma s557 : SubRefuteFrom 46170901227 (inpA 2787) 6 := subRefuteFrom_of_rootFree q556
lemma t558 : SubRefuteFrom 46170901227 (inpA 2803) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s557
lemma t559 : SubRefuteFrom 46892318763 (inpA 2803) 6 := transportA [(33,35),(27,29),(11,33),(9,35),(7,31),(6,30),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s544
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q560 : RootFree 44711283264 (inpA 2674) 5 [] := prove_rootFreeS (target := 10334767168) (ngoal := 34376516096) (m60 := 262143) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s561 : SubRefuteFrom 44711283264 (inpA 2674) 5 := subRefuteFrom_of_rootFree q560
lemma t562 : SubRefuteFrom 44711283264 (inpA 2802) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s561
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q563 : RootFree 11995710144 (inpA 754) 4 [] := prove_rootFreeS (target := 9797894208) (ngoal := 2197815936) (m60 := 1048575) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s564 : SubRefuteFrom 11995710144 (inpA 754) 4 := subRefuteFrom_of_rootFree q563
lemma t565 : SubRefuteFrom 11995710144 (inpA 2802) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s564
lemma t566 : SubRefuteFrom 38168168640 (inpA 2802) 4 := transportA [(33,35),(27,29),(11,35),(9,35),(7,31),(6,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s564
lemma t567 : SubRefuteFrom 45801802368 (inpA 2802) 4 := transportA [(33,35),(30,33),(29,35),(27,33),(25,31),(24,35),(11,33),(9,35),(7,31),(6,33)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s564
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q568 : RootFree 46892321472 (inpA 2802) 6 [] := prove_rootFreeS (target := 10334767168) (ngoal := 36557554304) (m60 := 68719476735) (guard := 8521760) (binit := 8788064) (lanes := [(44711283264,6),(11995710144,5),(38168168640,5),(45801802368,5)]) (by decide +kernel) (bc t562 (bc t565 (bc t566 (bc t567 ball_nil)))) (by decide +kernel)
lemma s569 : SubRefuteFrom 46892321472 (inpA 2802) 6 := subRefuteFrom_of_rootFree q568
lemma t570 : SubRefuteFrom 46892321472 (inpA 2803) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s569
lemma t571 : SubRefuteFrom 44023417449 (inpA 2803) 5 := transportA [(30,33),(11,29),(9,24),(6,27),(5,29),(3,27),(0,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s561
lemma t572 : SubRefuteFrom 44711283264 (inpA 2803) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s561
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q573 : RootFree 46892321515 (inpA 2803) 8 [] := prove_rootFreeS (target := 10334767210) (ngoal := 36557554305) (m60 := 0x7fffffffffffffff) (guard := 0x820820820820) (binit := 0x8a2861861861) (lanes := [(721423083,7),(11995710155,7),(38168168675,7),(46170901227,7),(46892318763,7),(46892321472,7),(44023417449,6),(44711283264,6)]) (by decide +kernel) (bc t545 (bc t552 (bc t553 (bc t558 (bc t559 (bc t570 (bc t571 (bc t572 ball_nil)))))))) (by decide +kernel)
lemma s574 : SubRefuteFrom 46892321515 (inpA 2803) 8 := subRefuteFrom_of_rootFree q573
lemma t575 : SubRefuteFrom 46892321515 (inpA 3059) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s574
lemma t576 : SubRefuteFrom 234881934 (inpA 2963) 5 := transportA [(30,31),(27,33),(26,31),(25,30),(6,8),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s548
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q577 : RootFree 100663686 (inpA 403) 3 [] := prove_rootFreeS (target := 67109122) (ngoal := 33554564) (m60 := 511) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s578 : SubRefuteFrom 100663686 (inpA 403) 3 := subRefuteFrom_of_rootFree q577
lemma t579 : SubRefuteFrom 100663686 (inpA 2451) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s578
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q580 : RootFree 637536678 (inpA 2451) 4 [] := prove_rootFreeS (target := 603982114) (ngoal := 33554564) (m60 := 262143) (guard := 32) (binit := 32) (lanes := [(100663686,4)]) (by decide +kernel) (bc t579 ball_nil) (by decide +kernel)
lemma s581 : SubRefuteFrom 637536678 (inpA 2451) 4 := subRefuteFrom_of_rootFree q580
lemma t582 : SubRefuteFrom 637536678 (inpA 2963) 4 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s581
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q583 : RootFree 771754926 (inpA 2963) 6 [] := prove_rootFreeS (target := 738199850) (ngoal := 33555076) (m60 := 4294967295) (guard := 2080) (binit := 2144) (lanes := [(234881934,6),(637536678,5)]) (by decide +kernel) (bc t576 (bc t582 ball_nil)) (by decide +kernel)
lemma s584 : SubRefuteFrom 771754926 (inpA 2963) 6 := subRefuteFrom_of_rootFree q583
lemma t585 : SubRefuteFrom 771754926 (inpA 2995) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s584
lemma t586 : SubRefuteFrom 50163875886 (inpA 2995) 6 := transportA [(33,35),(27,29),(11,33),(9,35),(8,32),(7,31),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s584
lemma t587 : SubRefuteFrom 234881934 (inpA 2995) 5 := transportA [(30,31),(27,33),(26,31),(25,30),(6,8),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s548
lemma t588 : SubRefuteFrom 41439723558 (inpA 2995) 5 := transportA [(33,35),(31,32),(30,31),(29,35),(26,31),(25,32),(9,35),(7,31),(6,32),(3,5),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s548
lemma t589 : SubRefuteFrom 47244643116 (inpA 2995) 5 := transportA [(32,33),(30,33),(27,29),(11,27),(9,24),(8,29),(6,24),(5,27),(3,24),(2,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s561
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q590 : RootFree 50163878830 (inpA 2995) 8 [] := prove_rootFreeS (target := 13623101738) (ngoal := 36540777092) (m60 := 0xfffffffffffffff) (guard := 545392672) (binit := 579479649) (lanes := [(771754926,7),(50163875886,7),(234881934,6),(41439723558,6),(47244643116,6)]) (by decide +kernel) (bc t585 (bc t586 (bc t587 (bc t588 (bc t589 ball_nil))))) (by decide +kernel)
lemma s591 : SubRefuteFrom 50163878830 (inpA 2995) 8 := subRefuteFrom_of_rootFree q590
lemma t592 : SubRefuteFrom 50163878830 (inpA 3059) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s591
lemma t593 : SubRefuteFrom 117440967 (inpA 979) 5 := transportA [(26,27),(24,25),(8,9),(3,8),(2,3),(1,6),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s541
lemma t594 : SubRefuteFrom 184550091 (inpA 979) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s541
lemma t595 : SubRefuteFrom 218104653 (inpA 979) 5 := transportA [(31,33),(30,33),(27,33),(26,31),(24,30),(8,9),(7,9),(6,8),(3,8),(2,6),(1,6),(0,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s548
lemma t596 : SubRefuteFrom 234881934 (inpA 979) 5 := transportA [(30,31),(27,33),(26,31),(25,30),(6,8),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s548
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q597 : RootFree 251659215 (inpA 979) 7 [] := prove_rootFreeS (target := 201326922) (ngoal := 50332293) (m60 := 68719476735) (guard := 8521760) (binit := 8788065) (lanes := [(117440967,6),(184550091,6),(218104653,6),(234881934,6)]) (by decide +kernel) (bc t593 (bc t594 (bc t595 (bc t596 ball_nil)))) (by decide +kernel)
lemma s598 : SubRefuteFrom 251659215 (inpA 979) 7 := subRefuteFrom_of_rootFree q597
lemma t599 : SubRefuteFrom 251659215 (inpA 3059) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s598
lemma t600 : SubRefuteFrom 42530242599 (inpA 3059) 7 := transportA [(32,35),(31,32),(30,31),(29,30),(27,29),(9,35),(8,32),(7,31),(6,30),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s598
lemma t601 : SubRefuteFrom 46892321472 (inpA 3059) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s569
lemma t602 : SubRefuteFrom 44023417449 (inpA 3059) 5 := transportA [(30,33),(11,29),(9,24),(6,27),(5,29),(3,27),(0,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s561
abbrev L603 : List (ℕ × ℕ) := [(46892321515,9),(50163878830,9),(251659215,8),(42530242599,8),(46892321472,7),(44023417449,6)]
abbrev I603 : List W := mkInpwA 51254397935 14696843626 L603 (inpA 3059)
abbrev f603 (k : ℕ) (s : St) : Bool := !noptF 51254397935 14696843626 36557554309 0xffffffffffffffffffffffff 34905131040 k s.ls s.pz s.ws
abbrev r603 : List St := (I603.sublists.filter (fun l => reqIn 51254397935 [4363141380] l && okRoot 0xffffffffffffffffffffffff 34905131040 39250962529 10 l)).map (fun l => ⟨0, Nat.sub 39250962529 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c603 : checkNodeS 51254397935 14696843626 36557554309 0xffffffffffffffffffffffff 34905131040 39250962529 10 L603 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o603_0 : ((r603).take 1).all (f603 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o603_1 : (((r603).drop 1).take 2).all (f603 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o603_2 : (((r603).drop 3).take 3).all (f603 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o603_3 : (((r603).drop 6).take 1).all (f603 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o603_4 : (((r603).drop 7).take 2).all (f603 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o603_5 : (((r603).drop 9).take 6).all (f603 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o603_6 : (((r603).drop 15).take 1).all (f603 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o603_7 : (((r603).drop 16).take 1).all (f603 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o603_8 : (((r603).drop 17).take 3).all (f603 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o603_9 : (((r603).drop 20).take 3).all (f603 10) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o603_10 : ((r603).drop 23).all (f603 10) = true := by decide +kernel
lemma o603 : (r603).all (f603 10) = true := all_first (r603) (f603 10) 1 o603_0 (all_next (r603) (f603 10) 1 2 o603_1 (all_next (r603) (f603 10) 3 3 o603_2 (all_next (r603) (f603 10) 6 1 o603_3 (all_next (r603) (f603 10) 7 2 o603_4 (all_next (r603) (f603 10) 9 6 o603_5 (all_next (r603) (f603 10) 15 1 o603_6 (all_next (r603) (f603 10) 16 1 o603_7 (all_next (r603) (f603 10) 17 3 o603_8 (all_next (r603) (f603 10) 20 3 o603_9 o603_10)))))))))
lemma q603 : RootFree 51254397935 (inpA 3059) 10 [4363141380] := prove_rootFreeS c603 (bc t575 (bc t592 (bc t599 (bc t600 (bc t601 (bc t602 ball_nil)))))) o603
lemma q604 : RootFree 51254397935 (inpA 3059) 10 [] := rootFree_split 4363141380 (by decide +kernel) q539 q603
lemma s605 : SubRefuteFrom 51254397935 (inpA 3059) 10 := subRefuteFrom_of_rootFree q604
lemma t606 : SubRefuteFrom 51254397935 (inpA 4083) 10 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s605
lemma t607 : SubRefuteFrom 42530242599 (inpA 2547) 7 := transportA [(32,35),(31,32),(30,31),(29,30),(27,29),(9,35),(8,32),(7,31),(6,30),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s598
lemma t608 : SubRefuteFrom 654313959 (inpA 2547) 6 := transportA [(26,27),(24,25),(8,9),(5,11),(3,8),(2,3),(1,6),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s544
lemma t609 : SubRefuteFrom 38168168675 (inpA 2547) 6 := transportA [(33,35),(27,29),(11,35),(9,35),(7,31),(6,30),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s551
lemma t610 : SubRefuteFrom 40349206885 (inpA 2547) 6 := transportA [(32,35),(29,30),(27,32),(26,32),(25,35),(24,29),(11,29),(9,24),(8,30),(7,11),(6,29),(5,11),(3,29),(2,35),(1,5),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s584
lemma t611 : SubRefuteFrom 37580966115 (inpA 2531) 5 := transportA [(33,35),(11,35),(9,35),(7,31),(6,30),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s548
lemma t612 : SubRefuteFrom 40802191782 (inpA 2531) 5 := transportA [(33,35),(30,32),(11,35),(9,35),(8,32),(7,31),(6,32),(3,5),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s548
lemma t613 : SubRefuteFrom 39728449893 (inpA 2531) 4 := transportA [(30,35),(29,30),(26,32),(25,35),(8,30),(7,11),(6,7),(5,11),(2,35),(1,5),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s581
lemma t614 : SubRefuteFrom 455 (inpA 2531) 3 := transportA [(8,26),(7,25),(6,26),(2,7),(0,25)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s578
lemma t615 : SubRefuteFrom 7516192775 (inpA 2531) 3 := transportA [(26,32),(25,31),(8,30),(2,31),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s578
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q616 : RootFree 41875933671 (inpA 2531) 6 [] := prove_rootFreeS (target := 5368711522) (ngoal := 36507222149) (m60 := 34359738367) (guard := 545392672) (binit := 579475488) (lanes := [(37580966115,6),(40802191782,6),(39728449893,5),(455,4),(7516192775,4)]) (by decide +kernel) (bc t611 (bc t612 (bc t613 (bc t614 (bc t615 ball_nil))))) (by decide +kernel)
lemma s617 : SubRefuteFrom 41875933671 (inpA 2531) 6 := subRefuteFrom_of_rootFree q616
lemma t618 : SubRefuteFrom 41875933671 (inpA 2547) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s617
lemma t619 : SubRefuteFrom 117440967 (inpA 2547) 5 := transportA [(26,27),(24,25),(8,9),(3,8),(2,3),(1,6),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s541
lemma t620 : SubRefuteFrom 40802191782 (inpA 2547) 5 := transportA [(33,35),(30,32),(11,35),(9,35),(8,32),(7,31),(6,32),(3,5),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s548
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q621 : RootFree 42530245095 (inpA 2547) 8 [] := prove_rootFreeS (target := 5972691298) (ngoal := 36557553797) (m60 := 0x7fffffffffffffff) (guard := 0x20820820820) (binit := 0x228a1861860) (lanes := [(42530242599,8),(654313959,7),(38168168675,7),(40349206885,7),(41875933671,7),(117440967,6),(40802191782,6)]) (by decide +kernel) (bc t607 (bc t608 (bc t609 (bc t610 (bc t618 (bc t619 (bc t620 ball_nil))))))) (by decide +kernel)
lemma s622 : SubRefuteFrom 42530245095 (inpA 2547) 8 := subRefuteFrom_of_rootFree q621
lemma t623 : SubRefuteFrom 42530245095 (inpA 3571) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s622
lemma t624 : SubRefuteFrom 369100182 (inpA 1523) 5 := transportA [(27,28),(26,28),(25,28),(24,25),(9,10),(8,10),(7,8),(6,10),(4,8),(3,8),(2,7),(1,10),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s541
lemma t625 : SubRefuteFrom 7633633287 (inpA 1523) 5 := transportA [(31,32),(30,31),(27,30),(26,30),(24,25),(9,32),(7,31),(6,30),(3,32),(2,3),(1,30),(0,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s541
lemma t626 : SubRefuteFrom 20401095891 (inpA 1523) 5 := transportA [(31,34),(30,31),(27,30),(25,34),(24,31),(9,10),(7,10),(6,10),(4,6),(3,6),(1,10),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s541
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q627 : RootFree 25081939415 (inpA 1523) 7 [] := prove_rootFreeS (target := 5435819330) (ngoal := 19646120085) (m60 := 0x7fffffffffffffff) (guard := 133152) (binit := 137313) (lanes := [(369100182,6),(7633633287,6),(20401095891,6)]) (by decide +kernel) (bc t624 (bc t625 (bc t626 ball_nil))) (by decide +kernel)
lemma s628 : SubRefuteFrom 25081939415 (inpA 1523) 7 := subRefuteFrom_of_rootFree q627
lemma t629 : SubRefuteFrom 25081939415 (inpA 3571) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s628
lemma t630 : SubRefuteFrom 40349206885 (inpA 3443) 6 := transportA [(32,35),(29,30),(27,32),(26,32),(25,35),(24,29),(11,29),(9,24),(8,30),(7,11),(6,29),(5,11),(3,29),(2,35),(1,5),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s584
lemma t631 : SubRefuteFrom 40349204517 (inpA 3441) 5 := transportA [(33,35),(31,32),(29,30),(26,35),(24,32),(9,30),(7,35),(6,32),(5,32),(3,32),(2,30),(1,30),(0,35)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s548
lemma t632 : SubRefuteFrom 56706990132 (inpA 3441) 4 := transportA [(33,35),(31,34),(30,32),(29,35),(28,34),(27,35),(26,32),(25,34),(24,32),(9,35),(7,34),(6,32),(5,9),(4,7),(2,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s564
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q633 : RootFree 22900899861 (inpA 1393) 3 [] := prove_rootFreeS (target := 5435817984) (ngoal := 17465081877) (m60 := 262143) (guard := 0) (binit := 0) (lanes := []) (by decide +kernel) ball_nil (by decide +kernel)
lemma s634 : SubRefuteFrom 22900899861 (inpA 1393) 3 := subRefuteFrom_of_rootFree q633
lemma t635 : SubRefuteFrom 22900899861 (inpA 3441) 3 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s634
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q636 : RootFree 57797509173 (inpA 3441) 6 [] := prove_rootFreeS (target := 5972688928) (ngoal := 51824820245) (m60 := 34359738367) (guard := 133152) (binit := 141408) (lanes := [(40349204517,6),(56706990132,5),(22900899861,4)]) (by decide +kernel) (bc t631 (bc t632 (bc t635 ball_nil))) (by decide +kernel)
lemma s637 : SubRefuteFrom 57797509173 (inpA 3441) 6 := subRefuteFrom_of_rootFree q636
lemma t638 : SubRefuteFrom 57797509173 (inpA 3443) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s637
lemma t639 : SubRefuteFrom 56706990132 (inpA 3379) 4 := transportA [(33,35),(31,34),(30,32),(29,35),(28,34),(27,35),(26,32),(25,34),(24,32),(9,35),(7,34),(6,32),(5,9),(4,7),(2,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s564
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q640 : RootFree 56706993460 (inpA 3379) 5 [] := prove_rootFreeS (target := 4898950432) (ngoal := 51808043028) (m60 := 34359738367) (guard := 32) (binit := 32) (lanes := [(56706990132,5)]) (by decide +kernel) (bc t639 ball_nil) (by decide +kernel)
lemma s641 : SubRefuteFrom 56706993460 (inpA 3379) 5 := subRefuteFrom_of_rootFree q640
lemma t642 : SubRefuteFrom 56706993460 (inpA 3443) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s641
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q643 : RootFree 57797512565 (inpA 3443) 7 [] := prove_rootFreeS (target := 5972692320) (ngoal := 51824820245) (m60 := 0x7fffffffffffffff) (guard := 133152) (binit := 137248) (lanes := [(40349206885,7),(57797509173,7),(56706993460,6)]) (by decide +kernel) (bc t630 (bc t638 (bc t642 ball_nil))) (by decide +kernel)
lemma s644 : SubRefuteFrom 57797512565 (inpA 3443) 7 := subRefuteFrom_of_rootFree q643
lemma t645 : SubRefuteFrom 57797512565 (inpA 3571) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s644
lemma t646 : SubRefuteFrom 42530242599 (inpA 3569) 7 := transportA [(32,35),(31,32),(30,31),(29,30),(27,29),(9,35),(8,32),(7,31),(6,30),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s598
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q647 : RootFree 59978547255 (inpA 3569) 7 [] := prove_rootFreeS (target := 5972688930) (ngoal := 54005858325) (m60 := 0x3fffffffffffff) (guard := 32) (binit := 31) (lanes := [(42530242599,8)]) (by decide +kernel) (bc t646 ball_nil) (by decide +kernel)
lemma s648 : SubRefuteFrom 59978547255 (inpA 3569) 7 := subRefuteFrom_of_rootFree q647
lemma t649 : SubRefuteFrom 59978547255 (inpA 3571) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s648
lemma t650 : SubRefuteFrom 905973174 (inpA 3571) 6 := transportA [(27,28),(26,28),(25,28),(24,25),(9,10),(8,10),(7,8),(6,10),(5,11),(4,8),(3,8),(2,7),(1,10),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s544
lemma t651 : SubRefuteFrom 54760836339 (inpA 3571) 6 := transportA [(34,35),(33,34),(31,35),(30,31),(27,30),(25,34),(24,30),(11,25),(10,24),(9,31),(7,31),(6,30),(5,9),(4,6),(3,6),(1,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s551
lemma t652 : SubRefuteFrom 57982062006 (inpA 3571) 6 := transportA [(34,35),(33,34),(32,35),(31,35),(30,32),(27,31),(25,34),(24,31),(11,25),(10,24),(9,31),(8,9),(7,31),(6,32),(5,6),(4,8),(3,8),(1,32),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s551
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q653 : RootFree 59978550775 (inpA 3571) 9 [] := prove_rootFreeS (target := 5972692322) (ngoal := 54005858453) (m60 := 0xfffffffffffffffffffffffff) (guard := 0x20820820820) (binit := 0x228a2861860) (lanes := [(42530245095,9),(25081939415,8),(57797512565,8),(59978547255,8),(905973174,7),(54760836339,7),(57982062006,7)]) (by decide +kernel) (bc t623 (bc t629 (bc t645 (bc t649 (bc t650 (bc t651 (bc t652 ball_nil))))))) (by decide +kernel)
lemma s654 : SubRefuteFrom 59978550775 (inpA 3571) 9 := subRefuteFrom_of_rootFree q653
lemma t655 : SubRefuteFrom 59978550775 (inpA 4083) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s654
lemma t656 : SubRefuteFrom 28991031003 (inpA 1779) 7 := transportA [(33,34),(30,34),(27,33),(26,30),(25,31),(24,34),(8,10),(6,10),(2,4),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s598
lemma t657 : SubRefuteFrom 184550091 (inpA 1747) 5 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s541
lemma t658 : SubRefuteFrom 436209306 (inpA 1747) 5 := transportA [(24,28),(6,10),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s541
lemma t659 : SubRefuteFrom 1235 (inpA 1747) 3 := transportA [(10,26),(8,25),(6,25),(4,8),(2,7),(0,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s578
lemma t660 : SubRefuteFrom 1625 (inpA 1747) 3 := transportA [(10,26),(9,25),(7,9),(6,8),(4,7),(3,9),(2,9),(1,3),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s578
lemma t661 : SubRefuteFrom 419432000 (inpA 1747) 3 := transportA [(27,28),(26,27),(25,28),(24,27),(10,24),(8,27),(7,24),(6,27),(2,9),(1,27)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s578
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q662 : RootFree 452986587 (inpA 1747) 6 [] := prove_rootFreeS (target := 134218826) (ngoal := 318767761) (m60 := 34359738367) (guard := 545392672) (binit := 579479584) (lanes := [(184550091,6),(436209306,6),(1235,4),(1625,4),(419432000,4)]) (by decide +kernel) (bc t657 (bc t658 (bc t659 (bc t660 (bc t661 ball_nil))))) (by decide +kernel)
lemma s663 : SubRefuteFrom 452986587 (inpA 1747) 6 := subRefuteFrom_of_rootFree q662
lemma t664 : SubRefuteFrom 452986587 (inpA 1779) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s663
lemma t665 : SubRefuteFrom 11995710155 (inpA 1779) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s551
lemma t666 : SubRefuteFrom 29444015808 (inpA 1779) 6 := transportA [(33,35),(31,32),(30,33),(29,33),(28,31),(27,29),(26,30),(25,26),(24,34),(10,27),(9,25),(7,24),(6,28),(5,27),(4,25),(2,24),(0,28)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s637
lemma t667 : SubRefuteFrom 436209306 (inpA 1779) 5 := transportA [(24,28),(6,10),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s541
lemma t668 : SubRefuteFrom 27262977600 (inpA 1779) 5 := transportA [(31,34),(30,33),(10,24),(9,24),(7,28),(6,27),(3,6),(1,10),(0,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s548
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q669 : RootFree 29444015835 (inpA 1779) 8 [] := prove_rootFreeS (target := 9797895242) (ngoal := 19646120593) (m60 := 0x7fffffffffffffff) (guard := 34905131040) (binit := 37086435424) (lanes := [(28991031003,8),(452986587,7),(11995710155,7),(29444015808,7),(436209306,6),(27262977600,6)]) (by decide +kernel) (bc t656 (bc t664 (bc t665 (bc t666 (bc t667 (bc t668 ball_nil)))))) (by decide +kernel)
lemma s670 : SubRefuteFrom 29444015835 (inpA 1779) 8 := subRefuteFrom_of_rootFree q669
lemma t671 : SubRefuteFrom 29444015835 (inpA 3827) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s670
lemma t672 : SubRefuteFrom 46892321515 (inpA 3827) 8 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s574
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q673 : RootFree 64340627195 (inpA 3827) 9 [] := prove_rootFreeS (target := 10334768234) (ngoal := 54005858961) (m60 := 0xfffffffffffffffffffffffff) (guard := 2080) (binit := 2080) (lanes := [(29444015835,9),(46892321515,9)]) (by decide +kernel) (bc t671 (bc t672 ball_nil)) (by decide +kernel)
lemma s674 : SubRefuteFrom 64340627195 (inpA 3827) 9 := subRefuteFrom_of_rootFree q673
lemma t675 : SubRefuteFrom 64340627195 (inpA 4083) 9 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s674
lemma t676 : SubRefuteFrom 65431146300 (inpA 4083) 8 := transportA [(32,33),(31,34),(26,27),(25,28),(7,10),(5,11),(4,10),(3,8),(2,9),(1,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s591
lemma t677 : SubRefuteFrom 503318430 (inpA 4083) 7 := transportA [(24,28),(6,10),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s598
lemma t678 : SubRefuteFrom 32212256670 (inpA 4083) 7 := transportA [(33,34),(32,34),(31,34),(27,33),(26,32),(25,31),(24,34),(6,10),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s598
lemma t679 : SubRefuteFrom 59978547255 (inpA 4083) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s648
lemma t680 : SubRefuteFrom 46892321472 (inpA 3826) 6 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s569
lemma t681 : SubRefuteFrom 62159588928 (inpA 3826) 6 := transportA [(31,34),(30,33),(28,29),(11,29),(10,24),(9,24),(7,28),(6,27),(5,11),(3,6),(1,10),(0,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s557
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q682 : RootFree 64340627136 (inpA 3826) 7 [] := prove_rootFreeS (target := 10334768192) (ngoal := 54005858944) (m60 := 0xffffffffffffff) (guard := 2080) (binit := 2080) (lanes := [(46892321472,7),(62159588928,7)]) (by decide +kernel) (bc t680 (bc t681 ball_nil)) (by decide +kernel)
lemma s683 : SubRefuteFrom 64340627136 (inpA 3826) 7 := subRefuteFrom_of_rootFree q682
lemma t684 : SubRefuteFrom 64340627136 (inpA 4083) 7 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s683
abbrev L685 : List (ℕ × ℕ) := [(51254397935,11),(59978550775,10),(64340627195,10),(65431146300,9),(503318430,8),(32212256670,8),(59978547255,8),(64340627136,8)]
abbrev I685 : List W := mkInpwA 68702703615 14696844650 L685 (inpA 4083)
abbrev f685 (k : ℕ) (s : St) : Bool := !noptF 68702703615 14696844650 54005858965 0x7fffffffffffffffffffffffffffffffffff 0x820820820820 k s.ls s.pz s.ws
abbrev r685 : List St := (I685.sublists.filter (fun l => reqIn 68702703615 [] l && okRoot 0x7fffffffffffffffffffffffffffffffffff 0x820820820820 0x8e38e38a1860 11 l)).map (fun l => ⟨0, Nat.sub 0x8e38e38a1860 (sumC l), l⟩)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma c685 : checkNodeS 68702703615 14696844650 54005858965 0x7fffffffffffffffffffffffffffffffffff 0x820820820820 0x8e38e38a1860 11 L685 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o685_0 : ((r685).take 4).all (f685 11) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma o685_1 : ((r685).drop 4).all (f685 11) = true := by decide +kernel
lemma o685 : (r685).all (f685 11) = true := all_first (r685) (f685 11) 4 o685_0 o685_1
lemma q685 : RootFree 68702703615 (inpA 4083) 11 [] := prove_rootFreeS c685 (bc t606 (bc t655 (bc t675 (bc t676 (bc t677 (bc t678 (bc t679 (bc t684 ball_nil)))))))) o685
lemma s686 : SubRefuteFrom 68702703615 (inpA 4083) 11 := subRefuteFrom_of_rootFree q685
lemma t687 : SubRefuteFrom 68702703615 (inpA 4087) 11 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s686
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q688 : RootFree 68702961663 (inpA 4087) 12 [258048] := prove_rootFreeS (target := 14696865130) (ngoal := 54006096533) (m60 := 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(68702703615,12)]) (by decide +kernel) (bc t687 ball_nil) (by decide +kernel)
lemma q689 : RootFree 68702961663 (inpA 4087) 12 [] := rootFree_split 258048 (by decide +kernel) q529 q688
lemma s690 : SubRefuteFrom 68702961663 (inpA 4087) 12 := subRefuteFrom_of_rootFree q689
lemma t691 : SubRefuteFrom 68702961663 (inpA 4095) 12 := transportA [] (by decide +kernel) (by decide +kernel) (by decide +kernel) s690
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma q692 : RootFree 68719476735 (inpA 4095) 13 [16515072] := prove_rootFreeS (target := 14708399466) (ngoal := 54011077269) (m60 := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (guard := 32) (binit := 32) (lanes := [(68702961663,13)]) (by decide +kernel) (bc t691 ball_nil) (by decide +kernel)
lemma q693 : RootFree 68719476735 (inpA 4095) 13 [] := rootFree_split 16515072 (by decide +kernel) q442 q692
lemma sTop : SubRefute 68719476735 13 := subRefute_of_all (subRefuteFrom_mono (A' := inpA 4095) (by decide +kernel) (subRefuteFrom_of_rootFree q693))
lemma main_refute : SubRefute CELL_FULL 13 := sTop

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 13)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (14708399466 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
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
      (14708399466 : ℕ).testBit (6 * u.val + v.val)) C) : 14 ≤ C.size := by
  by_contra h
  exact PEqualNP.Outside.V_meta_125440__k14_aux.refute_core C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [4, 13]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [2, 15]⟩, ⟨.or, [10, 16]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [14, 18]⟩, ⟨.or, [0, 19]⟩, ⟨.or, [9, 20]⟩, ⟨.and, [17, 21]⟩, ⟨.or, [15, 21]⟩, ⟨.not, [22]⟩, ⟨.and, [23, 24]⟩], 25⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.V_meta_125440__k14_aux


namespace PEqualNP.Outside.V_meta_125440__k14

open PEqualNP.Outside.V_meta_125440__k14_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem methodDonorExact : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 14708399466 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 14708399466 (6 * i.val + j.val)) C →
  14 ≤ C.size)) := by
  refine ⟨⟨witness, basis, ?_, ?_, ?_⟩, fun C hb hrb hr => lower C hb hrb hr⟩
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel


def methodWitness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [4, 13]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [2, 15]⟩, ⟨.or, [10, 16]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [14, 18]⟩, ⟨.or, [0, 19]⟩, ⟨.or, [9, 20]⟩, ⟨.and, [17, 21]⟩, ⟨.or, [15, 21]⟩, ⟨.not, [22]⟩, ⟨.and, [23, 24]⟩], 25⟩

end PEqualNP.Outside.V_meta_125440__k14

theorem PEqualNP.Outside.V_meta_125440__k14 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 14708399466 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 14708399466 (6 * i.val + j.val)) C →
  14 ≤ C.size)) := by
  exact PEqualNP.Outside.V_meta_125440__k14.methodDonorExact
