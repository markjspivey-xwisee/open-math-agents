import OMAReductions.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H2_R1_H2_R1
import Mathlib.Combinatorics.Hall.Finite

-- Credit: @markjspivey-xwisee
/- Robust matching of marked labels. This is a finite combinatorial
implication. It takes strict bounds for untagged sets with witnesses
and proves Hall's condition for arbitrary subsets of the tagged copies.
The proof uses Mathlib's finite version of Hall's marriage theorem. -/

namespace Robust
def Limits (P : Type) [PartialOrder P] (R : P → P → Prop) : Prop :=
  ∀ x y, R x y → ¬x ≤ y → ¬y ≤ x →
  ∀ (S : Finset P) (B : P → Finset P) (T : Finset P) (r : ℕ),
    S.Nonempty → y ∉ T →
    (∀ z ∈ S, y ≤ z ∧ ∀ a, a ≤ z → a ≤ x ∨ y ≤ a ∨ ∃ b ∈ B z, a ≤ b) →
    (∀ z ∈ S, ∀ t, x ≤ t → ¬z < t → t ∈ T) →
    (∀ z, z ∈ S ∨ z ∉ T → r ≤ (Set.Ioi z).ncard) →
    (∀ z ∈ S, ∀ b ∈ B z, R b x) →
    2 * S.card + r < T.card + ∑ z ∈ S, (B z).card

def Matches (P : Type) [PartialOrder P] (R : P → P → Prop) : Prop :=
  ∀ x y, R x y → ¬x ≤ y → ¬y ≤ x →
  ∀ (r : ℕ) (E : Finset P), E.card ≤ r + 1 →
    let M := {q : P × Bool | y ≤ q.1 ∧ r ≤ (Set.Ioi q.1).ncard ∧
      ((∀ a, a ≤ q.1 → a ≤ x ∨ y ≤ a) ∨
        (q.2 = false ∧ ∃ b, R b x ∧ ∀ a, a ≤ q.1 → a ≤ x ∨ y ≤ a ∨ a ≤ b))}
    ∃ f : M → P, Function.Injective f ∧ ∀ q, f q ∉ E ∧
      ((x ≤ f q ∧ ¬q.val.1 < f q) ∨ (Set.Ioi (f q)).ncard < r)

variable {P : Type} [PartialOrder P] [Finite P]

/-- Match the two copies of each unconditional mark and the one copy of
each remaining conditional mark, even after r + 1 places are removed. -/
theorem matchAfterDeletion (R : P → P → Prop) (bound : Limits P R) : Matches P R := by
  classical
  intro x y win xy yx r E small
  let clear (z : P) := ∀ a, a ≤ z → a ≤ x ∨ y ≤ a
  let via (z b : P) := R b x ∧ ∀ a, a ≤ z → a ≤ x ∨ y ≤ a ∨ a ≤ b
  let M := {q : P × Bool | y ≤ q.1 ∧ r ≤ (Set.Ioi q.1).ncard ∧
    (clear q.1 ∨ (q.2 = false ∧ ∃ b, via q.1 b))}
  let z : M → P := fun q => q.val.1
  let nbr (q : M) (t : P) := (x ≤ t ∧ ¬z q < t) ∨ (Set.Ioi t).ncard < r
  let := Fintype.ofFinite P
  let edges (q : M) := Finset.univ.filter (fun t => t ∉ E ∧ nbr q t)
  change ∃ f : M → P, Function.Injective f ∧ ∀ q, f q ∉ E ∧ nbr q (f q)
  suffices hall : ∀ u : Finset M, u.card ≤ (u.biUnion edges).card by
    obtain ⟨f,one,adj⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' edges).mp hall
    exact ⟨f,one,fun q => (Finset.mem_filter.mp (adj q)).2⟩
  intro u
  rcases u.eq_empty_or_nonempty with h|live
  · simp [h]
  let S := u.image z
  let T := Finset.univ.filter (fun t => ∃ q ∈ u, nbr q t)
  let V := u.biUnion edges
  have cover : T ⊆ V ∪ E := by
    intro t ht
    obtain ⟨q,hq,adj⟩ := (Finset.mem_filter.mp ht).2
    by_cases out : t ∈ E
    · exact Finset.mem_union.mpr (.inr out)
    exact Finset.mem_union.mpr (.inl (Finset.mem_biUnion.mpr
      ⟨q,hq,Finset.mem_filter.mpr ⟨Finset.mem_univ _,out,adj⟩⟩))
  have nT := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have liftS (a) (ha : a ∈ S) : ∃ q ∈ u, z q = a := Finset.mem_image.mp ha
  have witness (a) (ha : a ∈ S) : ∃ b, ¬clear a → via a b := by
    obtain ⟨q,_,rfl⟩ := liftS a ha
    rcases q.property.2.2 with h|⟨_,b,h⟩
    · exact ⟨x,fun nh => (nh h).elim⟩
    exact ⟨b,fun _ => h⟩
  choose! w hw using witness
  let B (a : P) : Finset P := if clear a then ∅ else {w a}
  have bill : u.card + (∑ a ∈ S, (B a).card) ≤ 2 * S.card := by
    have parts : Set.MapsTo z (↑u) (↑S) := fun _ h => Finset.mem_image_of_mem _ h
    rw [Finset.card_eq_sum_card_fiberwise parts,← Finset.sum_add_distrib,mul_comm]
    change _ ≤ S.card • (2 : ℕ)
    rw [← Finset.sum_const]
    apply Finset.sum_le_sum
    intro a ha
    let v := u.filter (fun q => z q = a)
    have bit : Set.InjOn (fun q : M => q.val.2) ↑v := by
      intro p hp q hq e
      exact Subtype.ext (Prod.ext (((Finset.mem_filter.mp hp).2).trans
        (Finset.mem_filter.mp hq).2.symm) e)
    by_cases c : clear a
    · have sz := Finset.card_le_card_of_injOn (fun q : M => q.val.2)
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _) bit
      rw [show B a = ∅ from if_pos c,Finset.card_empty,Nat.add_zero]
      exact sz.trans (show (Finset.univ : Finset Bool).card ≤ 2 by decide)
    have allFalse : Set.MapsTo (fun q : M => q.val.2) ↑v ↑({false} : Finset Bool) := by
      intro q hq
      have val : z q = a := (Finset.mem_filter.mp hq).2
      have nc : ¬ clear (z q) := by rwa [val]
      exact Finset.mem_singleton.mpr ((q.property.2.2.resolve_left nc).1)
    have sz := Finset.card_le_card_of_injOn _ allFalse bit
    rw [show B a = {w a} from if_neg c,Finset.card_singleton]
    rw [Finset.card_singleton] at sz
    exact Nat.add_le_add_right sz 1
  have sy : y ∉ T := by
    intro h
    obtain ⟨q,_,p⟩ := (Finset.mem_filter.mp h).2
    rcases p with h|h
    · exact xy h.1
    have sub : Set.Ioi (z q) ⊆ Set.Ioi y := Set.Ioi_subset_Ioi q.property.1
    exact h.not_ge (q.property.2.1.trans (Set.ncard_le_ncard sub))
  have lim : 2 * S.card + r < T.card + ∑ a ∈ S, (B a).card := by
    refine bound x y win xy yx S B T r (live.image _) sy ?_ ?_ ?_ ?_
    · intro a ha
      obtain ⟨q,hq,rfl⟩ := liftS a ha
      refine ⟨q.property.1,?_⟩
      intro d hd
      by_cases c : clear (z q)
      · exact (c d hd).imp_right Or.inl
      rcases (hw _ ha c).2 d hd with h|h|h
      · exact .inl h
      · exact .inr (.inl h)
      exact .inr (.inr ⟨w (z q),by simp [B,c],h⟩)
    · intro a ha t xt at'
      obtain ⟨q,hq,rfl⟩ := liftS a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,q,hq,.inl ⟨xt,at'⟩⟩
    · rintro a (ha|ha)
      · obtain ⟨q,_,rfl⟩ := liftS a ha
        exact q.property.2.1
      obtain ⟨q,hq⟩ := live
      exact le_of_not_gt (fun l => ha (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,q,hq,.inr l⟩))
    · intro a ha b hb
      by_cases c : clear a
      · simp [B,c] at hb
      have e : b = w a := by simpa [B,c] using hb
      rw [e]
      exact (hw a ha c).1
  change u.card ≤ V.card
  omega
end Robust

theorem OMA.solution : OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H2_R1_H2_R1.H4 := by
  intro P i j R h
  exact Robust.matchAfterDeletion R h
