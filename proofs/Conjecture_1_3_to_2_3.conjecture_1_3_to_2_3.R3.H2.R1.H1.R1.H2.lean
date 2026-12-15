import OMAReductions.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H2_R1_H1_R1
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Extension.Linear
import Mathlib.Order.Interval.Set.Nat
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Cover
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Zify
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Ring

-- Credit: @markjspivey-xwisee
/- A structural theorem for finite posets with two minimal elements.
Use exchange and conditional counting inequalities to control the
maximal points that usually precede the later minimum. The single and
multiple maximal point cases are handled separately. -/

private theorem rankIfTrue {c : Prop} [Decidable c] (h : c) {α : Sort*} {x y : α} :
    (if c then x else y) = x := by simp [h]

private theorem rankIfFalse {c : Prop} [Decidable c] (h : ¬ c) {α : Sort*} {x y : α} :
    (if c then x else y) = y := by simp [h]

open scoped FinsetFamily

namespace FiniteOrderCorrelation

theorem lower_event_counts {α : Type*} [DistribLattice α] (s : Finset α)
    (meet_mem : ∀ ⦃a b⦄, a ∈ s → b ∈ s → a ⊓ b ∈ s)
    (join_mem : ∀ ⦃a b⦄, a ∈ s → b ∈ s → a ⊔ b ∈ s)
    (A B : α → Prop) [DecidablePred A] [DecidablePred B]
    (lowerA : ∀ ⦃a b⦄, a ≤ b → A b → A a)
    (lowerB : ∀ ⦃a b⦄, a ≤ b → B b → B a) :
    (s.filter A).card * (s.filter B).card ≤
      (s.filter (fun a => A a ∧ B a)).card * s.card := by
  classical
  have hmeet : s.filter A ⊼ s.filter B ⊆ s.filter (fun a => A a ∧ B a) := by
    intro a ha
    obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_infs.mp ha
    obtain ⟨hb, hA⟩ := Finset.mem_filter.mp hb
    obtain ⟨hc, hB⟩ := Finset.mem_filter.mp hc
    exact Finset.mem_filter.mpr ⟨meet_mem hb hc, lowerA inf_le_left hA, lowerB inf_le_right hB⟩
  have hjoin : s.filter A ⊻ s.filter B ⊆ s := by
    intro a ha
    obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_sups.mp ha
    exact join_mem (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hc).1
  exact (Finset.le_card_infs_mul_card_sups _ _).trans
    (Nat.mul_le_mul (Finset.card_le_card hmeet) (Finset.card_le_card hjoin))

variable {P : Type*}

abbrev Grid (m : ℕ) (P : Type*) := Option P → Fin (2 * m + 1)

private theorem min_add (a b c : ℕ) : min (a + c) (b + c) = min a b + c := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (Nat.add_le_add_right h c)]
  · rw [min_eq_right h, min_eq_right (Nat.add_le_add_right h c)]

private theorem max_add (a b c : ℕ) : max (a + c) (b + c) = max a b + c := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (Nat.add_le_add_right h c)]
  · rw [max_eq_left h, max_eq_left (Nat.add_le_add_right h c)]

private theorem val_inf {m : ℕ} (f g : Grid m P) (a : Option P) :
    ((f ⊓ g) a).val = min (f a).val (g a).val := by
  rw [Pi.inf_apply]
  rcases le_total (f a) (g a) with h | h
  · rw [inf_of_le_left h, min_eq_left (show (f a).val ≤ (g a).val from h)]
  · rw [inf_of_le_right h, min_eq_right (show (g a).val ≤ (f a).val from h)]

private theorem val_sup {m : ℕ} (f g : Grid m P) (a : Option P) :
    ((f ⊔ g) a).val = max (f a).val (g a).val := by
  rw [Pi.sup_apply]
  rcases le_total (f a) (g a) with h | h
  · rw [sup_of_le_right h, max_eq_right (show (f a).val ≤ (g a).val from h)]
  · rw [sup_of_le_left h, max_eq_left (show (g a).val ≤ (f a).val from h)]

private def rebase (m : ℕ) (w : P) (r : P → Fin (m + 1)) : Grid m P
  | none => ⟨m - (r w).val, by omega⟩
  | some a => ⟨(r a).val + (m - (r w).val), by have := (r a).isLt; omega⟩

private theorem rebase_before {m : ℕ} (w a : P) (r : P → Fin (m + 1)) :
    ((rebase m w r) (some a)).val < m ↔ r a < r w := by
  change (r a).val + (m - (r w).val) < m ↔ (r a).val < (r w).val
  have := (r w).isLt
  omega

variable [Preorder P]

def Feasible (m : ℕ) (w : P) (f : Grid m P) : Prop :=
  (f none).val ≤ m ∧ (f (some w)).val = m ∧
    (∀ a : P, (f none).val ≤ (f (some a)).val ∧ (f (some a)).val ≤ (f none).val + m) ∧
    (∀ ⦃a b : P⦄, a ≤ b → (f (some a)).val ≤ (f (some b)).val)

private theorem feasible_inf {m : ℕ} {w : P} {f g : Grid m P}
    (hf : Feasible m w f) (hg : Feasible m w g) : Feasible m w (f ⊓ g) := by
  rcases hf with ⟨hf0, hfw, hfB, hfM⟩
  rcases hg with ⟨hg0, hgw, hgB, hgM⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [val_inf]
    exact (min_le_left _ _).trans hf0
  · rw [val_inf, hfw, hgw, min_self]
  · intro a
    rw [val_inf, val_inf]
    exact ⟨min_le_min (hfB a).1 (hgB a).1,
      min_add _ _ m ▸ min_le_min (hfB a).2 (hgB a).2⟩
  · intro a b hab
    simp only [val_inf]
    exact min_le_min (hfM hab) (hgM hab)

private theorem feasible_sup {m : ℕ} {w : P} {f g : Grid m P}
    (hf : Feasible m w f) (hg : Feasible m w g) : Feasible m w (f ⊔ g) := by
  rcases hf with ⟨hf0, hfw, hfB, hfM⟩
  rcases hg with ⟨hg0, hgw, hgB, hgM⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [val_sup]
    exact max_le hf0 hg0
  · rw [val_sup, hfw, hgw, max_self]
  · intro a
    rw [val_sup, val_sup]
    exact ⟨max_le_max (hfB a).1 (hgB a).1,
      max_add _ _ m ▸ max_le_max (hfB a).2 (hgB a).2⟩
  · intro a b hab
    simp only [val_sup]
    exact max_le_max (hfM hab) (hgM hab)

private theorem rebase_feasible {m : ℕ} {w : P} {r : P → Fin (m + 1)}
    (hr : Monotone r) : Feasible m w (rebase m w r) := by
  refine ⟨Nat.sub_le _ _, ?_, ?_, ?_⟩
  · change (r w).val + (m - (r w).val) = m
    have := (r w).isLt
    omega
  · intro a
    change m - (r w).val ≤ (r a).val + (m - (r w).val) ∧
      (r a).val + (m - (r w).val) ≤ (m - (r w).val) + m
    have := (r a).isLt
    omega
  · intro a b hab
    exact Nat.add_le_add_right (hr hab) _

private def unbase {m : ℕ} {w : P} {f : Grid m P} (hf : Feasible m w f)
    (a : P) : Fin (m + 1) :=
  ⟨(f (some a)).val - (f none).val, by have := (hf.2.2.1 a).2; omega⟩

private theorem unbase_mono {m : ℕ} {w : P} {f : Grid m P} (hf : Feasible m w f) :
    Monotone (unbase hf) := fun _ _ hab => Nat.sub_le_sub_right (hf.2.2.2 hab) _

private theorem rebase_unbase {m : ℕ} {w : P} {f : Grid m P} (hf : Feasible m w f) :
    rebase m w (unbase hf) = f := by
  have h0 := hf.1
  have hw := hf.2.1
  funext a
  apply Fin.ext
  cases a with
  | none =>
    change m - ((f (some w)).val - (f none).val) = (f none).val
    omega
  | some a =>
    have hb := (hf.2.2.1 a).1
    change (f (some a)).val - (f none).val + (m - ((f (some w)).val - (f none).val)) =
      (f (some a)).val
    omega

variable [Fintype P]

noncomputable def timeCount (m : ℕ) (event : (P → Fin (m + 1)) → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter (fun r => Monotone r ∧ event r)).card

private noncomputable def feasibleFinset (m : ℕ) (w : P) : Finset (Grid m P) := by
  classical
  exact Finset.univ.filter (Feasible m w)

private theorem timeCount_eq {m : ℕ} {w : P} (event : (P → Fin (m + 1)) → Prop)
    (shifted : Grid m P → Prop) [DecidablePred shifted]
    (he : ∀ r, shifted (rebase m w r) ↔ event r) :
    timeCount m event = ((feasibleFinset m w).filter shifted).card := by
  classical
  unfold timeCount
  refine Finset.card_bij (fun r _ => rebase m w r) ?_ ?_ ?_
  · intro r hr
    obtain ⟨hmono, hEvent⟩ := (Finset.mem_filter.mp hr).2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rebase_feasible hmono⟩, (he r).mpr hEvent⟩
  · intro r _ s _ hrs
    funext a
    apply Fin.ext
    have hshift := congrArg (fun f : Grid m P => (f none).val) hrs
    have hvalue := congrArg (fun f : Grid m P => (f (some a)).val) hrs
    change m - (r w).val = m - (s w).val at hshift
    change (r a).val + (m - (r w).val) = (s a).val + (m - (s w).val) at hvalue
    omega
  · intro f hf
    obtain ⟨hfF, hfE⟩ := Finset.mem_filter.mp hf
    have hs := (Finset.mem_filter.mp hfF).2
    refine ⟨unbase hs, ?_, rebase_unbase hs⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, unbase_mono hs, (he _).mp ?_⟩
    rwa [rebase_unbase hs]

def Comparisons {m : ℕ} (checks : List (P × P)) (r : P → Fin m) : Prop :=
  ∀ p ∈ checks, r p.1 < r p.2

omit [Preorder P] [Fintype P] in
private theorem comparisons_comp_iff {m k : ℕ} (h : Fin m ↪o Fin k)
    (checks : List (P × P)) (r : P → Fin m) :
    Comparisons checks (h ∘ r) ↔ Comparisons checks r := by
  simp only [Comparisons, Function.comp_apply, OrderEmbedding.lt_iff_lt]

noncomputable def timeSet (m : ℕ) (checks : List (P × P)) : Finset (P → Fin m) := by
  classical
  exact Finset.univ.filter (fun r => Monotone r ∧ Comparisons checks r)

noncomputable def injectiveTimes (m : ℕ) (checks : List (P × P)) : Finset (P → Fin m) := by
  classical
  exact (timeSet m checks).filter Function.Injective

@[simp] theorem mem_timeSet {m : ℕ} {checks : List (P × P)} {r : P → Fin m} :
    r ∈ timeSet m checks ↔ Monotone r ∧ Comparisons checks r := by
  classical
  simp [timeSet]

@[simp] theorem mem_injectiveTimes {m : ℕ} {checks : List (P × P)} {r : P → Fin m} :
    r ∈ injectiveTimes m checks ↔
      (Monotone r ∧ Comparisons checks r) ∧ Function.Injective r := by
  classical
  simp [injectiveTimes]

private abbrev TimeChoices (m n : ℕ) := (Finset.univ : Finset (Fin m)).powersetCard n

omit [Preorder P] in
private theorem rank_surjective {r : P → Fin (Fintype.card P)} (h : Function.Injective r) :
    Function.Surjective r := by
  exact (Fintype.bijective_iff_injective_and_card r).2 ⟨h, by simp⟩ |>.2

omit [Preorder P] in
private theorem image_rank_time {m : ℕ} {r : P → Fin (Fintype.card P)}
    (hr : Function.Surjective r) {s : Finset (Fin m)} (hs : s.card = Fintype.card P) :
    Finset.univ.image (s.orderEmbOfFin hs ∘ r) = s := by
  ext t
  constructor
  · intro ht
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ht
    exact ((s.orderIsoOfFin hs) (r a)).property
  · intro ht
    obtain ⟨a, ha⟩ := hr ((s.orderIsoOfFin hs).symm ⟨t, ht⟩)
    refine Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ?_⟩
    change ((s.orderIsoOfFin hs) (r a)).val = t
    rw [ha, OrderIso.apply_symm_apply]

theorem injectiveTimes_factor (m : ℕ) (checks : List (P × P)) :
    (injectiveTimes m checks).card =
      (injectiveTimes (Fintype.card P) checks).card * (m.choose (Fintype.card P)) := by
  classical
  let n := Fintype.card P
  let ranks := injectiveTimes n checks
  let choices := TimeChoices m n
  have choicesCard : choices.card = m.choose n := by
    simp [choices, TimeChoices, Finset.card_powersetCard]
  rw [← choicesCard, ← Finset.card_product]
  symm
  let encode (p : (P → Fin n) × Finset (Fin m)) (hp : p ∈ ranks ×ˢ choices) : P → Fin m :=
    p.2.orderEmbOfFin (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp).2).2 ∘ p.1
  refine Finset.card_bij encode ?_ ?_ ?_
  · intro p hp
    obtain ⟨hr, hchoices⟩ := Finset.mem_product.mp hp
    obtain ⟨⟨hmono, hchecks⟩, hinj⟩ := mem_injectiveTimes.mp hr
    let emb := p.2.orderEmbOfFin (Finset.mem_powersetCard.mp hchoices).2
    exact mem_injectiveTimes.mpr
      ⟨⟨emb.monotone.comp hmono, (comparisons_comp_iff emb checks p.1).mpr hchecks⟩,
        emb.injective.comp hinj⟩
  · rintro ⟨r, s⟩ hrs ⟨r', s'⟩ hrs' he
    obtain ⟨hr, hs⟩ := Finset.mem_product.mp hrs
    obtain ⟨hr', hs'⟩ := Finset.mem_product.mp hrs'
    have hrS := rank_surjective (mem_injectiveTimes.mp hr).2
    have hrS' := rank_surjective (mem_injectiveTimes.mp hr').2
    have hss : s = s' := by
      calc
        s = Finset.univ.image (encode (r, s) hrs) :=
          (image_rank_time hrS (Finset.mem_powersetCard.mp hs).2).symm
        _ = Finset.univ.image (encode (r', s') hrs') := congrArg (Finset.univ.image) he
        _ = s' := image_rank_time hrS' (Finset.mem_powersetCard.mp hs').2
    subst s'
    have hrr : r = r' := by
      funext a
      exact (s.orderEmbOfFin (Finset.mem_powersetCard.mp hs).2).injective (congrFun he a)
    rw [hrr]
  · intro r hr
    obtain ⟨⟨hmono, hchecks⟩, hinj⟩ := mem_injectiveTimes.mp hr
    let s := Finset.univ.image r
    have hs : s.card = n := by
      simp [s, n, Finset.card_image_of_injective _ hinj]
    let iso := s.orderIsoOfFin hs
    let rank (a : P) := iso.symm ⟨r a, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩
    have decoded : s.orderEmbOfFin hs ∘ rank = r := by
      funext a
      change (iso (rank a)).val = r a
      simp [rank]
    have hm : Monotone rank := by
      intro a b hab
      have h := hmono hab
      rw [← decoded] at h
      exact (s.orderEmbOfFin hs).le_iff_le.mp h
    have hc : Comparisons checks rank := by
      rw [← decoded] at hchecks
      exact (comparisons_comp_iff (s.orderEmbOfFin hs) checks rank).mp hchecks
    have hi : Function.Injective rank := by
      intro a b hab
      apply hinj
      rw [← decoded]
      exact congrArg (s.orderEmbOfFin hs) hab
    have hmem : (rank, s) ∈ ranks ×ˢ choices :=
      Finset.mem_product.mpr ⟨mem_injectiveTimes.mpr ⟨⟨hm, hc⟩, hi⟩,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hs⟩⟩
    exact ⟨(rank, s), hmem, decoded⟩

private noncomputable def collisions (m : ℕ) (P : Type*) [Fintype P] :
    Finset (P → Fin m) := by
  classical
  exact Finset.univ.filter (fun r => ¬ Function.Injective r)

private noncomputable def equalPair (m : ℕ) (p : P × P) : Finset (P → Fin m) := by
  classical
  exact Finset.univ.filter (fun r => p.1 ≠ p.2 ∧ r p.1 = r p.2)

omit [Preorder P] in
private theorem equalPair_bound (m : ℕ) (p : P × P) :
    (equalPair m p).card ≤ m ^ (Fintype.card P - 1) := by
  classical
  let omitted := {a : P // a ≠ p.1}
  let restrict (r : P → Fin m) (a : omitted) := r a.val
  have hcard : Fintype.card omitted = Fintype.card P - 1 := by
    change Fintype.card {a : P // ¬ a = p.1} = _
    rw [Fintype.card_subtype_compl]
    simp
  have bound : (equalPair m p).card ≤ (Finset.univ : Finset (omitted → Fin m)).card := by
    refine Finset.card_le_card_of_injOn restrict (fun _ _ => Finset.mem_univ _) ?_
    intro r hr t ht hrt
    have hr' : p.1 ≠ p.2 ∧ r p.1 = r p.2 := (Finset.mem_filter.mp hr).2
    have ht' : p.1 ≠ p.2 ∧ t p.1 = t p.2 := (Finset.mem_filter.mp ht).2
    funext a
    by_cases ha : a = p.1
    · subst a
      rw [hr'.2, ht'.2]
      exact congrFun hrt ⟨p.2, Ne.symm hr'.1⟩
    · exact congrFun hrt ⟨a, ha⟩
  simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hcard] using bound

omit [Preorder P] in
private theorem collision_bound (m : ℕ) :
    (collisions m P).card ≤ Fintype.card P ^ 2 * m ^ (Fintype.card P - 1) := by
  classical
  let pairs : Finset (P × P) := Finset.univ
  have cover : collisions m P ⊆ pairs.biUnion (equalPair m) := by
    intro r hr
    have hi : ¬ Function.Injective r := (Finset.mem_filter.mp hr).2
    unfold Function.Injective at hi
    push Not at hi
    obtain ⟨a, b, hab, hne⟩ := hi
    exact Finset.mem_biUnion.mpr
      ⟨(a, b), Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hab⟩⟩
  calc
    (collisions m P).card ≤ (pairs.biUnion (equalPair m)).card := Finset.card_le_card cover
    _ ≤ ∑ p ∈ pairs, (equalPair m p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ pairs, m ^ (Fintype.card P - 1) :=
      Finset.sum_le_sum (fun p _ => equalPair_bound m p)
    _ = Fintype.card P ^ 2 * m ^ (Fintype.card P - 1) := by
      simp [pairs, pow_two]

private theorem timeSet_between (m : ℕ) (checks : List (P × P)) :
    (injectiveTimes m checks).card ≤ (timeSet m checks).card ∧
      (timeSet m checks).card ≤ (injectiveTimes m checks).card + (collisions m P).card := by
  classical
  constructor
  · exact Finset.card_le_card (Finset.filter_subset _ _)
  · have cover : timeSet m checks ⊆ injectiveTimes m checks ∪ collisions m P := by
      intro r hr
      by_cases hi : Function.Injective r
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hr, hi⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
    exact (Finset.card_le_card cover).trans (Finset.card_union_le _ _)

private theorem pow_le_descFactorial (m n k : ℕ) (h : k + n ≤ m) :
    k ^ n ≤ m.descFactorial n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ, Nat.descFactorial_succ, Nat.mul_comm (k ^ n) k]
    exact Nat.mul_le_mul (by omega) (ih (by omega))

private theorem choose_growth (n k : ℕ) :
    k ^ n ≤ (n + k).choose n * n.factorial := by
  rw [Nat.mul_comm ((n + k).choose n), ← Nat.descFactorial_eq_factorial_mul_choose]
  exact pow_le_descFactorial _ _ _ (by omega)

private theorem tie_error_growth (n k : ℕ) (hn : 0 < n) (hk : 0 < k) :
    k * (n ^ 2 * (n + k) ^ (n - 1)) ≤
      (n ^ 2 * (n + 1) ^ (n - 1) * n.factorial) * (n + k).choose n := by
  let D := n ^ 2 * (n + 1) ^ (n - 1)
  have hnk : n + k ≤ (n + 1) * k := by
    rw [Nat.add_mul, Nat.one_mul]
    have h := Nat.mul_le_mul_left n (show 1 ≤ k by omega)
    rw [Nat.mul_one] at h
    omega
  have hp := Nat.pow_le_pow_left hnk (n - 1)
  rw [mul_pow] at hp
  have he : k ^ (n - 1) * k = k ^ n := by
    rw [← Nat.pow_succ]
    congr 1
    omega
  calc
    k * (n ^ 2 * (n + k) ^ (n - 1)) ≤ k * (n ^ 2 * ((n + 1) ^ (n - 1) * k ^ (n - 1))) :=
      Nat.mul_le_mul_left k (Nat.mul_le_mul_left _ hp)
    _ = D * (k ^ (n - 1) * k) := by dsimp [D]; ac_rfl
    _ = D * k ^ n := by rw [he]
    _ ≤ D * ((n + k).choose n * n.factorial) := Nat.mul_le_mul_left D (choose_growth n k)
    _ = _ := by dsimp [D]; ac_rfl

private theorem count_product_of_small_error (a b c d scale error : ℕ)
    (hscale : 0 < scale) (small : (c + d + 1) * error < scale)
    (scaled : (a * scale) * (b * scale) ≤ (c * scale + error) * (d * scale + error)) :
    a * b ≤ c * d := by
  apply Nat.le_of_not_gt
  intro hbad
  have hg := Nat.mul_le_mul_right (scale * scale) (show c * d + 1 ≤ a * b by omega)
  have hs := Nat.mul_lt_mul_of_pos_right small hscale
  have he := (Nat.le_mul_of_pos_left error (show 0 < c + d + 1 by omega)).trans small.le
  have he' := Nat.mul_le_mul_left error he
  nlinarith only [scaled, hg, hs, he']

def oneBasedOrders (checks : List (P × P)) : Set (P →o ℕ) :=
  {f | Set.range f = Set.Icc 1 (Fintype.card P) ∧ ∀ p ∈ checks, f p.1 < f p.2}

theorem oneBasedOrders_ncard (checks : List (P × P)) :
    (oneBasedOrders checks).ncard = (injectiveTimes (Fintype.card P) checks).card := by
  classical
  let n := Fintype.card P
  let ranks := injectiveTimes n checks
  let toOrder (r : ↥ranks) : P →o ℕ :=
    ⟨fun a => (r.val a).val + 1, fun _ _ hab =>
      Nat.succ_le_succ ((mem_injectiveTimes.mp r.property).1.1 hab)⟩
  have toOrder_injective : Function.Injective toOrder := by
    intro r s h
    apply Subtype.ext
    funext a
    apply Fin.ext
    have he := congrArg (fun f : P →o ℕ => f a) h
    change (r.val a).val + 1 = (s.val a).val + 1 at he
    omega
  have hRange : Set.range toOrder = oneBasedOrders checks := by
    ext f
    constructor
    · rintro ⟨r, rfl⟩
      obtain ⟨⟨_, hchecks⟩, hi⟩ := mem_injectiveTimes.mp r.property
      refine ⟨?_, ?_⟩
      · ext k
        constructor
        · rintro ⟨a, rfl⟩
          have ha := (r.val a).isLt
          change 1 ≤ (r.val a).val + 1 ∧ (r.val a).val + 1 ≤ n
          omega
        · intro h
          obtain ⟨hl, hu⟩ := Set.mem_Icc.mp h
          let j : Fin n := ⟨k - 1, by change k ≤ n at hu; omega⟩
          obtain ⟨a, ha⟩ := rank_surjective hi j
          refine ⟨a, ?_⟩
          change (r.val a).val + 1 = k
          rw [ha]
          change k - 1 + 1 = k
          omega
      · intro p hp
        exact Nat.succ_lt_succ (hchecks p hp)
    · intro hf
      obtain ⟨hfull, hchecks⟩ := hf
      have bounds (a : P) : 1 ≤ f a ∧ f a ≤ n := by
        have ha : f a ∈ Set.range f := ⟨a, rfl⟩
        rw [hfull] at ha
        exact ha
      let rank (a : P) : Fin n := ⟨f a - 1, by have := bounds a; omega⟩
      have hrM : Monotone rank := fun _ _ hab => Nat.sub_le_sub_right (f.monotone hab) 1
      have hrS : Function.Surjective rank := by
        intro j
        have h : j.val + 1 ∈ Set.range f := by
          rw [hfull]
          have hj := j.isLt
          exact ⟨by omega, by change j.val + 1 ≤ n; omega⟩
        obtain ⟨a, ha⟩ := h
        exact ⟨a, Fin.ext (by change f a - 1 = j.val; omega)⟩
      have hrI : Function.Injective rank :=
        ((Fintype.bijective_iff_surjective_and_card rank).2 ⟨hrS, by simp [n]⟩).1
      have hrC : Comparisons checks rank := by
        intro p hp
        have hl := (bounds p.1).1
        have hu := (bounds p.2).1
        have hlt := hchecks p hp
        change f p.1 - 1 < f p.2 - 1
        omega
      refine ⟨⟨rank, mem_injectiveTimes.mpr ⟨⟨hrM, hrC⟩, hrI⟩⟩, ?_⟩
      ext a
      have ha := (bounds a).1
      change f a - 1 + 1 = f a
      omega
  rw [← hRange, Set.ncard_range_of_injective toOrder_injective]
  simpa only [Nat.card_eq_fintype_card] using (Fintype.card_coe ranks)

end FiniteOrderCorrelation

namespace LaterMinimumChain

variable {P : Type}

structure IsRankExtension (le : P → P → Prop) (n : Nat) (rank : P → Nat) : Prop where
  respects : ∀ {a b : P}, le a b → rank a ≤ rank b
  injective : ∀ {a b : P}, rank a = rank b → a = b
  bounds : ∀ a : P, 1 ≤ rank a ∧ rank a ≤ n
  onto : ∀ k : Nat, 1 ≤ k → k ≤ n → ∃ a : P, rank a = k

private theorem nodup_map_of_injOn {α β : Type} {l : List α} (f : α → β)
    (hl : l.Nodup) (hf : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hl.2 (fun y hy z hz => hf y (by simp [hy]) z (by simp [hz]))⟩
    intro hx
    obtain ⟨y, hy, hxy⟩ := List.mem_map.mp hx
    have hyx := hf y (by simp [hy]) x (by simp) hxy
    exact hl.1 (by simpa [hyx] using hy)

def before (a w : P) (rank : P → Nat) : Bool := decide (rank a < rank w)

def atRank (w : P) (k : Nat) (rank : P → Nat) : Bool := decide (rank w = k)

private def swapPrev (r k : Nat) : Nat :=
  if k = r then r - 1 else if k = r - 1 then r else k

private theorem swapPrev_twice {r : Nat} (hr : 1 < r) (k : Nat) :
    swapPrev r (swapPrev r k) = k := by
  have hne : r - 1 ≠ r := by omega
  by_cases h₁ : k = r
  · simp [swapPrev, h₁, hne]
  · by_cases h₂ : k = r - 1
    · simp [swapPrev, h₂, hne]
    · simp [swapPrev, h₁, h₂]

private theorem swapPrev_extension {le : P → P → Prop} {n : Nat} {w : P} {rank : P → Nat}
    (h : IsRankExtension le n rank) (minimal : ∀ x, le x w → x = w)
    (hr : 1 < rank w) :
    IsRankExtension le n (fun x => swapPrev (rank w) (rank x)) := by
  have hb (k : Nat) (hk₁ : 1 ≤ k) (hk₂ : k ≤ n) :
      1 ≤ swapPrev (rank w) k ∧ swapPrev (rank w) k ≤ n := by
    have hmax := (h.bounds w).2
    unfold swapPrev
    split
    · omega
    · split <;> omega
  refine ⟨?_, ?_, fun x => hb _ (h.bounds x).1 (h.bounds x).2, ?_⟩
  · intro a b hab
    by_cases hbw : b = w
    · subst b
      rw [minimal a hab]
    · have hbr : rank b ≠ rank w := fun he => hbw (h.injective he)
      have hrank := h.respects hab
      by_cases haw : a = w
      · subst a
        rw [swapPrev, rankIfTrue rfl, swapPrev, rankIfFalse hbr]
        split <;> omega
      · have har : rank a ≠ rank w := fun he => haw (h.injective he)
        rw [swapPrev, rankIfFalse har, swapPrev, rankIfFalse hbr]
        split <;> split <;> omega
  · intro a b he
    have he' := congrArg (swapPrev (rank w)) he
    exact h.injective (by simpa only [swapPrev_twice hr] using he')
  · intro k hk₁ hk₂
    have hs := hb k hk₁ hk₂
    obtain ⟨a, ha⟩ := h.onto _ hs.1 hs.2
    exact ⟨a, by rw [ha, swapPrev_twice hr]⟩

private theorem countP_le_of_injection {α : Type} (l : List α) (nd : l.Nodup)
    (source target : α → Bool) (f : α → α)
    (into : ∀ x ∈ l.filter source, f x ∈ l.filter target)
    (inj : ∀ x ∈ l.filter source, ∀ y ∈ l.filter source, f x = f y → x = y) :
    l.countP source ≤ l.countP target := by
  have hm := nodup_map_of_injOn f ((List.filter_sublist (p := source)).nodup nd) inj
  have hsub : (l.filter source).map f ⊆ l.filter target := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact into x hx
  simpa only [List.length_map, List.countP_eq_length_filter] using hm.length_le_of_subset hsub

private theorem count_up_to_succ (extensions : List (P → Nat)) (w : P) (k : Nat) :
    extensions.countP (fun rank => decide (rank w ≤ k + 1)) =
      extensions.countP (fun rank => decide (rank w ≤ k)) +
        extensions.countP (atRank w (k + 1)) := by
  induction extensions with
  | nil => rfl
  | cons rank rest ih =>
    simp only [List.countP_cons, ih, atRank]
    by_cases h₁ : rank w ≤ k
    · have h₂ : rank w ≤ k + 1 := by omega
      have h₃ : rank w ≠ k + 1 := by omega
      simp [h₁, h₂, h₃]
      omega
    · by_cases h₂ : rank w = k + 1
      · have hk : ¬ k + 1 ≤ k := by omega
        simp [h₂, hk, Nat.add_assoc]
      · have h₃ : ¬ rank w ≤ k + 1 := by omega
        simp [h₁, h₂, h₃]

private theorem cut_determines_rank {le : P → P → Prop} {n : Nat} {rank : P → Nat} {w : P}
    (h : IsRankExtension le n rank) (cut : List P) (nd : cut.Nodup)
    (hasBefore : ∀ x, rank x < rank w ↔ x ∈ cut) : rank w = cut.length + 1 := by
  let ranks := cut.map fun x => rank x - 1
  let initial := List.range (rank w - 1)
  have hrs : ranks.Nodup := nodup_map_of_injOn _ nd fun a _ b _ he =>
    h.injective (by have ha := (h.bounds a).1; have hb := (h.bounds b).1; omega)
  have hLower : ranks ⊆ initial := by
    intro j hj
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hj
    have h₁ := (h.bounds a).1
    exact List.mem_range.mpr (by have := (hasBefore a).mpr ha; omega)
  have hUpper : initial ⊆ ranks := by
    intro j hj
    have hj' := List.mem_range.mp hj
    have hs := (h.bounds w).2
    obtain ⟨a, ha⟩ := h.onto (j + 1) (by omega) (by omega)
    have ha' := (hasBefore a).mp (by omega)
    exact List.mem_map.mpr ⟨a, ha', by omega⟩
  have hIR : initial.Nodup := List.nodup_range
  have h₁ := hrs.length_le_of_subset hLower
  have h₂ := hIR.length_le_of_subset hUpper
  have hlen : ranks.length = initial.length := Nat.le_antisymm h₁ h₂
  have he : cut.length = rank w - 1 := by simpa [ranks, initial] using hlen
  have hnonzero := (h.bounds w).1
  omega

private theorem countP_add_le_ambient {α : Type} (l : List α) (p q ambient : α → Bool)
    (hp : ∀ x ∈ l, p x → ambient x) (hq : ∀ x ∈ l, q x → ambient x) :
    l.countP p + l.countP q ≤ l.countP ambient + l.countP (fun x => p x && q x) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ht := ih (fun x hx => hp x (by simp [hx])) (fun x hx => hq x (by simp [hx]))
    have hpa := hp a (by simp)
    have hqa := hq a (by simp)
    simp only [List.countP_cons]
    cases he₁ : p a <;> cases he₂ : q a <;> cases he₃ : ambient a <;>
      simp [he₁, he₂, he₃] at hpa hqa ⊢ <;> omega

def exitsBefore (w : P) (exits : List P) (rank : P → Nat) : Bool :=
  exits.any (fun e => before e w rank)

private theorem swapPrev_keeps_later {r k : Nat} (hr : 1 < r) (hk : r ≤ k) :
    swapPrev r r ≤ swapPrev r k := by
  unfold swapPrev
  rw [rankIfTrue rfl]
  split
  · omega
  · split <;> omega

theorem no_exit_rank_count_mono {le : P → P → Prop} {n : Nat} {w : P}
    (extensions : List (P → Nat))
    (nodup : extensions.Nodup)
    (enumerates : ∀ rank, rank ∈ extensions ↔ IsRankExtension le n rank)
    (minimal : ∀ x, le x w → x = w) (exits : List P)
    {k r : Nat} (hk : 1 ≤ k) (hkr : k ≤ r) :
    (extensions.filter (fun rank => !exitsBefore w exits rank)).countP (atRank w r) ≤
      (extensions.filter (fun rank => !exitsBefore w exits rank)).countP (atRank w k) := by
  let safe := extensions.filter (fun rank => !exitsBefore w exits rank)
  change safe.countP (atRank w r) ≤ safe.countP (atRank w k)
  have hsafe : safe.Nodup := (List.filter_sublist (p := fun rank => !exitsBefore w exits rank)).nodup nodup
  have step (j : Nat) (hj : 1 ≤ j) : safe.countP (atRank w (j + 1)) ≤ safe.countP (atRank w j) := by
    let shift (rank : P → Nat) := fun x => swapPrev (j + 1) (rank x)
    have hpos : 1 < j + 1 := by omega
    apply countP_le_of_injection safe hsafe _ _ shift
    · intro rank hr
      have hsource := List.mem_filter.mp hr
      have hold : rank w = j + 1 := by simpa [atRank] using hsource.2
      have hkept := List.mem_filter.mp hsource.1
      have hext := (enumerates rank).mp hkept.1
      have hnew := swapPrev_extension hext minimal (by rwa [hold])
      apply List.mem_filter.mpr
      refine ⟨List.mem_filter.mpr ⟨(enumerates _).mpr ?_, ?_⟩, ?_⟩
      · simpa only [shift, hold] using hnew
      · cases hhit : exitsBefore w exits (shift rank) with
        | false => rfl
        | true =>
          obtain ⟨e, he, hbefore⟩ := List.any_eq_true.mp hhit
          have hlater : rank w ≤ rank e := by
            apply Nat.le_of_not_lt
            intro hlt
            have hearly : exitsBefore w exits rank = true :=
              List.any_eq_true.mpr ⟨e, he, by simpa [before] using hlt⟩
            simpa [hearly] using hkept.2
          have hblocked : shift rank w ≤ shift rank e := by
            change swapPrev (j + 1) (rank w) ≤ swapPrev (j + 1) (rank e)
            rw [hold]
            exact swapPrev_keeps_later hpos (by rwa [← hold])
          have hbad : shift rank e < shift rank w := by simpa [before] using hbefore
          exact False.elim (Nat.not_le_of_lt hbad hblocked)
      · simp [atRank, shift, hold, swapPrev]
    · intro rank _ other _ he
      funext x
      have hx := congrArg (swapPrev (j + 1)) (congrFun he x)
      simpa only [shift, swapPrev_twice hpos] using hx
  induction r generalizing k with
  | zero => omega
  | succ r ih =>
    by_cases he : k = r + 1
    · subst k
      exact Nat.le_refl _
    · exact Nat.le_trans (step r (by omega)) (ih hk (by omega))

private theorem sum_map_add {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem sum_indicator {α : Type} (xs : List α) (p : α → Bool) :
    (xs.map (fun x => if p x then 1 else 0)).sum = xs.countP p := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
    omega

private theorem commute_counts {α β : Type} (xs : List α) (ys : List β) (p : β → α → Bool) :
    (ys.map (fun y => xs.countP (p y))).sum = (xs.map (fun x => ys.countP (fun y => p y x))).sum := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons a rest ih => simp
  | cons x rest ih =>
    simp only [List.countP_cons, List.map_cons, List.sum_cons, sum_map_add, sum_indicator, ih]
    omega

private theorem no_exit_before_cut_score {le : P → P → Prop} {n : Nat} {w : P}
    {rank : P → Nat} (h : IsRankExtension le n rank)
    (cut exits : List P) (cutNodup : cut.Nodup)
    (covers : ∀ x, ¬ le w x → x ∈ cut ∨ ∃ e ∈ exits, le e x)
    (avoids : (!exitsBefore w exits rank) = true) :
    cut.countP (fun x => before x w rank) = rank w - 1 := by
  let placed := cut.filter (fun x => before x w rank)
  have nd : placed.Nodup := (List.filter_sublist (p := fun x => before x w rank)).nodup cutNodup
  have hexact (x : P) : rank x < rank w ↔ x ∈ placed := by
    constructor
    · intro hx
      have hxA : ¬ le w x := fun hw => Nat.not_le_of_lt hx (h.respects hw)
      rcases covers x hxA with hcut | ⟨e, he, hex⟩
      · exact List.mem_filter.mpr ⟨hcut, by simpa [before] using hx⟩
      · have hlt : rank e < rank w := Nat.lt_of_le_of_lt (h.respects hex) hx
        have hit : exitsBefore w exits rank = true :=
          List.any_eq_true.mpr ⟨e, he, by simpa [before] using hlt⟩
        simp [hit] at avoids
    · intro hx
      simpa [before] using (List.mem_filter.mp hx).2
  have hcard := cut_determines_rank h placed nd hexact
  rw [List.countP_eq_length_filter]
  change placed.length = rank w - 1
  omega

end LaterMinimumChain

namespace ExactOrderRank

variable {P : Type} [PartialOrder P] [Finite P]

open LaterMinimumChain

omit [Finite P] in
private theorem in_bounds {f : P →o ℕ}
    (hr : Set.range f = Set.Icc 1 (Nat.card P)) (x : P) :
    f x ∈ Set.Icc 1 (Nat.card P) := by
  rw [← hr]
  exact Set.mem_range_self x

private theorem range_injective {f : P →o ℕ}
    (hr : Set.range f = Set.Icc 1 (Nat.card P)) : Function.Injective f := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  have hImage : (Finset.univ.image f : Finset ℕ) = Finset.Icc 1 (Fintype.card P) := by
    ext k
    have hk := Set.ext_iff.mp hr k
    simpa [Nat.card_eq_fintype_card] using hk
  have hCard : (Finset.univ.image f : Finset ℕ).card = (Finset.univ : Finset P).card := by
    rw [hImage]
    simp
  simpa using Finset.card_image_iff.mp hCard

private theorem family_finite (family : Set (P →o ℕ))
    (rangeDef : ∀ f, f ∈ family ↔ Set.range f = Set.Icc 1 (Nat.card P)) : family.Finite := by
  apply Set.Finite.of_finite_image (f := fun f : P →o ℕ => (f : P → ℕ))
  · apply Set.Finite.subset (Set.Finite.pi (fun _ : P => Set.finite_Icc 1 (Nat.card P)))
    rintro _ ⟨f, hf, rfl⟩ x _
    exact in_bounds ((rangeDef f).mp hf) x
  · intro a _ b _ h
    exact DFunLike.coe_injective h

theorem enumerate_order_homs (family : Set (P →o ℕ))
    (rangeDef : ∀ f, f ∈ family ↔ Set.range f = Set.Icc 1 (Nat.card P)) :
    ∃ ranks : List (P → ℕ), ranks.Nodup ∧
      (∀ rank, rank ∈ ranks ↔ IsRankExtension (· ≤ ·) (Nat.card P) rank) ∧
      ranks.length = family.ncard ∧
      (∀ event : (P → ℕ) → Bool, ranks.countP event =
        ({f ∈ family | event (f : P → ℕ) = true} : Set (P →o ℕ)).ncard) := by
  classical
  let fin := family_finite family rangeDef
  let raw := fin.toFinset.toList
  let forget (f : P →o ℕ) : P → ℕ := f
  let ranks := raw.map forget
  have rawNodup : raw.Nodup := fin.toFinset.nodup_toList
  have rawMem (f : P →o ℕ) : f ∈ raw ↔ f ∈ family := by simp [raw]
  have injForget : Function.Injective forget := DFunLike.coe_injective
  refine ⟨ranks, rawNodup.map injForget, ?_, ?_, ?_⟩
  · intro rank
    constructor
    · intro hr
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hr
      have hRange := (rangeDef f).mp ((rawMem f).mp hf)
      refine ⟨fun hle => f.monotone hle, fun he => range_injective hRange he, in_bounds hRange, ?_⟩
      intro k low high
      change k ∈ Set.range f
      rw [hRange]
      exact ⟨low, high⟩
    · intro h
      let f : P →o ℕ := ⟨rank, fun _ _ hle => h.respects hle⟩
      have hRange : Set.range f = Set.Icc 1 (Nat.card P) := by
        ext k
        constructor
        · rintro ⟨x, rfl⟩
          exact h.bounds x
        · intro hk
          exact h.onto k hk.1 hk.2
      have hf : f ∈ family := (rangeDef f).mpr hRange
      exact List.mem_map.mpr ⟨f, (rawMem f).mpr hf, rfl⟩
  · simp [ranks, raw, Set.ncard_eq_toFinset_card _ fin]
  · intro event
    change (raw.map forget).countP event = _
    rw [List.countP_map, List.countP_eq_length_filter]
    let subset := raw.filter (event ∘ forget)
    change subset.length = ({f ∈ family | event (f : P → ℕ) = true} : Set (P →o ℕ)).ncard
    have hn : subset.Nodup := (List.filter_sublist (p := event ∘ forget)).nodup rawNodup
    have hs : (subset.toFinset : Set (P →o ℕ)) = {f ∈ family | event (f : P → ℕ) = true} := by
      ext f
      simp [subset, rawMem, forget]
    rw [← List.toFinset_card_of_nodup hn, ← hs, Set.ncard_coe_finset]

theorem balance_counts_iff (count total : ℕ) (positive : 0 < total) :
    (total ≤ 3 * count ∧ 3 * count ≤ 2 * total) ↔
      (count / total : ℚ) ∈ Set.Icc (1 / 3) (2 / 3) := by
  have hq : (0 : ℚ) < total := by exact_mod_cast positive
  rw [Set.mem_Icc, le_div_iff₀ hq, div_le_iff₀ hq]
  constructor
  · rintro ⟨hl, hh⟩
    have hl' : (total : ℚ) ≤ 3 * (count : ℚ) := by exact_mod_cast hl
    have hh' : 3 * (count : ℚ) ≤ 2 * (total : ℚ) := by exact_mod_cast hh
    constructor <;> linarith
  · rintro ⟨hl, hh⟩
    have hl' : (total : ℚ) ≤ 3 * (count : ℚ) := by linarith
    have hh' : 3 * (count : ℚ) ≤ 2 * (total : ℚ) := by linarith
    exact ⟨by exact_mod_cast hl', by exact_mod_cast hh'⟩

end ExactOrderRank

namespace MinimumFrontier

open LaterMinimumChain ExactOrderRank FiniteOrderCorrelation

variable {P : Type} [PartialOrder P] [Fintype P]

def Blocked (r : P → ℕ) (a b : P) : Prop :=
  (∃ c, a < c ∧ r c ≤ r b) ∨ (∃ c, c < b ∧ r a ≤ r c)

omit [Fintype P] in
private theorem swap_valid [DecidableEq P] {a b : P} {r : P → ℕ} {n : ℕ}
    (v : IsRankExtension (· ≤ ·) n r) (h : r a < r b) (free : ¬ Blocked r a b) :
    IsRankExtension (· ≤ ·) n (r ∘ Equiv.swap a b) := by
  let t := Equiv.swap a b
  have ab : a ≠ b := fun e => h.ne (congrArg r e)
  refine ⟨?_,fun he => t.injective (v.injective he),fun z => v.bounds (t z),?_⟩
  · intro i j hij
    rcases hij.eq_or_lt with e|lt
    · exact le_of_eq (congrArg _ e)
    have hl : r i < r j := lt_of_le_of_ne (v.respects hij) (fun he => lt.ne (v.injective he))
    have left : i = a → r b < r j := by
      rintro rfl
      exact lt_of_not_ge fun hn => free (.inl ⟨j,lt,hn⟩)
    have right : j = b → r i < r a := by
      rintro rfl
      exact lt_of_not_ge fun hn => free (.inr ⟨i,lt,hn⟩)
    simp only [Function.comp_apply, Equiv.swap_apply_def]
    split_ifs <;> grind
  · intro k lo hi
    obtain ⟨i,he⟩ := v.onto k lo hi
    exact ⟨t.symm i, by change r (t (t.symm i)) = k; simpa using he⟩

omit [Fintype P] in
private theorem exchange_exact {a b : P} {n : ℕ} (E : List (P → ℕ)) (nd : E.Nodup)
    (en : ∀ r, r ∈ E ↔ IsRankExtension (· ≤ ·) n r)
    (free : P → P → (P → ℕ) → Bool)
    (hf : ∀ i j r, free i j r = true ↔ r i < r j ∧ ¬Blocked r i j) :
    E.countP (free a b) ≤ E.countP (free b a) := by
  classical
  let t := Equiv.swap a b
  apply LaterMinimumChain.countP_le_of_injection E nd _ _ (fun r => r ∘ t)
  · intro r hr
    obtain ⟨hr,hf'⟩ := List.mem_filter.mp hr
    obtain ⟨hab,hn⟩ := (hf a b r).mp hf'
    have v := (en r).mp hr
    refine List.mem_filter.mpr ⟨(en _).mpr (swap_valid v hab hn), (hf _ _ _).mpr ⟨by simp [t,hab],?_⟩⟩
    have strict {i j : P} (h : i < j) : r i < r j :=
      lt_of_le_of_ne (v.respects h.le) fun he => h.ne (v.injective he)
    rintro (⟨c,hc,he⟩|⟨c,hc,he⟩)
    · have hc' : c ≠ a := fun h => hab.asymm (h ▸ strict hc)
      simp [t,Equiv.swap_apply_of_ne_of_ne hc' hc.ne', (strict hc).not_ge] at he
    · have hc' : c ≠ b := fun h => hab.asymm (h ▸ strict hc)
      simp [t,Equiv.swap_apply_of_ne_of_ne hc.ne hc', (strict hc).not_ge] at he
  · intro r _ s _ he
    funext i
    simpa using congrFun he (t.symm i)

theorem exchange_identity (family : Set (P →o ℕ))
    (full : ∀ f, f ∈ family ↔ Set.range f = Set.Icc 1 (Nat.card P)) (a b : P) :
    {f ∈ family | f a < f b}.ncard + {f ∈ family | Blocked f b a}.ncard =
    {f ∈ family | f b < f a}.ncard + {f ∈ family | Blocked f a b}.ncard := by
  classical
  obtain ⟨E,nd,en,_,ev⟩ := enumerate_order_homs family full
  let bad (i j : P) (r : P → ℕ) := decide (Blocked r i j)
  let free (i j : P) (r : P → ℕ) := before i j r && !bad i j r
  have hf (i j : P) (r : P → ℕ) : free i j r = true ↔ r i < r j ∧ ¬Blocked r i j := by
    simp [free,bad,before]
  have same : E.countP (free a b) = E.countP (free b a) :=
    le_antisymm (exchange_exact E nd en free hf) (exchange_exact E nd en free hf)
  have split (i j : P) : {f ∈ family | f i < f j}.ncard =
      {f ∈ family | Blocked f i j}.ncard + E.countP (free i j) := by
    have hb := ev (bad i j)
    have he := ev (before i j)
    simp only [bad,decide_eq_true_eq] at hb
    simp only [before,decide_eq_true_eq] at he
    rw [← hb,← he]
    change E.countP (before i j) = E.countP (bad i j) + E.countP (free i j)
    have h := List.countP_eq_countP_filter_add E (before i j) (bad i j)
    rw [List.countP_filter,List.countP_filter] at h
    have h₁ : E.countP (fun r => before i j r && bad i j r) = E.countP (bad i j) := by
      apply List.countP_congr
      intro r hr
      by_cases hit : Blocked r i j
      · have v := (en r).mp hr
        have strict {p q : P} (hp : p < q) : r p < r q :=
          lt_of_le_of_ne (v.respects hp.le) fun e => hp.ne (v.injective e)
        have lt : r i < r j := by
          rcases hit with ⟨c,hc,hs⟩|⟨c,hc,hs⟩
          · exact lt_of_lt_of_le (strict hc) hs
          · exact lt_of_le_of_lt hs (strict hc)
        simp [before,lt]
      · simp [bad,hit]
    rw [h₁] at h
    exact h
  rw [split a b,split b a,same]
  omega

private theorem split_count (family : Set (P →o ℕ))
    (full : ∀ f, f ∈ family ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {a b : P} (ne : a ≠ b) :
    {f ∈ family | f a < f b}.ncard + {f ∈ family | f b < f a}.ncard = family.ncard := by
    have fin := ExactOrderRank.family_finite family full
    have dis : Disjoint {f ∈ family | f a < f b} {f ∈ family | f b < f a} := by
      exact Set.disjoint_left.mpr fun _ h₁ h₂ => h₁.2.asymm h₂.2
    have eq : {f ∈ family | f a < f b} ∪ {f ∈ family | f b < f a} = family := by
      ext f
      constructor
      · rintro (h₁|h₁) <;> exact h₁.1
      · intro hf
        have hn : f a ≠ f b := fun e => ne (ExactOrderRank.range_injective ((full f).mp hf) e)
        exact hn.lt_or_gt.imp (fun h => ⟨hf,h⟩) (fun h => ⟨hf,h⟩)
    rw [← Set.ncard_union_eq dis (fin.subset fun _ hf => hf.1) (fin.subset fun _ hf => hf.1),eq]

def Preferred (family : Set (P →o ℕ)) (z w : P) :=
  ¬ z ≤ w ∧ ¬ w ≤ z ∧ (∀ p, p < w → p < z) ∧
  2 * family.ncard < 3 * {f ∈ family | f z < f w}.ncard

def HasBalance (family : Set (P →o ℕ)) := ∃ a b : P, a ≠ b ∧
  ({f ∈ family | f a < f b}.ncard / family.ncard : ℚ) ∈ Set.Icc (1/3) (2/3)

private theorem preferred_of_twins (family : Set (P →o ℕ))
    (full : ∀ f, f ∈ family ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (positive : 0 < family.ncard) (no : ¬HasBalance family) {a b : P} (ne : a ≠ b)
    (same : ∀ p, p < a ↔ p < b) : Preferred family a b ∨ Preferred family b a := by
  have ab : ¬a ≤ b := fun h => lt_irrefl a ((same a).mpr (lt_of_le_of_ne h ne))
  have ba : ¬b ≤ a := fun h => lt_irrefl b ((same b).mp (lt_of_le_of_ne h ne.symm))
  by_cases h : 2 * family.ncard < 3 * {f ∈ family | f a < f b}.ncard
  · exact .inl ⟨ab,ba,fun p => (same p).mpr,h⟩
  · have low : 3 * {f ∈ family | f a < f b}.ncard < family.ncard := by
      exact lt_of_not_ge fun hh => no ⟨a,b,ne,(balance_counts_iff _ _ positive).mp ⟨hh,le_of_not_gt h⟩⟩
    have t := split_count family full ne
    exact .inr ⟨ba,ab,fun p => (same p).mp,by omega⟩

theorem order_family_positive (family : Set (P →o ℕ))
    (full : ∀ f, f ∈ family ↔ Set.range f = Set.Icc 1 (Nat.card P)) : 0 < family.ncard := by
  classical
  let _ : Fintype (LinearExtension P) := (inferInstance : Fintype P)
  let iso := (Fintype.orderIsoFinOfCardEq (LinearExtension P)
    (show Fintype.card (LinearExtension P) = Nat.card P by rw [Nat.card_eq_fintype_card]; rfl)).symm
  let r : P →o ℕ := ⟨fun a => (iso (toLinearExtension a)).val + 1,
    fun _ _ h => Nat.succ_le_succ (iso.monotone (toLinearExtension.monotone h))⟩
  refine (Set.ncard_pos (ExactOrderRank.family_finite family full)).mpr ⟨r,(full r).mpr ?_⟩
  ext k
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨Nat.succ_pos _,(iso (toLinearExtension a)).isLt⟩
  · intro hk
    obtain ⟨lo,hi⟩ := Set.mem_Icc.mp hk
    let j : Fin (Nat.card P) := ⟨k-1,by omega⟩
    refine ⟨iso.symm j,?_⟩
    change (iso (iso.symm j)).val + 1 = k
    rw [iso.apply_symm_apply]
    change k - 1 + 1 = k
    omega

end MinimumFrontier

namespace MinimumFrontier

open ExactOrderRank

variable {P : Type} [PartialOrder P] [Finite P]

def Ahead (F : Set (P →o ℕ)) (a b : P) :=
  2 * F.ncard < 3 * {f ∈ F | f a < f b}.ncard

omit [Finite P] in
theorem ahead_irrefl (F : Set (P →o ℕ)) (a : P) : ¬ Ahead F a a := by simp [Ahead]

omit [Finite P] in
private theorem ahead_trans {F : Set (P →o ℕ)} (fin : F.Finite) {a b c : P}
    (no : ¬HasBalance F) (pos : 0 < F.ncard) (ab : Ahead F a b) (bc : Ahead F b c) : Ahead F a c := by
  let A := {f ∈ F | f a < f b}
  let B := {f ∈ F | f b < f c}
  have hu : (A ∪ B).ncard ≤ F.ncard := Set.ncard_le_ncard (fun _ h => h.elim (·.1) (·.1)) fin
  have hi : (A ∩ B).ncard ≤ {f ∈ F | f a < f c}.ncard :=
    Set.ncard_le_ncard (fun _ h => ⟨h.1.1,lt_trans h.1.2 h.2.2⟩) (fin.subset fun _ h => h.1)
  have t := Set.ncard_union_add_ncard_inter A B (fin.subset fun _ h => h.1) (fin.subset fun _ h => h.1)
  change 2 * F.ncard < 3 * A.ncard at ab
  change 2 * F.ncard < 3 * B.ncard at bc
  have h : F.ncard < 3 * {f ∈ F | f a < f c}.ncard := by omega
  have ne : a ≠ c := by rintro rfl; simp at h
  exact lt_of_not_ge fun he => no ⟨a,c,ne,(balance_counts_iff _ _ pos).mp ⟨h.le,he⟩⟩

private theorem ahead_total (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (no : ¬ HasBalance F) {a b : P} (ne : a ≠ b) : Ahead F a b ∨ Ahead F b a := by
  classical
  let _ := Fintype.ofFinite P
  have pos := order_family_positive F full
  by_cases h : Ahead F a b
  · exact .inl h
  have lo : 3 * {f ∈ F | f a < f b}.ncard < F.ncard :=
    lt_of_not_ge fun he => no ⟨a,b,ne,(balance_counts_iff _ _ pos).mp ⟨he,le_of_not_gt h⟩⟩
  have t := split_count F full ne
  right
  unfold Ahead
  omega

private theorem ahead_strict (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {a b : P} (h : a < b) : Ahead F a b := by
  classical
  let _ := Fintype.ofFinite P
  have eq : {f ∈ F | f a < f b} = F := by
    ext f
    exact ⟨fun hf => hf.1, fun hf => ⟨hf,lt_of_le_of_ne (f.monotone h.le)
      (fun e => h.ne (ExactOrderRank.range_injective ((full f).mp hf) e))⟩⟩
  unfold Ahead
  rw [eq]
  have := order_family_positive F full
  omega

end MinimumFrontier

namespace MinimumFrontier

variable {P : Type} [PartialOrder P] [Finite P]

theorem terminal_pair (family : Set (P →o ℕ))
    (full : ∀ f, f ∈ family ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (no : ¬HasBalance family) {x w : P} (start : Preferred family x w) :
    ∃ z a b : P, x ≤ z ∧ Preferred family z w ∧ z ⋖ a ∧ z ⋖ b ∧ a ≠ b ∧ ¬w ≤ a ∧ ¬w ≤ b ∧
      ∀ c, z < c → ¬w ≤ c → 3 * {f ∈ family | f c < f w}.ncard < family.ncard := by
  classical
  let _ := Fintype.ofFinite P
  have positive := order_family_positive family full
  let H := {z | x ≤ z ∧ Preferred family z w}
  obtain ⟨z,hz⟩ := H.toFinite.exists_maximal ⟨x,le_rfl,start⟩
  have hw := hz.1.2
  have ne : z ≠ w := fun h => hw.1 (le_of_eq h)
  have gap : family.ncard + 3 * {f ∈ family | Blocked f w z}.ncard <
      3 * {f ∈ family | Blocked f z w}.ncard := by
    have t := split_count family full ne
    have e := exchange_identity family full z w
    have h := hw.2.2.2
    omega
  let S := {c : P | z < c ∧ ¬w ≤ c}
  have late (c : P) (hc : z < c) (wc : ¬w ≤ c) : 3 * {f ∈ family | f c < f w}.ncard < family.ncard := by
    have cw : ¬c ≤ w := fun h => hw.1 (hc.le.trans h)
    have hle : 3 * {f ∈ family | f c < f w}.ncard ≤ 2 * family.ncard := by
      by_contra! he
      have pref : Preferred family c w := ⟨cw,wc,fun p hp => (hw.2.2.1 p hp).trans hc,he⟩
      exact hc.not_ge (hz.2 ⟨hz.1.1.trans hc.le,pref⟩ hc.le)
    exact lt_of_not_ge fun h => no ⟨c,w,fun e => cw (le_of_eq e),(ExactOrderRank.balance_counts_iff _ _ positive).mp ⟨h,hle⟩⟩
  have escaping (a : P) (ha : a ∈ S ∨ a = w) : ∃ b ∈ S, ¬ a ≤ b := by
    by_contra! cover
    have hsub : {f ∈ family | Blocked f z w}.ncard ≤ {f ∈ family | f a < f w}.ncard := by
      refine Set.ncard_le_ncard ?_ ((ExactOrderRank.family_finite family full).subset fun _ hf => hf.1)
      rintro f ⟨hf,hit⟩
      have strict {i j : P} (h : i < j) : f i < f j :=
        lt_of_le_of_ne (f.monotone h.le) fun he => h.ne (ExactOrderRank.range_injective ((full f).mp hf) he)
      rcases hit with ⟨c,hc,hc'⟩|⟨p,hp,hp'⟩
      · have lt : f c < f w := lt_of_le_of_ne hc' (fun he => hw.1 (hc.le.trans
          (le_of_eq (ExactOrderRank.range_injective ((full f).mp hf) he))))
        exact ⟨hf,lt_of_le_of_lt (f.monotone (cover c ⟨hc,fun h => lt.not_ge (f.monotone h)⟩)) lt⟩
      · exact ((strict (hw.2.2.1 p hp)).not_ge hp').elim
    rcases ha with ha|rfl
    · have h := late a ha.1 ha.2
      omega
    · rw [show {f ∈ family | f a < f a}.ncard = 0 by simp] at hsub
      omega
  obtain ⟨c,hc,_⟩ := escaping w (.inr rfl)
  obtain ⟨a,ha⟩ := S.toFinite.exists_minimal ⟨c,hc⟩
  obtain ⟨d,hd,had⟩ := escaping a (.inl ha.1)
  let T := {b ∈ S | ¬a ≤ b}
  obtain ⟨b,hb⟩ := T.toFinite.exists_minimal ⟨d,hd,had⟩
  have ca : z ⋖ a := ⟨ha.1.1,fun i hzi hia => hia.not_ge (ha.2 ⟨hzi,fun h => ha.1.2 (h.trans hia.le)⟩ hia.le)⟩
  have cb : z ⋖ b := ⟨hb.1.1.1,fun i hzi hib => hib.not_ge (hb.2
    ⟨⟨hzi,fun h => hb.1.1.2 (h.trans hib.le)⟩,fun h => hb.1.2 (h.trans hib.le)⟩ hib.le)⟩
  exact ⟨z,a,b,hz.1.1,hw,ca,cb,fun he => hb.1.2 (le_of_eq he),ha.1.2,hb.1.1.2,late⟩

end MinimumFrontier

namespace FiniteOrderCorrelation

variable {P : Type} [PartialOrder P] [Fintype P]

omit [PartialOrder P] [Fintype P] in
private theorem rebase_after {m : ℕ} (w a : P) (r : P → Fin (m + 1)) :
    m < ((rebase m w r) (some a)).val ↔ r w < r a := by
  change m < (r a).val + (m - (r w).val) ↔ (r w).val < (r a).val
  have := (r w).isLt
  omega

def afterChecks (w z : P) (L : List P) : List (P × P) := (z,w) :: L.map (fun a => (w,a))

theorem after_time_counts (m : ℕ) (w z a : P) (L : List P) :
    timeCount m (fun r => r z < r w ∧ r w < r a) *
    timeCount m (fun r => r z < r w ∧ ∀ b ∈ L, r w < r b) ≤
    timeCount m (fun r => r z < r w ∧ r w < r a ∧ ∀ b ∈ L, r w < r b) * timeCount m (fun r => r z < r w) := by
  classical
  let Z (f : Grid m P) := (f (some z)).val < m
  let A (f : Grid m P) := m < (f (some a)).val
  let B (f : Grid m P) := ∀ b ∈ L, m < (f (some b)).val
  have hB (r : P → Fin (m + 1)) : B (rebase m w r) ↔ ∀ b ∈ L, r w < r b := by
    simp only [B,rebase_after]
  let S := (feasibleFinset m w).filter Z
  have hm : ∀ ⦃f g⦄, f ∈ S → g ∈ S → f ⊓ g ∈ S := by
    intro f g hf hg
    obtain ⟨hf,hz⟩ := Finset.mem_filter.mp hf
    obtain ⟨hg,_⟩ := Finset.mem_filter.mp hg
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      feasible_inf (Finset.mem_filter.mp hf).2 (Finset.mem_filter.mp hg).2⟩,?_⟩
    exact lt_of_le_of_lt ((show f ⊓ g ≤ f from inf_le_left) (some z)) hz
  have hj : ∀ ⦃f g⦄, f ∈ S → g ∈ S → f ⊔ g ∈ S := by
    intro f g hf hg
    obtain ⟨hf,hz⟩ := Finset.mem_filter.mp hf
    obtain ⟨hg,ht⟩ := Finset.mem_filter.mp hg
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      feasible_sup (Finset.mem_filter.mp hf).2 (Finset.mem_filter.mp hg).2⟩,?_⟩
    unfold Z
    rw [val_sup]
    exact max_lt hz ht
  rw [timeCount_eq _ (fun f => Z f ∧ A f) (fun r => and_congr (rebase_before w z r) (rebase_after w a r)),
    timeCount_eq _ (fun f => Z f ∧ B f) (fun r => and_congr (rebase_before w z r) (hB r)),
    timeCount_eq _ (fun f => Z f ∧ A f ∧ B f) (fun r => and_congr (rebase_before w z r)
      (and_congr (rebase_after w a r) (hB r))),timeCount_eq _ Z (rebase_before w z)]
  have h := lower_event_counts (α := (Grid m P)ᵒᵈ) S hj hm A B
    (fun _ _ h ha => lt_of_lt_of_le ha (h (some a)))
    (fun _ _ h hb b hbl => lt_of_lt_of_le (hb b hbl) (h (some b)))
  simpa only [S,Finset.filter_filter] using (show ((S.filter A).card * (S.filter B).card ≤ (S.filter (fun f => A f ∧ B f)).card * S.card) from h)

private theorem timeSet_after (m : ℕ) (w z a : P) (L : List P) (hm : 0 < m) :
    (timeSet m (afterChecks w z [a])).card * (timeSet m (afterChecks w z L)).card ≤
      (timeSet m (afterChecks w z (a :: L))).card * (timeSet m [(z, w)]).card := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  classical
  simpa [timeSet, timeCount, Comparisons,afterChecks] using after_time_counts k w z a L

theorem after_rank_counts (w z a : P) (L : List P) :
    (injectiveTimes (Fintype.card P) (afterChecks w z [a])).card *
      (injectiveTimes (Fintype.card P) (afterChecks w z L)).card ≤
    (injectiveTimes (Fintype.card P) (afterChecks w z (a :: L))).card *
      (injectiveTimes (Fintype.card P) [(z, w)]).card := by
  let n := Fintype.card P
  let A := (injectiveTimes n (afterChecks w z [a])).card
  let B := (injectiveTimes n (afterChecks w z L)).card
  let C := (injectiveTimes n (afterChecks w z (a :: L))).card
  let D := (injectiveTimes n [(z, w)]).card
  let F := n ^ 2 * (n + 1) ^ (n - 1) * n.factorial
  let k := F * (C + D + 1) + 1
  let m := n + k
  let R := (collisions m P).card
  let K := m.choose n
  have hn : 0 < n := @Fintype.card_pos _ _ ⟨w⟩
  have hk : 0 < k := by dsimp only [k]; omega
  have hm : 0 < m := by dsimp only [m]; omega
  have hK : 0 < K := Nat.choose_pos (by dsimp only [m]; omega)
  have hR : k * R ≤ F * K :=
    (Nat.mul_le_mul_left k (collision_bound m (P := P))).trans (tie_error_growth n k hn hk)
  have hsmall : (C + D + 1) * R < K := by
    by_contra! hb
    have he := Nat.mul_le_mul_left F hb
    have hRpos : 0 < R := by
      by_contra! hnR
      have hzero : R = 0 := by omega
      simp [hzero] at hb
      omega
    change (F * (C + D + 1) + 1) * R ≤ F * K at hR
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at hR
    omega
  have factor (checks : List (P × P)) :
      (injectiveTimes n checks).card * K ≤ (timeSet m checks).card ∧
      (timeSet m checks).card ≤ (injectiveTimes n checks).card * K + R := by
    have ht := timeSet_between m checks
    rwa [injectiveTimes_factor] at ht
  apply count_product_of_small_error A B C D K R hK hsmall
  exact (Nat.mul_le_mul (factor (afterChecks w z [a])).1 (factor (afterChecks w z L)).1).trans
    ((timeSet_after m w z a L hm).trans
      (Nat.mul_le_mul (factor (afterChecks w z (a :: L))).2 (factor [(z, w)]).2))

theorem after_order_counts (w z a : P) (L : List P) :
    (oneBasedOrders (afterChecks w z [a])).ncard * (oneBasedOrders (afterChecks w z L)).ncard ≤
      (oneBasedOrders (afterChecks w z (a :: L))).ncard * (oneBasedOrders [(z, w)]).ncard := by
  simpa only [oneBasedOrders_ncard] using after_rank_counts w z a L

end FiniteOrderCorrelation

namespace MinimumFrontier

open FiniteOrderCorrelation

variable {P : Type} [PartialOrder P] [Finite P]

noncomputable def quiet (F : Set (P →o ℕ)) (z w : P) (L : List P) :=
  {f ∈ F | f z < f w ∧ ∀ a ∈ L, f w < f a}.ncard

private theorem quiet_step (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P)) (z w a : P) (L : List P) :
    quiet F z w [a] * quiet F z w L ≤ quiet F z w (a :: L) * {f ∈ F | f z < f w}.ncard := by
  classical
  let _ := Fintype.ofFinite P
  have h (K : List P) : (oneBasedOrders (afterChecks w z K)).ncard = quiet F z w K := by
    unfold quiet
    congr 1
    ext f
    simp [oneBasedOrders,afterChecks,full,Nat.card_eq_fintype_card]
  have u : (oneBasedOrders [(z,w)]).ncard = {f ∈ F | f z < f w}.ncard := by
    congr 1
    ext f
    simp [oneBasedOrders,full,Nat.card_eq_fintype_card]
  have hc := after_order_counts w z a L
  rwa [h,h,h,u] at hc

private theorem quiet_single (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {z w a : P} (ha : z < a) (wa : ¬w ≤ a) :
    quiet F z w [a] + {f ∈ F | f a < f w}.ncard = {f ∈ F | f z < f w}.ncard := by
  let A := {f ∈ F | f z < f w ∧ ∀ t ∈ [a], f w < f t}
  let B := {f ∈ F | f a < f w}
  have dis : Disjoint A B := Set.disjoint_left.mpr (fun _ h k => (h.2.2 a (by simp)).asymm k.2)
  have eq : A ∪ B = {f ∈ F | f z < f w} := by
    ext f
    constructor
    · rintro (h|h)
      · exact ⟨h.1,h.2.1⟩
      · exact ⟨h.1,lt_of_le_of_lt (f.monotone ha.le) h.2⟩
    · rintro ⟨hf,he⟩
      have ne : f w ≠ f a := fun e => wa (le_of_eq (ExactOrderRank.range_injective ((full f).mp hf) e))
      rcases ne.lt_or_gt with h|h
      · exact .inl ⟨hf,he,by simpa using h⟩
      · exact .inr ⟨hf,h⟩
  have fin := ExactOrderRank.family_finite F full
  rw [← eq, Set.ncard_union_eq dis (fin.subset fun _ h => h.1) (fin.subset fun _ h => h.1)]
  rfl

private theorem quiet_power (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {z w : P} (pref : Preferred F z w) (L : List P) (c d : ℕ)
    (bound : ∀ a ∈ L, d * {f ∈ F | f z < f w}.ncard ≤ c * quiet F z w [a]) :
    d ^ L.length * {f ∈ F | f z < f w}.ncard ≤ c ^ L.length * quiet F z w L := by
  let R := {f ∈ F | f z < f w}.ncard
  have hr : 0 < R := by have h := pref.2.2.2; unfold R; omega
  induction L with
  | nil => simp [quiet]
  | cons a L ih =>
    have hi := ih (fun b hb => bound b (List.mem_cons_of_mem a hb))
    have h := bound a (by simp)
    have e := quiet_step F full z w a L
    rw [List.length_cons,pow_succ,pow_succ]
    apply Nat.le_of_mul_le_mul_left _ hr
    calc
      _ = (d*R) * (d^L.length * R) := by unfold R; ac_rfl
      _ ≤ (c * quiet F z w [a]) * (c^L.length * quiet F z w L) := Nat.mul_le_mul h hi
      _ = (c^L.length*c) * (quiet F z w [a] * quiet F z w L) := by ac_rfl
      _ ≤ (c^L.length*c) * (quiet F z w (a::L)*R) := Nat.mul_le_mul_left _ e
      _ = _ := by ac_rfl

private theorem quiet_split (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {z w : P} (pref : Preferred F z w) (L : List P)
    (above : ∀ a ∈ L, z < a)
    (cov : ∀ t, z < t → ¬w ≤ t → ∃ a ∈ L, a ≤ t) :
    quiet F z w L + {f ∈ F | Blocked f z w}.ncard = {f ∈ F | f z < f w}.ncard := by
  let A := {f ∈ F | f z < f w ∧ ∀ a ∈ L, f w < f a}
  let B := {f ∈ F | Blocked f z w}
  have strict {f : P →o ℕ} (hf : f ∈ F) {i j : P} (h : i < j) : f i < f j :=
    lt_of_le_of_ne (f.monotone h.le) fun he => h.ne (ExactOrderRank.range_injective ((full f).mp hf) he)
  have dis : Disjoint A B := by
    apply Set.disjoint_left.mpr
    rintro f ⟨hf,_,ha⟩ ⟨_,(⟨t,ht,he⟩|⟨p,hp,he⟩)⟩
    · have ne : f t ≠ f w := fun e => pref.1 (ht.le.trans (le_of_eq (ExactOrderRank.range_injective ((full f).mp hf) e)))
      obtain ⟨a,hm,hat⟩ := cov t ht (fun h => (lt_of_le_of_ne he ne).not_ge (f.monotone h))
      exact (ha a hm).not_ge ((f.monotone hat).trans he)
    · exact (strict hf (pref.2.2.1 p hp)).not_ge he
  have eq : A ∪ B = {f ∈ F | f z < f w} := by
    ext f
    constructor
    · rintro (h|⟨hf,(⟨t,ht,he⟩|⟨p,hp,he⟩)⟩)
      · exact ⟨h.1,h.2.1⟩
      · exact ⟨hf,lt_of_lt_of_le (strict hf ht) he⟩
      · exact ⟨hf,lt_of_le_of_lt he (strict hf hp)⟩
    · rintro ⟨hf,hzw⟩
      by_cases h : ∀ a ∈ L, f w < f a
      · exact .inl ⟨hf,hzw,h⟩
      push Not at h
      obtain ⟨a,ha,he⟩ := h
      exact .inr ⟨hf,.inl ⟨a,above a ha,he⟩⟩
  have fin := ExactOrderRank.family_finite F full
  rw [← eq, Set.ncard_union_eq dis (fin.subset fun _ h => h.1) (fin.subset fun _ h => h.1)]
  rfl

end MinimumFrontier

namespace LaterMinimumChain

variable {P : Type}

theorem kept_tail {le : P → P → Prop} {n : ℕ} {w : P}
    (E : List (P → ℕ)) (nd : E.Nodup)
    (en : ∀ r, r ∈ E ↔ IsRankExtension le n r)
    (mw : ∀ x, le x w → x = w) (L : List P) (t h : ℕ) (th : t ≤ h)
    (bound : ∀ r ∈ E, (!exitsBefore w L r) = true → r w ≤ h) :
    let K := E.filter (fun r => !exitsBefore w L r)
    h * K.countP (fun r => decide (t < r w)) ≤ (h-t) * K.length := by
  let K := E.filter (fun r => !exitsBefore w L r)
  let C (i : ℕ) := K.countP (fun r => decide (r w ≤ i))
  let m := K.countP (atRank w (t+1))
  have left (i : ℕ) (hi : i ≤ t) : i*m ≤ C i := by
    induction i with
    | zero => simp
    | succ i ih =>
      change _ ≤ K.countP (fun r => decide (r w ≤ i+1))
      rw [Nat.succ_mul,count_up_to_succ]
      exact Nat.add_le_add (ih (by omega)) (no_exit_rank_count_mono E nd en mw L (by omega) (by omega))
  have right (j : ℕ) : C (t+j) ≤ C t + j*m := by
    induction j with
    | zero => simp
    | succ j ih =>
      change K.countP (fun r => decide (r w ≤ (t+j)+1)) ≤ _
      rw [count_up_to_succ,Nat.succ_mul,← Nat.add_assoc]
      exact Nat.add_le_add ih (no_exit_rank_count_mono E nd en mw L (by omega) (by omega))
  have top : C h = K.length := by
    unfold C
    apply List.countP_eq_length.mpr
    intro r hr
    obtain ⟨hr,ok⟩ := List.mem_filter.mp hr
    exact decide_eq_true (bound r hr ok)
  have spl : K.length = C t + K.countP (fun r => decide (t < r w)) := by
    simpa [C] using List.length_eq_countP_add_countP (l := K) (p := fun r => decide (r w ≤ t))
  have up := right (h-t)
  rw [Nat.add_sub_of_le th,top] at up
  have a := left t le_rfl
  have b : K.countP (fun r => decide (t < r w)) ≤ (h-t)*m := by omega
  have c := Nat.mul_le_mul_left t b
  have d := Nat.mul_le_mul_left (h-t) a
  change h * K.countP (fun r => decide (t < r w)) ≤ (h-t)*K.length
  rw [spl]
  nlinarith only [c,d,Nat.sub_add_cancel th,congrArg (fun i => i * K.countP (fun r => decide (t < r w))) (Nat.sub_add_cancel th)]

end LaterMinimumChain

namespace MinimumFrontier

open LaterMinimumChain

variable {P : Type} [PartialOrder P]

theorem quiet_tail_pair {n : ℕ} {z w : P} (E : List (P → ℕ)) (nd : E.Nodup)
    (en : ∀ r, r ∈ E ↔ IsRankExtension (· ≤ ·) n r)
    (mw : ∀ x, x ≤ w → x = w) (zw : ¬z ≤ w)
    (D L : List P) (dn : D.Nodup) (below : ∀ p ∈ D, p < z)
    (hit : ∀ x, z < x → ¬w ≤ x → ∃ a ∈ L, a ≤ x) :
    let K := E.filter (fun r => !exitsBefore w L r)
    2 * K.countP (before z w) ≤ K.countP (fun r => decide (D.length < r w)) := by
  classical
  let K := E.filter (fun r => !exitsBefore w L r)
  have kn : K.Nodup := (List.filter_sublist (p := fun r => !exitsBefore w L r)).nodup nd
  let tail (r : P → ℕ) := decide (D.length < r w)
  let other (r : P → ℕ) := tail r && !before z w r
  have low (r : P → ℕ) (hr : r ∈ K) : D.length < r z := by
    have v := (en r).mp (List.mem_filter.mp hr).1
    let times := D.map (fun p => r p - 1)
    have nt : times.Nodup := nodup_map_of_injOn _ dn fun i _ j _ e =>
      v.injective (by have hi := (v.bounds i).1; have hj := (v.bounds j).1; omega)
    have sub : times ⊆ List.range (r z - 1) := by
      intro k hk
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hk
      have h := below p hp
      have lt := lt_of_le_of_ne (v.respects h.le) (fun e => h.ne (v.injective e))
      exact List.mem_range.mpr (by have := (v.bounds p).1; omega)
    have hh := nt.length_le_of_subset sub
    simp [times] at hh
    have := (v.bounds z).1
    omega
  let s := Equiv.swap z w
  have inj : K.countP (before z w) ≤ K.countP other := by
    apply countP_le_of_injection K kn _ _ (fun r => r ∘ s)
    · intro r hr
      obtain ⟨hk,hb⟩ := List.mem_filter.mp hr
      have hz := low r hk
      obtain ⟨hr,ok⟩ := List.mem_filter.mp hk
      have v := (en r).mp hr
      have lt : r z < r w := by simpa [before] using hb
      have safe (a : P) (ha : a ∈ L) : r w ≤ r a := by
        by_contra! h
        have fail : exitsBefore w L r = true := List.any_eq_true.mpr ⟨a,ha,by simpa [before] using h⟩
        simp [fail] at ok
      have free : ¬Blocked r z w := by
        rintro (⟨p,hp,e⟩|⟨p,hp,_⟩)
        · have pw : p ≠ w := fun h => zw (hp.le.trans h.le)
          have hlt := lt_of_le_of_ne e (fun he => pw (v.injective he))
          obtain ⟨a,ha,ap⟩ := hit p hp (fun h => hlt.not_ge (v.respects h))
          exact hlt.not_ge ((safe a ha).trans (v.respects ap))
        · exact hp.ne (mw p hp.le)
      refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨(en _).mpr (swap_valid v lt free),?_⟩,?_⟩
      · by_contra! fail
        have hbad : exitsBefore w L (r ∘ s) = true := by simpa using fail
        obtain ⟨a,ha,he⟩ := List.any_eq_true.mp hbad
        have h := safe a ha
        have az : a ≠ z := fun e => lt.not_ge (e ▸ h)
        by_cases aw : a = w
        · simp [aw,before] at he
        · simp [before,s,Equiv.swap_apply_of_ne_of_ne az aw] at he
          omega
      · simp [other,tail,before,s,hz,lt.le]
    · intro r _ q _ e
      funext i
      simpa using congrFun e (s.symm i)
  have pair := countP_add_le_ambient K (before z w) other tail
    (fun r hr hb => decide_eq_true ((low r hr).trans (by simpa [before] using hb)))
    (fun _ _ h => (Bool.and_eq_true _ _ |>.mp h).1)
  have dis : K.countP (fun r => before z w r && other r) = 0 := by
    have e : (fun r => before z w r && other r) = fun _ => false := by
      funext r
      cases h : before z w r <;> simp [other,h]
    rw [e]; simp
  change 2 * K.countP (before z w) ≤ K.countP tail
  omega

variable [Finite P]

private theorem tail_arithmetic {h t g k r n : ℕ} (th : t ≤ h)
    (pair : h*(2*g) ≤ (h-t)*k) (union : k+r ≤ n+g) :
    (h+t)*g ≤ (h-t)*(n-r) := by
  have e := Nat.sub_add_cancel th
  have e1 := congrArg (fun j => j*g) e
  have u := Nat.mul_le_mul_left (h-t) union
  have v := Nat.mul_le_mul_left (h-t) (show n ≤ n-r+r by omega)
  nlinarith only [pair,u,v,e1]

theorem restricted_comparison (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {z w : P} (mw : ∀ x, x ≤ w → x = w) (zw : ¬z ≤ w)
    (S : Set P) (L : List P) (sub : Set.Iio z ⊆ S) (away : ∀ a ∈ L, w ≠ a)
    (cover : ∀ x, ¬w ≤ x → x ∈ S ∨ ∃ a ∈ L, a ≤ x)
    (hit : ∀ x, z < x → ¬w ≤ x → ∃ a ∈ L, a ≤ x) :
    let h := S.ncard + 1
    let t := (Set.Iio z).ncard
    (h+t) * quiet F z w L ≤ (h-t)*(F.ncard - {f ∈ F | f z < f w}.ncard) := by
  classical
  obtain ⟨E,nd,en,len,ev⟩ := ExactOrderRank.enumerate_order_homs F full
  let D := (Set.Iio z).toFinite.toFinset.toList
  let C := S.toFinite.toFinset.toList
  have dl : D.length = (Set.Iio z).ncard := by simp [D,Set.ncard_eq_toFinset_card _ (Set.Iio z).toFinite]
  have cl : C.length = S.ncard := by simp [C,Set.ncard_eq_toFinset_card _ S.toFinite]
  have dn : D.Nodup := Finset.nodup_toList _
  have cn : C.Nodup := Finset.nodup_toList _
  have below (p : P) (hp : p ∈ D) : p < z := by simpa [D] using hp
  have cv (p : P) (hp : ¬w ≤ p) : p ∈ C ∨ ∃ a ∈ L, a ≤ p := by simpa [C] using cover p hp
  let keep (r : P → ℕ) := !exitsBefore w L r
  let K := E.filter keep
  have bound (r : P → ℕ) (hr : r ∈ E) (ok : keep r = true) : r w ≤ S.ncard + 1 := by
    have e := no_exit_before_cut_score ((en r).mp hr) C L cn cv ok
    have l := List.countP_le_length (l := C) (p := fun x => before x w r)
    omega
  have th : D.length ≤ S.ncard + 1 := by rw [dl]; exact (Set.ncard_le_ncard sub).trans (Nat.le_succ _)
  have tt := kept_tail E nd en mw L _ _ th bound
  have inj := quiet_tail_pair E nd en mw zw D L dn below hit
  have pair : (S.ncard+1)*(2*K.countP (before z w)) ≤ (S.ncard+1-D.length)*K.length :=
    (Nat.mul_le_mul_left _ inj).trans tt
  have union : K.length + E.countP (before z w) ≤ E.length + K.countP (before z w) := by
    have amb := countP_add_le_ambient E keep (before z w) (fun _ => true)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    simpa [K,List.countP_filter,← List.countP_eq_length_filter,Bool.and_comm] using amb
  have q : K.countP (before z w) = quiet F z w L := by
    unfold K
    rw [List.countP_filter,ev]
    unfold quiet
    congr 1
    ext f
    simp only [Set.mem_ofPred_eq]
    refine and_congr_right fun hf => ?_
    have ne (a : P) (ha : a ∈ L) : f w ≠ f a :=
      fun e => away a ha (ExactOrderRank.range_injective ((full f).mp hf) e)
    simp [keep,exitsBefore,before]
    grind
  have rr := ev (before z w)
  simp only [before,decide_eq_true_eq] at rr
  have result := tail_arithmetic th pair union
  change E.countP (before z w) = _ at rr
  rw [dl,q,rr,len] at result
  exact result

theorem delayed_cut_bound (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {z w : P} (mw : ∀ x, x ≤ w → x = w) (pref : Preferred F z w)
    (S : Set P) (L : List P) (sub : Set.Iio z ⊆ S)
    (late : ∀ a ∈ L, w ≠ a ∧ 3 * {f ∈ F | f a < f w}.ncard < F.ncard)
    (cover : ∀ x, ¬w ≤ x → x ∈ S ∨ ∃ a ∈ L, a ≤ x)
    (hit : ∀ x, z < x → ¬w ≤ x → ∃ a ∈ L, a ≤ x) :
    let h := S.ncard + 1
    let t := (Set.Iio z).ncard
    2*(h+t) < 2^L.length * (h-t) := by
  classical
  let R := {f ∈ F | f z < f w}.ncard
  let N := F.ncard
  let h := S.ncard+1
  let t := (Set.Iio z).ncard
  have hr : 2*N < 3*R := pref.2.2.2
  have aux (a : P) (ha : a ∈ L) : 1*R ≤ 2*quiet F z w [a] := by
    let A := {f ∈ F | f z < f w ∧ ∀ b ∈ [a], f w < f b}
    let B := {f ∈ F | f a < f w}
    have ss : {f ∈ F | f z < f w} ⊆ A ∪ B := by
      rintro f ⟨hf,he⟩
      have e : f w ≠ f a := fun eq => (late a ha).1 (ExactOrderRank.range_injective ((full f).mp hf) eq)
      rcases e.lt_or_gt with lt|lt
      · exact .inl ⟨hf,he,by simpa using lt⟩
      · exact .inr ⟨hf,lt⟩
    have fin := ExactOrderRank.family_finite F full
    have le : R ≤ A.ncard + B.ncard := (Set.ncard_le_ncard ss
      (fin.subset (fun _ hf => hf.elim (fun h => h.1) (fun h => h.1)))).trans (Set.ncard_union_le _ _)
    have b : 3*B.ncard < N := (late a ha).2
    change 1*R ≤ 2*A.ncard
    omega
  have prod : R ≤ 2^L.length * quiet F z w L := by
    simpa only [one_pow,one_mul] using quiet_power F full pref L 2 1 aux
  have rc : (h+t) * quiet F z w L ≤ (h-t) * (N-R) :=
    restricted_comparison F full mw pref.1 S L sub (fun a ha => (late a ha).1) cover hit
  have cap : (h+t)*R ≤ (2^L.length * (h-t)) * (N-R) := by
    calc
      _ ≤ (h+t) * (2^L.length * quiet F z w L) := Nat.mul_le_mul_left _ prod
      _ = 2^L.length * ((h+t) * quiet F z w L) := by ac_rfl
      _ ≤ 2^L.length * ((h-t)*(N-R)) := Nat.mul_le_mul_left _ rc
      _ = _ := by ac_rfl
  have pos : 0 < h+t := by unfold h; omega
  have gap : 2*(N-R) < R := by omega
  change 2*(h+t) < 2^L.length * (h-t)
  by_contra! le
  have e := Nat.mul_le_mul_right (N-R) le
  have u := Nat.mul_lt_mul_of_pos_left gap pos
  nlinarith only [cap,e,u]

theorem binary_delay (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {z w : P} (mw : ∀ x, x ≤ w → x = w) (pref : Preferred F z w)
    (S : Set P) (L : List P) (size : L.length ≤ 2) (sub : Set.Iio z ⊆ S)
    (top : ∀ x ∈ S, ¬ z < x)
    (late : ∀ a ∈ L, w ≠ a ∧ 3 * {f ∈ F | f a < f w}.ncard < F.ncard)
    (cover : ∀ x, ¬w ≤ x → x ∈ S ∨ ∃ a ∈ L, a ≤ x) :
    3 * (Set.Iio z).ncard ≤ S.ncard := by
  have h := delayed_cut_bound F full mw pref S L sub late cover
    (fun x hx hw => (cover x hw).resolve_left (fun he => top x he hx))
  have p : 2^L.length ≤ 4 := Nat.pow_le_pow_right (by decide : 0 < 2) size
  have q := Nat.mul_le_mul_right (S.ncard+1-(Set.Iio z).ncard) p
  dsimp only at h
  omega

theorem principal_delay (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {z w : P} (mw : ∀ x, x ≤ w → x = w) (pref : Preferred F z w)
    (L : List P) (late : ∀ a ∈ L, w ≠ a ∧ 3 * {f ∈ F | f a < f w}.ncard < F.ncard)
    (cover : ∀ x, ¬w ≤ x → x ≤ z ∨ ∃ a ∈ L, a ≤ x) :
    2 * (Set.Iic z).ncard < 2^L.length := by
  have h := delayed_cut_bound F full mw pref (Set.Iic z) L (fun _ hp => le_of_lt hp) late cover
    (fun x hx hw => (cover x hw).resolve_left hx.not_ge)
  have e : Set.Iic z = insert z (Set.Iio z) := by
    ext x
    simp only [Set.mem_Iic,Set.mem_insert_iff,Set.mem_Iio]
    exact le_iff_eq_or_lt
  have eq : (Set.Iic z).ncard = (Set.Iio z).ncard+1 := by
    rw [e,Set.ncard_insert_of_notMem (by simp)]
  dsimp only at h
  rw [show (Set.Iic z).ncard + 1 - (Set.Iio z).ncard = 2 by omega] at h
  omega

theorem two_anchor_delay (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {x y z w : P} (mw : ∀ a, a ≤ w → a = w) (py : Preferred F y w) (pz : Preferred F z w)
    (xy : x < y) (xz : x < z) (yz : ¬y ≤ z) (zy : ¬z ≤ y)
    (L : List P) (size : L.length ≤ 2)
    (late : ∀ a ∈ L, w ≠ a ∧ 3 * {f ∈ F | f a < f w}.ncard < F.ncard)
    (cover : ∀ a, ¬w ≤ a → (a ≤ y ∨ a ≤ z) ∨ ∃ b ∈ L, b ≤ a) :
    Set.Iio y = {x} ∧ Set.Iio z = {x} := by
  let S := Set.Iic y ∪ Set.Iic z
  have dy := binary_delay F full mw py S L size (fun _ h => .inl (le_of_lt h))
    (fun _ h e => h.elim (fun a => e.not_ge a) (fun a => yz (e.le.trans a))) late cover
  have dz := binary_delay F full mw pz S L size (fun _ h => .inr (le_of_lt h))
    (fun _ h e => h.elim (fun a => zy (e.le.trans a)) (fun a => e.not_ge a)) late cover
  have upper (a : P) : (Set.Iic a).ncard ≤ (Set.Iio a).ncard+1 := by
    have s : Set.Iic a ⊆ insert a (Set.Iio a) := fun _ h => (Set.mem_Iic.mp h).eq_or_lt
    exact (Set.ncard_le_ncard s).trans (Set.ncard_insert_le _ _)
  have positive (T : Set P) (v : T.Nonempty) : 1 ≤ T.ncard := by
    obtain ⟨a,ha⟩ := v
    simpa using (Set.ncard_le_ncard (show ({a} : Set P) ⊆ T from Set.singleton_subset_iff.mpr ha))
  have common : 1 ≤ (Set.Iic y ∩ Set.Iic z).ncard := positive _ ⟨x,xy.le,xz.le⟩
  have cnt : S.ncard + (Set.Iic y ∩ Set.Iic z).ncard = (Set.Iic y).ncard + (Set.Iic z).ncard :=
    Set.ncard_union_add_ncard_inter _ _
  have uy := upper y
  have uz := upper z
  have ey : 0 < (Set.Iio y).ncard := positive _ ⟨x,xy⟩
  have ez : 0 < (Set.Iio z).ncard := positive _ ⟨x,xz⟩
  have one {a : P} (ha : x < a) (hc : (Set.Iio a).ncard = 1) : Set.Iio a = {x} := by
    obtain ⟨u,hu⟩ := Set.ncard_eq_one.mp hc
    have h : x ∈ Set.Iio a := ha
    rw [hu] at h ⊢
    rw [Set.mem_singleton_iff.mp h]
  exact ⟨one xy (by omega),one xz (by omega)⟩

def Narrow (w : P) : Prop := ∀ A : Set P, (∀ a ∈ A, ¬w ≤ a) →
  (∀ a ∈ A, ∀ b ∈ A, a ≤ b → a = b) → A.ncard ≤ 2

private theorem late_boundary (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (no : ¬HasBalance F) {w : P} (mw : ∀ p, ¬p < w) (narrow : Narrow w) :
    ∃ L : List P, L.length ≤ 2 ∧
      (∀ a ∈ L, w ≠ a ∧ 3 * {f ∈ F | f a < f w}.ncard < F.ncard) ∧
      ∀ a, ¬w ≤ a → Preferred F a w ∨ ∃ b ∈ L, b ≤ a := by
  classical
  let _ := Fintype.ofFinite P
  let T := {a : P | ¬w ≤ a ∧ ¬Preferred F a w}
  let B := {a : P | Minimal (· ∈ T) a}
  let L := B.toFinite.toFinset.toList
  have eq : L.length = B.ncard := by simp [L,Set.ncard_eq_toFinset_card _ B.toFinite]
  have mem (a : P) : a ∈ L ↔ Minimal (· ∈ T) a := by simp [L,B]
  refine ⟨L,eq.le.trans (narrow B (fun _ h => h.1.1)
    (fun _ ha _ hb e => le_antisymm e (hb.2 ha.1 e))),?_,?_⟩
  · intro a ha
    obtain ⟨wa,np⟩ := ((mem a).mp ha).1
    have ne : w ≠ a := fun e => wa e.le
    refine ⟨ne,?_⟩
    rcases ahead_total F full no ne with h|h
    · have s := split_count F full ne
      unfold Ahead at h
      omega
    · have aw : ¬a ≤ w := fun e => mw a (lt_of_le_of_ne e ne.symm)
      exact (np ⟨aw,wa,fun p hp => (mw p hp).elim,h⟩).elim
  · intro a ha
    by_cases h : Preferred F a w
    · exact .inl h
    obtain ⟨b,hb⟩ := ({b ∈ T | b ≤ a}).toFinite.exists_minimal ⟨a,⟨ha,h⟩,le_rfl⟩
    exact .inr ⟨b,(mem b).mpr ⟨hb.1.1,fun c hc cb => hb.2 ⟨hc,cb.trans hb.1.2⟩ cb⟩,hb.1.2⟩

theorem narrow_fork (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (no : ¬HasBalance F) {x w : P} (start : Preferred F x w)
    (mw : ∀ p, ¬p < w) (least : ∀ a, ¬w ≤ a → x ≤ a) (narrow : Narrow w) :
    ∃ a b : P, x ⋖ a ∧ x ⋖ b ∧ a ≠ b ∧ ¬w ≤ a ∧ ¬w ≤ b := by
  classical
  let _ := Fintype.ofFinite P
  have wm (a : P) (h : a ≤ w) := h.eq_or_lt.resolve_right (mw a)
  obtain ⟨L,ll,late,bound⟩ := late_boundary F full no mw narrow
  let S := {a : P | Preferred F a w}
  let A := {a : P | Maximal (· ∈ S) a}
  have up (a : P) (ha : a ∈ S) : ∃ b ∈ A, a ≤ b := by
    obtain ⟨b,hb⟩ := ({b ∈ S | a ≤ b}).toFinite.exists_maximal ⟨a,ha,le_rfl⟩
    exact ⟨b,⟨hb.1.1,fun c hc bc => hb.2 ⟨hc,hb.1.2.trans bc⟩ bc⟩,hb.1.2⟩
  have small : A.ncard ≤ 2 := narrow A (fun _ h => h.1.2.1)
    (fun _ h _ k e => le_antisymm e (h.2 k.1 e))
  rcases Nat.eq_or_lt_of_le small with eq|sm
  · obtain ⟨y,z,ne,eqA⟩ := Set.ncard_eq_two.mp eq
    have my : y ∈ A := by rw [eqA]; simp
    have mz : z ∈ A := by rw [eqA]; simp
    have yz : ¬y ≤ z := fun e => ne (le_antisymm e (my.2 mz.1 e))
    have zy : ¬z ≤ y := fun e => ne (le_antisymm (mz.2 my.1 e) e)
    have xy := least y my.1.2.1
    have xz := least z mz.1.2.1
    have ly : x < y := lt_of_le_of_ne xy (fun e => yz (e.ge.trans xz))
    have lz : x < z := lt_of_le_of_ne xz (fun e => zy (e.ge.trans xy))
    have cov (a : P) (ha : ¬w ≤ a) : (a ≤ y ∨ a ≤ z) ∨ ∃ b ∈ L, b ≤ a := by
      rcases bound a ha with early|h
      · obtain ⟨b,hb,ab⟩ := up a early
        rw [eqA] at hb
        rcases (show b = y ∨ b = z by simpa using hb) with rfl|rfl
        · exact .inl (.inl ab)
        · exact .inl (.inr ab)
      · exact .inr h
    obtain ⟨dy,dz⟩ := two_anchor_delay F full wm my.1 mz.1 ly lz yz zy L ll late cov
    have cv {a : P} (ha : x < a) (e : Set.Iio a = {x}) : x ⋖ a := by
      refine ⟨ha,fun b xb ba => ?_⟩
      have m : b ∈ Set.Iio a := ba
      rw [e,Set.mem_singleton_iff] at m
      exact xb.ne' m
    exact ⟨y,z,cv ly dy,cv lz dz,ne,my.1.2.1,mz.1.2.1⟩
  · obtain ⟨z,hz,xz⟩ := up x start
    have unique := (Set.ncard_le_one A.toFinite).mp (show A.ncard ≤ 1 by omega)
    have dominates (a : P) (ha : a ∈ S) : a ≤ z := by
      obtain ⟨b,hb,ab⟩ := up a ha
      exact ab.trans (unique b hb z hz).le
    have cov (a : P) (ha : ¬w ≤ a) : a ≤ z ∨ ∃ b ∈ L, b ≤ a :=
      (bound a ha).imp_left (dominates a)
    have lim := principal_delay F full wm hz.1 L late cov
    have p : 2^L.length ≤ 4 := Nat.pow_le_pow_right (by decide : 0 < 2) ll
    have one := (Set.ncard_le_one (Set.Iic z).toFinite).mp (by omega)
    have xeq : x = z := one x xz z le_rfl
    obtain ⟨t,a,b,xt,tw,ca,cb,ab,wa,wb,_⟩ := terminal_pair F full no start
    have tx := le_antisymm (dominates t tw) (xeq.ge.trans xt)
    rw [← xeq] at tx
    subst t
    exact ⟨a,b,ca,cb,ab,wa,wb⟩

def Crossing (x w : P) : Prop := ∃ a b c d : P,
  x ⋖ a ∧ x ⋖ b ∧ a ≠ b ∧ ¬w ≤ a ∧ ¬w ≤ b ∧
  a < c ∧ a < d ∧ ¬b ≤ c ∧ ¬b ≤ d ∧ ¬c ≤ d ∧ ¬d ≤ c ∧ w ≤ c

theorem narrow_crossing (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (no : ¬HasBalance F) {x w : P} (start : Preferred F x w)
    (mw : ∀ p, ¬p < w) (least : ∀ a, ¬w ≤ a → x ≤ a) (narrow : Narrow w) : Crossing x w := by
  classical
  let _ := Fintype.ofFinite P
  obtain ⟨a,b,ca,cb,ab,wa,wb⟩ := narrow_fork F full no start mw least narrow
  have same (u : P) (cu : x ⋖ u) (wu : ¬w ≤ u) (p : P) : p < u ↔ p = x := by
    refine ⟨fun h => ?_,fun e => e.symm ▸ cu.1⟩
    have xp := least p (fun e => wu (e.trans h.le))
    exact (xp.eq_or_lt.resolve_right (fun l => cu.2 l h)).symm
  have step (i j : P) (ci : x ⋖ i) (cj : x ⋖ j) (ij : i ≠ j)
      (wi : ¬w ≤ i) (wj : ¬w ≤ j) (pref : Preferred F i j) : Crossing x w := by
    obtain ⟨t,c,d,it,_,tc,td,cd,jc,jd,_⟩ := terminal_pair F full no pref
    have ic := lt_of_le_of_lt it tc.1
    have id' := lt_of_le_of_lt it td.1
    have nc : ¬ c ≤ d := fun e => td.2 tc.1 (lt_of_le_of_ne e cd)
    have nd : ¬ d ≤ c := fun e => tc.2 td.1 (lt_of_le_of_ne e cd.symm)
    by_cases wc : w ≤ c
    · exact ⟨i,j,c,d,ci,cj,ij,wi,wj,ic,id',jc,jd,nc,nd,wc⟩
    by_cases wd : w ≤ d
    · exact ⟨i,j,d,c,ci,cj,ij,wi,wj,id',ic,jd,jc,nd,nc,wd⟩
    have cj' : ¬c ≤ j := fun h => pref.1 (ic.le.trans h)
    have dj' : ¬d ≤ j := fun h => pref.1 (id'.le.trans h)
    have small := narrow {j,c,d} (by
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      grind) (by
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      grind)
    have nj : j ≠ c := fun e => jc e.le
    have nk : j ≠ d := fun e => jd e.le
    rw [Set.ncard_insert_of_notMem (by simp [nj,nk]),Set.ncard_insert_of_notMem (by simp [cd]),
        Set.ncard_singleton] at small
    omega
  rcases preferred_of_twins F full (order_family_positive F full) no ab
    (fun p => (same a ca wa p).trans (same b cb wb p).symm) with h|h
  · exact step a b ca cb ab wa wb h
  · exact step b a cb ca ab.symm wb wa h

theorem two_minimum_alternative (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (two_min : Set.ncard {m : P | ∀ y : P, ¬ y < m} = 2) (no : ¬HasBalance F) :
    ∃ x w : P, x ≠ w ∧ (∀ p, ¬ p < x) ∧ (∀ p, ¬ p < w) ∧ Preferred F x w ∧
      (¬ Narrow w ∨ Crossing x w) := by
  classical
  let _ := Fintype.ofFinite P
  obtain ⟨u,v,ne,eq⟩ := Set.ncard_eq_two.mp two_min
  let M := {m : P | ∀ y : P, ¬ y < m}
  have mu : u ∈ M := by change u ∈ {m : P | ∀ y, ¬ y < m}; rw [eq]; simp
  have mv : v ∈ M := by change v ∈ {m : P | ∀ y, ¬ y < m}; rw [eq]; simp
  obtain ⟨x,w,xw,mx,mw,allm,pref⟩ : ∃ x w, x ≠ w ∧ x ∈ M ∧ w ∈ M ∧
      M = {x,w} ∧ Preferred F x w := by
    rcases preferred_of_twins F full (order_family_positive F full) no ne
      (fun p => iff_of_false (mu p) (mv p)) with h|h
    · exact ⟨u,v,ne,mu,mv,eq,h⟩
    · exact ⟨v,u,ne.symm,mv,mu,eq.trans (Set.pair_comm _ _),h⟩
  have least (a : P) (wa : ¬w ≤ a) : x ≤ a := by
    obtain ⟨p,hp⟩ := (Set.Iic a).toFinite.exists_minimal ⟨a,le_rfl⟩
    have mm : p ∈ M := fun t h => h.not_ge (hp.2 (h.le.trans hp.1) h.le)
    rw [allm,Set.mem_insert_iff,Set.mem_singleton_iff] at mm
    rcases mm with rfl|rfl
    · exact hp.1
    · exact (wa hp.1).elim
  refine ⟨x,w,xw,mx,mw,pref,?_⟩
  by_cases h : Narrow w
  · exact .inr (narrow_crossing F full no pref mw least h)
  · exact .inl h

noncomputable def earlyMass (F : Set (P →o ℕ)) (z w : P) := {f ∈ F | f z < f w}.ncard

noncomputable def reserve (F : Set (P →o ℕ)) (z w : P) :=
  F.ncard - (earlyMass F z w + {f ∈ F | Blocked f w z}.ncard)

private theorem reserve_eq (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {z w : P} (pref : Preferred F z w) (L : List P)
    (above : ∀ a ∈ L, z < a)
    (cover : ∀ x, z < x → ¬w ≤ x → ∃ a ∈ L, a ≤ x) :
    reserve F z w = quiet F z w L := by
  classical
  let _ := Fintype.ofFinite P
  have s := quiet_split F full pref L above cover
  have ex := exchange_identity F full z w
  have sp := split_count F full (show z ≠ w from fun e => pref.1 e.le)
  unfold reserve earlyMass
  omega

end MinimumFrontier

namespace FiniteOrderCorrelation

variable {P : Type} [PartialOrder P] [Fintype P]

def onSide {m : ℕ} (w z : P) (L : List P) (r : P → Fin (m+1)) :=
  r z ≤ r w ∧ ∀ a ∈ L, r w ≤ r a

private noncomputable def stamp (m : ℕ) (A : (P → Fin (m+1)) → Prop) := by
  classical
  exact Finset.univ.filter (fun r => Monotone r ∧ A r)

private theorem mem_stamp {m : ℕ} {A : (P → Fin (m+1)) → Prop} {r : P → Fin (m+1)} :
    r ∈ stamp m A ↔ Monotone r ∧ A r := by classical simp [stamp]

private theorem as_stamp (m : ℕ) (A : (P → Fin (m+1)) → Prop) :
    timeCount m A = (stamp m A).card := rfl

private theorem weak_sandwich (m : ℕ) {w z : P} (zw : z ≠ w) (L : List P)
    (away : ∀ a ∈ L, a ≠ w) :
    let I := (injectiveTimes (m+1) (afterChecks w z L)).card
    I ≤ timeCount m (onSide w z L) ∧
      timeCount m (onSide w z L) ≤ I + (collisions (m+1) P).card := by
  classical
  rw [as_stamp]
  have strict (r : P → Fin (m+1)) : Comparisons (afterChecks w z L) r ↔
      r z < r w ∧ ∀ a ∈ L, r w < r a := by simp [Comparisons,afterChecks]
  constructor
  · apply Finset.card_le_card
    intro r hr
    obtain ⟨⟨mon,h⟩,_⟩ := mem_injectiveTimes.mp hr
    obtain ⟨lt,al⟩ := (strict r).mp h
    exact mem_stamp.mpr ⟨mon,lt.le,fun a ha => (al a ha).le⟩
  · refine le_trans ?_ (Finset.card_union_le _ _)
    apply Finset.card_le_card
    intro r hr
    obtain ⟨mon,le,al⟩ := mem_stamp.mp hr
    by_cases inj : Function.Injective r
    · exact Finset.mem_union.mpr (.inl (mem_injectiveTimes.mpr ⟨⟨mon,(strict r).mpr
        ⟨lt_of_le_of_ne le (fun e => zw (inj e)),fun a ha =>
          lt_of_le_of_ne (al a ha) (fun e => away a ha (inj e.symm))⟩⟩,inj⟩))
    · exact Finset.mem_union.mpr (.inr (by simp [collisions,inj]))

end FiniteOrderCorrelation

namespace FiniteOrderCorrelation

variable {P : Type} [PartialOrder P] [Fintype P]

private theorem harmonic_mono {x y a b q : ℕ} (xa : x ≤ a) (yb : y ≤ b)
    (h : a*b ≤ q*(a+b)) : x*y ≤ q*(x+y) := by
  by_cases xs : x ≤ q
  · nlinarith only [Nat.mul_le_mul_right y xs,Nat.zero_le (q*x)]
  by_cases ys : y ≤ q
  · nlinarith only [Nat.mul_le_mul_right x ys,Nat.zero_le (q*y)]
  have qy : q ≤ y := by omega
  have qa : q ≤ a := by omega
  nlinarith only [h,Nat.mul_le_mul_right (y-q) xa,Nat.mul_le_mul_left (a-q) yb,
    congrArg (fun t => x*t) (Nat.sub_add_cancel qy),congrArg (fun t => a*t) (Nat.sub_add_cancel qy),
    congrArg (fun t => t*y) (Nat.sub_add_cancel qa),congrArg (fun t => t*b) (Nat.sub_add_cancel qa)]

private theorem harmonic_round {x y q k u : ℕ}
    (small : (x+y)*u < k) (h : x*k*(y*k) ≤ (q*k+u)*(x*k+y*k)) :
    x*y ≤ q*(x+y) := by
  have pos : 0 < k := by omega
  by_contra! bad
  have jump := Nat.mul_le_mul_right k (show q*(x+y)+1 ≤ x*y from bad)
  have hh : x*y*k ≤ (q*k+u)*(x+y) := by
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [Nat.mul_assoc (q*k+u),Nat.add_mul x y k]
    exact (show x*y*k*k = x*k*(y*k) by ac_rfl).le.trans h
  nlinarith only [hh,jump,small]

end FiniteOrderCorrelation

namespace MinimumFrontier

open FiniteOrderCorrelation

variable {P : Type} [PartialOrder P] [Finite P]

noncomputable def anySuccessor (F : Set (P →o ℕ)) (z w : P) :=
  {f ∈ F | ∃ a, z < a ∧ f a < f w}.ncard

end MinimumFrontier

namespace FiniteOrderCorrelation

open scoped FinsetFamily

variable {P : Type} [PartialOrder P] [Fintype P]

def waiting {m : ℕ} (z w : P) (r : P → Fin (m+1)) :=
  r w ≤ r z ∧ ∀ a, a < z → r a ≤ r w

private def Loose {m : ℕ} (f : Grid m P) :=
  (∀ a, (f none).val ≤ (f (some a)).val ∧ (f (some a)).val ≤ (f none).val + m) ∧
  ∀ ⦃a b : P⦄, a ≤ b → (f (some a)).val ≤ (f (some b)).val

private def floorMap {m : ℕ} (f : Grid m P) (a : P) : Fin (m+1) :=
  ⟨min m ((f (some a)).val - (f none).val),by omega⟩

omit [Fintype P] in
private theorem floor_val {m : ℕ} {f : Grid m P} (hf : Loose f) (a : P) :
    (floorMap f a).val + (f none).val = (f (some a)).val := by
  have := hf.1 a
  simp only [floorMap]
  omega

private theorem lower_card (m : ℕ) (z w : P) {h : ℕ} (hm : h ≤ m)
    (A B : Finset (Grid m P))
    (ha : ∀ f ∈ A, Feasible m w f ∧ (f (some z)).val ≤ h)
    (hb : ∀ g ∈ B, Feasible m z g ∧ (g (some w)).val ≤ h ∧
      ∀ a, a < z → (g (some a)).val ≤ (g (some w)).val)
    (pin : ∀ f ∈ A, ∀ g ∈ B, max (f (some z)).val (g (some w)).val = h)
    (event : (P → Fin (m+1)) → Prop)
    (test : ∀ f ∈ A, ∀ g ∈ B, ∀ r : P → Fin (m+1),
      (r z ≤ r w ↔ (f (some z)).val ≤ (g (some w)).val) →
      (r w ≤ r z ↔ (g (some w)).val ≤ (f (some z)).val) →
      (∀ a, a < z → r a ≤ r w) → event r) :
    (A ⊼ B).card ≤ timeCount m event := by
  classical
  have prop (t : Grid m P) (ht : t ∈ A ⊼ B) :
      Loose t ∧ max (t (some z)).val (t (some w)).val = h ∧
      ∀ a, a < z → (t (some a)).val ≤ (t (some w)).val := by
    obtain ⟨f,hf,g,hg,rfl⟩ := Finset.mem_infs.mp ht
    obtain ⟨⟨_,fw,fb,fm⟩,fz⟩ := ha f hf
    obtain ⟨⟨_,gz,gb,gm⟩,gw,pred⟩ := hb g hg
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · intro a
      rw [val_inf,val_inf]
      exact ⟨min_le_min (fb a).1 (gb a).1,min_add _ _ m ▸ min_le_min (fb a).2 (gb a).2⟩
    · intro a b ab
      simp only [val_inf]
      exact min_le_min (fm ab) (gm ab)
    · have p := pin f hf g hg
      rw [val_inf,val_inf]
      omega
    · intro a az
      rw [val_inf,val_inf]
      have := pred a az
      have := fm az.le
      omega
  rw [as_stamp]
  apply Finset.card_le_card_of_injOn floorMap
  · intro t ht
    obtain ⟨lt,_,pre⟩ := prop t ht
    have mono : Monotone (floorMap t) := by
      intro a b ab
      change (floorMap t a).val ≤ (floorMap t b).val
      have := floor_val lt a
      have := floor_val lt b
      have := lt.2 ab
      omega
    refine mem_stamp.mpr ⟨mono,?_⟩
    have pred (a : P) (az : a < z) : floorMap t a ≤ floorMap t w := by
      change (floorMap t a).val ≤ (floorMap t w).val
      have := floor_val lt a
      have := floor_val lt w
      have := pre a az
      omega
    have v1 := floor_val lt z
    have v2 := floor_val lt w
    obtain ⟨f,hf,g,hg,rfl⟩ := Finset.mem_infs.mp ht
    obtain ⟨h1,h2⟩ := ha f hf
    obtain ⟨h3,h4,_⟩ := hb g hg
    have := h1.2.1
    have := h3.2.1
    rw [val_inf (a := some z)] at v1
    rw [val_inf (a := some w)] at v2
    exact test f hf g hg _ (by omega) (by omega) pred
  · intro t ht u hu eq
    obtain ⟨lt,mt,_⟩ := prop t ht
    obtain ⟨lu,mu,_⟩ := prop u hu
    have base : (t none).val = (u none).val := by
      have a := floor_val lt z
      have b := floor_val lt w
      rw [eq] at a b
      have := floor_val lu z
      have := floor_val lu w
      omega
    funext c
    apply Fin.ext
    cases c with
    | none => exact base
    | some a => rw [← floor_val lt a,← floor_val lu a,eq,base]

private noncomputable def front (m : ℕ) (z w : P) : Finset (Grid m P) :=
  by
    classical
    exact (feasibleFinset m w).filter (fun f =>
      (f (some z)).val ≤ m ∧ ∀ a, z < a → m ≤ (f (some a)).val)

private theorem upper_card (m : ℕ) {z w : P} (ne : z ≠ w) {h : ℕ} (hm : h ≤ m)
    (A B : Finset (Grid m P))
    (ha : ∀ f ∈ A, Feasible m w f ∧ (f (some z)).val ≤ h)
    (hb : ∀ g ∈ B, Feasible m z g ∧ (g (some w)).val ≤ h ∧
      ∀ a, a < z → (g (some a)).val ≤ (g (some w)).val) :
    (A ⊻ B).card ≤ ((front m z w).filter (fun t => (t (some z)).val = h)).card := by
  classical
  let put (t : Grid m P) (c : Option P) : Fin (2*m+1) :=
    if c = some z then ⟨h,by omega⟩ else t c
  have pz (t : Grid m P) : (put t (some z)).val = h := by simp [put]
  have eq (t : Grid m P) (a : P) (he : a ≠ z) : put t (some a) = t (some a) := by simp [put,he]
  have fixed (t : Grid m P) (ht : t ∈ A ⊻ B) : (t (some z)).val = m := by
    obtain ⟨f,hf,g,hg,rfl⟩ := Finset.mem_sups.mp ht
    have := (ha f hf).2
    have := (hb g hg).1.2.1
    rw [val_sup]
    omega
  apply Finset.card_le_card_of_injOn put
  · intro t ht
    have tz := fixed t ht
    obtain ⟨f,hf,g,hg,rfl⟩ := Finset.mem_sups.mp ht
    obtain ⟨⟨f0,fw,fb,fm⟩,fz⟩ := ha f hf
    obtain ⟨⟨g0,gz,gb,gm⟩,gw,pred⟩ := hb g hg
    let t := f ⊔ g
    have t0 : (t none).val ≤ h := by
      have := (fb z).1
      have := (gb w).1
      unfold t
      rw [val_sup]
      omega
    have tw : (t (some w)).val = m := by unfold t; rw [val_sup]; omega
    have tb (a : P) : (t none).val ≤ (t (some a)).val ∧ (t (some a)).val ≤ (t none).val + m := by
      unfold t
      rw [val_sup,val_sup]
      exact ⟨max_le_max (fb a).1 (gb a).1,max_add _ _ m ▸ max_le_max (fb a).2 (gb a).2⟩
    have tm {a b : P} (ab : a ≤ b) : (t (some a)).val ≤ (t (some b)).val := by
      unfold t
      rw [val_sup,val_sup]
      exact max_le_max (fm ab) (gm ab)
    have above (a : P) (za : z < a) : m ≤ (put t (some a)).val := by
      rw [eq _ _ za.ne.symm]
      exact tz.ge.trans (tm za.le)
    have fit : Feasible m w (put t) := by
      refine ⟨t0.trans hm,?_,?_,?_⟩
      · rw [eq _ _ ne.symm,tw]
      · intro a
        change (t none).val ≤ _ ∧ _ ≤ (t none).val + m
        by_cases e : a = z
        · subst a; rw [pz]; omega
        · rw [eq _ _ e]; exact tb a
      · intro a b ab
        rcases ab.eq_or_lt with e|lt
        · rw [e]
        by_cases e : a = z
        · subst a; rw [pz]; exact hm.trans (above b lt)
        rw [eq t a e]
        by_cases d : b = z
        · subst b
          rw [pz]
          unfold t
          rw [val_sup]
          exact max_le ((fm ab).trans fz) ((pred a lt).trans gw)
        rw [eq t b d]
        exact tm ab
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,fit⟩,(pz t).le.trans hm,above⟩,pz t⟩
  · intro t ht u hu he
    funext c
    by_cases hc : c = some z
    · subst c; exact Fin.ext ((fixed t ht).trans (fixed u hu).symm)
    · simpa [put,hc] using congrFun he c

theorem slot_time_bound (m : ℕ) {z w : P} (ne : z ≠ w)
    {L : List P} (left : ∀ a, a ∈ L ↔ z < a) :
    timeCount m (onSide w z []) * timeCount m (waiting z w) ≤
      timeCount m (onSide w z L) * (timeCount m (onSide w z []) + timeCount m (waiting z w)) := by
  classical
  let x (f : Grid m P) := (f (some z)).val
  let y (f : Grid m P) := (f (some w)).val
  let X := (feasibleFinset m w).filter (fun f => x f ≤ m)
  let Y := (feasibleFinset m z).filter (fun g =>
    y g ≤ m ∧ ∀ a, a < z → (g (some a)).val ≤ y g)
  let Z := front m z w
  have cx : timeCount m (onSide w z []) = X.card := by
    apply timeCount_eq
    intro r
    simp [x,onSide,rebase]
    have := (r w).isLt
    omega
  have cy : timeCount m (waiting z w) = Y.card := by
    apply timeCount_eq
    intro r
    simp only [waiting,y,rebase,add_le_add_iff_right]
    apply and_congr_left'
    have := (r z).isLt
    omega
  have cz : timeCount m (onSide w z L) = Z.card := by
    unfold Z front
    apply timeCount_eq
    intro r
    have cmp (a : P) : m ≤ (rebase m w r (some a)).val ↔ r w ≤ r a := by
      simp only [rebase]; have := (r w).isLt; omega
    simp only [onSide,left,cmp]
    apply and_congr_left'
    simp only [rebase]
    have := (r w).isLt
    omega
  have hx (f : Grid m P) (h : f ∈ X) : Feasible m w f ∧ x f ≤ m := by
    obtain ⟨hf,v⟩ := Finset.mem_filter.mp h
    exact ⟨(Finset.mem_filter.mp hf).2,v⟩
  have hy (g : Grid m P) (h : g ∈ Y) : Feasible m z g ∧ y g ≤ m ∧
      ∀ a, a < z → (g (some a)).val ≤ y g := by
    obtain ⟨hg,v⟩ := Finset.mem_filter.mp h
    exact ⟨(Finset.mem_filter.mp hg).2,v⟩
  let A (i : ℕ) := X.filter (fun f => x f ≤ i)
  let B (i : ℕ) := Y.filter (fun g => y g ≤ i)
  let C (i : ℕ) := X.filter (fun f => x f = i)
  let D (i : ℕ) := Y.filter (fun g => y g = i)
  let Zs (i : ℕ) := Z.filter (fun t => x t = i)
  let I := Finset.range (m+1)
  have step (i : ℕ) (hi : i ∈ I) :
      (A i).card * (D i).card + (C i).card * (B i).card ≤ (Zs i).card * (X.card+Y.card) := by
    have im : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have a (f : Grid m P) (hf : f ∈ A i) : Feasible m w f ∧ x f ≤ i :=
      ⟨(hx f (Finset.mem_filter.mp hf).1).1,(Finset.mem_filter.mp hf).2⟩
    have b (g : Grid m P) (hg : g ∈ B i) : Feasible m z g ∧ y g ≤ i ∧
        ∀ p, p < z → (g (some p)).val ≤ y g :=
      ⟨(hy g (Finset.mem_filter.mp hg).1).1,(Finset.mem_filter.mp hg).2,
        (hy g (Finset.mem_filter.mp hg).1).2.2⟩
    have c (f : Grid m P) (hf : f ∈ C i) : Feasible m w f ∧ x f ≤ i :=
      ⟨(hx f (Finset.mem_filter.mp hf).1).1,((Finset.mem_filter.mp hf).2 : x f = i).le⟩
    have d (g : Grid m P) (hg : g ∈ D i) : Feasible m z g ∧ y g ≤ i ∧
        ∀ p, p < z → (g (some p)).val ≤ y g :=
      ⟨(hy g (Finset.mem_filter.mp hg).1).1,((Finset.mem_filter.mp hg).2 : y g = i).le,
        (hy g (Finset.mem_filter.mp hg).1).2.2⟩
    have ad : (A i ⊼ D i).card ≤ X.card := by
      rw [← cx]
      apply lower_card m z w im _ _ a d
      · intro f hf g hg
        change max (x f) (y g) = i
        rw [(Finset.mem_filter.mp hg).2,max_eq_right (a f hf).2]
      · intro f hf g hg r cmp _ _
        exact ⟨cmp.mpr ((a f hf).2.trans ((Finset.mem_filter.mp hg).2 : y g = i).ge),by simp⟩
    have cb : (C i ⊼ B i).card ≤ Y.card := by
      rw [← cy]
      apply lower_card m z w im _ _ c b
      · intro f hf g hg
        change max (x f) (y g) = i
        rw [(Finset.mem_filter.mp hf).2,max_eq_left (b g hg).2.1]
      · intro f hf g hg r _ cmp preds
        exact ⟨cmp.mpr ((b g hg).2.1.trans ((Finset.mem_filter.mp hf).2 : x f = i).ge),preds⟩
    rw [mul_comm (Zs i).card,add_mul]
    exact Nat.add_le_add
      ((Finset.le_card_infs_mul_card_sups _ _).trans
        (Nat.mul_le_mul ad (upper_card m ne im _ _ a d)))
      ((Finset.le_card_infs_mul_card_sups _ _).trans
        (Nat.mul_le_mul cb (upper_card m ne im _ _ c b)))
  let pieces (i : ℕ) := (A i ×ˢ D i) ∪ (C i ×ˢ B i)
  have cover : X ×ˢ Y ⊆ I.biUnion pieces := by
    intro p hp
    obtain ⟨f,g⟩ := p
    obtain ⟨hf,hg⟩ := Finset.mem_product.mp hp
    apply Finset.mem_biUnion.mpr
    rcases le_total (x f) (y g) with l|l
    · exact ⟨y g,Finset.mem_range.mpr (Nat.lt_succ_of_le (hy g hg).2.1),
        Finset.mem_union.mpr (.inl (Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨hf,l⟩,Finset.mem_filter.mpr ⟨hg,rfl⟩⟩))⟩
    · exact ⟨x f,Finset.mem_range.mpr (Nat.lt_succ_of_le (hx f hf).2),
        Finset.mem_union.mpr (.inr (Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨hf,rfl⟩,Finset.mem_filter.mpr ⟨hg,l⟩⟩))⟩
  have total : (∑ i ∈ I, (Zs i).card) = Z.card := by
    symm
    apply Finset.card_eq_sum_card_fiberwise
    intro f hf
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hf).2.1)
  rw [cx,cy,cz]
  calc
    X.card * Y.card = (X ×ˢ Y).card := (Finset.card_product ..).symm
    _ ≤ ∑ i ∈ I, (pieces i).card := (Finset.card_le_card cover).trans Finset.card_biUnion_le
    _ ≤ ∑ i ∈ I, (Zs i).card * (X.card+Y.card) := by
      apply Finset.sum_le_sum
      intro i hi
      refine (Finset.card_union_le _ _).trans ?_
      rw [Finset.card_product,Finset.card_product]
      exact step i hi
    _ = _ := by rw [← Finset.sum_mul,total]

def waitChecks (z w : P) (D : List P) := (w,z) :: D.map (fun a => (a,w))

theorem slot_order_bound {z w : P} (na : ¬ z ≤ w)
    {L D : List P} (left : ∀ a, a ∈ L ↔ z < a) (pred : ∀ a, a ∈ D ↔ a < z) :
    let A := (oneBasedOrders (afterChecks w z [])).ncard
    let B := (oneBasedOrders (waitChecks z w D)).ncard
    A*B ≤ (oneBasedOrders (afterChecks w z L)).ncard * (A+B) := by
  have ne : z ≠ w := fun e => na e.le
  intro A B
  let n := Fintype.card P
  let F := n ^ 2 * (n + 1) ^ (n - 1) * n.factorial
  let d := A+B
  let k := F*(d+1)+1
  let m := n + F*(d+1)
  let R := (collisions (m+1) P).card
  let K := (m+1).choose n
  have hn : 0 < n := @Fintype.card_pos _ _ ⟨w⟩
  have hk : 0 < k := Nat.succ_pos _
  have hK : 0 < K := Nat.choose_pos (by unfold m; omega)
  have hR : k * R ≤ F * K :=
    (Nat.mul_le_mul_left k (collision_bound (m+1) (P := P))).trans (tie_error_growth n k hn hk)
  have small : (d+1)*R < K := by
    by_contra! h
    have he := Nat.mul_le_mul_left F h
    change (F*(d+1)+1)*R ≤ F*K at hR
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at hR
    have : R = 0 := by omega
    simp [this] at h
    omega
  have sand (a b : P) (ab : a ≠ b) (M : List P) (h : ∀ c ∈ M, c ≠ b) :
      (oneBasedOrders (afterChecks b a M)).ncard * K ≤ timeCount m (onSide b a M) ∧
      timeCount m (onSide b a M) ≤ (oneBasedOrders (afterChecks b a M)).ncard * K + R := by
    have e := weak_sandwich m ab M h
    dsimp only at e
    rw [injectiveTimes_factor,← oneBasedOrders_ncard] at e
    exact e
  have away (c : P) (hc : c ∈ L) : c ≠ w :=
    fun e => na (((left c).mp hc).le.trans e.le)
  have x : A*K ≤ timeCount m (onSide w z []) := (sand z w ne [] (by simp)).1
  have y : B*K ≤ timeCount m (waiting z w) := by
    have lo : (injectiveTimes (m+1) (waitChecks z w D)).card ≤ timeCount m (waiting z w) := by
      rw [as_stamp]
      apply Finset.card_le_card
      intro r hr
      obtain ⟨⟨mon,comp⟩,_⟩ := mem_injectiveTimes.mp hr
      have strict : r w < r z ∧ ∀ a, a < z → r a < r w := by
        simpa [Comparisons,waitChecks,pred] using comp
      exact mem_stamp.mpr ⟨mon,strict.1.le,fun a ha => (strict.2 a ha).le⟩
    rw [injectiveTimes_factor,← oneBasedOrders_ncard] at lo
    exact lo
  have le := harmonic_mono x y (slot_time_bound m ne left)
  have sm : (A+B)*R < K :=
    (Nat.mul_le_mul_right R (Nat.le_succ d)).trans_lt small
  exact harmonic_round sm (le.trans (Nat.mul_le_mul_right _ (sand z w ne L away).2))

end FiniteOrderCorrelation

namespace MinimumFrontier

open FiniteOrderCorrelation

variable {P : Type} [PartialOrder P] [Finite P]

noncomputable def enabled (F : Set (P →o ℕ)) (z w : P) :=
  {f ∈ F | ∀ a, a < z → f a < f w}.ncard

theorem successor_square (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {z w : P} (na : ¬z ≤ w) :
    anySuccessor F z w * enabled F z w ≤ earlyMass F z w ^ 2 := by
  have ne : z ≠ w := fun e => na e.le
  classical
  let _ := Fintype.ofFinite P
  let L := (Finset.univ.filter (fun c => z < c)).toList
  have mem : ∀ c, c ∈ L ↔ z < c := by simp [L]
  have ord (i j : P) (K : List P) : (oneBasedOrders (afterChecks j i K)).ncard = quiet F i j K := by
    unfold quiet
    congr 1
    ext f
    simp [oneBasedOrders,afterChecks,full,Nat.card_eq_fintype_card]
  have empty (i j : P) : (oneBasedOrders (afterChecks j i [])).ncard = earlyMass F i j := by
    rw [ord]; simp [quiet,earlyMass]
  let D := (Finset.univ.filter (fun c => c < z)).toList
  have pred : ∀ c, c ∈ D ↔ c < z := by simp [D]
  let V := {f ∈ F | f w < f z ∧ ∀ a, a < z → f a < f w}
  have wait : (oneBasedOrders (waitChecks z w D)).ncard = V.ncard := by
    congr 1
    ext f
    simp [oneBasedOrders,waitChecks,pred,full,V,Nat.card_eq_fintype_card]
    exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩,fun h => ⟨h.1.1,h.1.2,h.2.2⟩⟩
  have h := slot_order_bound na mem pred
  dsimp only at h
  rw [empty,wait,ord] at h
  have eq : earlyMass F z w + V.ncard = enabled F z w := by
    let R := {f ∈ F | f z < f w}
    have dis : Disjoint R V := Set.disjoint_left.mpr (fun _ hr hv => hr.2.not_ge hv.2.1.le)
    have un : R ∪ V = {f ∈ F | ∀ a, a < z → f a < f w} := by
      ext f
      constructor
      · rintro (⟨hf,zw⟩|⟨hf,_,all⟩)
        · exact ⟨hf, fun a az => lt_of_le_of_lt (f.monotone az.le) zw⟩
        · exact ⟨hf,all⟩
      · rintro ⟨hf,all⟩
        have diff : f z ≠ f w := fun he => ne (ExactOrderRank.range_injective ((full f).mp hf) he)
        exact (lt_or_gt_of_ne diff).imp (fun e => ⟨hf,e⟩) (fun e => ⟨hf,e,all⟩)
    have fin := ExactOrderRank.family_finite F full
    have t := Set.ncard_union_eq dis (fin.subset fun _ u => u.1) (fin.subset fun _ u => u.1)
    rw [un] at t
    exact t.symm
  rw [eq] at h
  let A := {f ∈ F | ∃ a, z < a ∧ f a < f w}
  let B := {f ∈ F | f z < f w ∧ ∀ a ∈ L, f w < f a}
  have dis : Disjoint A B := by
    apply Set.disjoint_left.mpr
    rintro f ⟨_,a,za,aw⟩ ⟨_,_,all⟩
    exact aw.not_ge (all a ((mem a).mpr za)).le
  have union : A ∪ B = {f ∈ F | f z < f w} := by
    ext f
    constructor
    · rintro (⟨hf,a,za,aw⟩|⟨hf,zw,_⟩)
      · exact ⟨hf,lt_of_le_of_lt (f.monotone za.le) aw⟩
      · exact ⟨hf,zw⟩
    · rintro ⟨hf,zw⟩
      by_cases ha : ∃ a, z < a ∧ f a < f w
      · exact .inl ⟨hf,ha⟩
      refine .inr ⟨hf,zw,fun a hla => ?_⟩
      have za := (mem a).mp hla
      have aw : a ≠ w := by
        exact fun e => na (za.le.trans e.le)
      exact lt_of_le_of_ne (le_of_not_gt (fun he => ha ⟨a,za,he⟩))
        (fun e => aw (ExactOrderRank.range_injective ((full f).mp hf) e.symm))
  have fin := ExactOrderRank.family_finite F full
  have split : anySuccessor F z w + quiet F z w L = earlyMass F z w := by
    have fa : A.Finite := fin.subset (fun _ hh => hh.1)
    have fb : B.Finite := fin.subset (fun _ hh => hh.1)
    have t := Set.ncard_union_eq dis fa fb
    rw [union] at t
    exact t.symm
  nlinarith only [h,congrArg (fun t => t * enabled F z w) split,congrArg (fun t => earlyMass F z w * t) eq]

theorem link_square (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {p z w : P} (na : ¬z ≤ w) (cover : ∀ a, a < z → a ≤ p ∨ a < w) :
    anySuccessor F z w * earlyMass F p w ≤ earlyMass F z w ^ 2 := by
  have le : earlyMass F p w ≤ enabled F z w := by
    refine Set.ncard_le_ncard ?_ ((ExactOrderRank.family_finite F full).subset fun _ u => u.1)
    intro f hf
    refine ⟨hf.1,fun a az => ?_⟩
    rcases cover a az with ap|aw
    · exact lt_of_le_of_lt (f.monotone ap) hf.2
    · exact lt_of_le_of_ne (f.monotone aw.le)
        (fun e => aw.ne (ExactOrderRank.range_injective ((full f).mp hf.1) e))
  exact (Nat.mul_le_mul_left _ le).trans (successor_square F full na)

end MinimumFrontier

namespace MinimumFrontier

variable {P : Type} [PartialOrder P] [Finite P]

private theorem guard_arithmetic {N U R J B : ℕ}
    (sq : U * J ≤ R^2) (sub : U ≤ R) (late : 3*R < N)
    (ready : 2*N < 3*J+3*B) : 6*U < N+3*B := by
  by_cases big : N ≤ 3*B
  · omega
  by_contra! bad
  have a := Nat.mul_le_mul_right (3*J) bad
  have b := Nat.mul_le_mul_left (N+3*B) ready.le
  have c := Nat.mul_le_mul_left (3*B) (le_of_not_ge big)
  have d := Nat.mul_lt_mul_of_pos_left late (show 0 < N by omega)
  have e := Nat.mul_le_mul_right (3*R) late.le
  nlinarith only [a,b,c,d,e,sq]

end MinimumFrontier

namespace MinimumFrontier

variable {P : Type} [PartialOrder P] [Finite P]

def Alternative (z t : P) : Prop :=
  ¬t ≤ z ∧ ¬z ≤ t ∧ ∀ v, v < t → v < z

private theorem outside_bound (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {z w t : P} (alt : Alternative z t) (wt : Ahead F w t) :
    9 * anySuccessor F t w * (F.ncard - {f ∈ F | Blocked f w z}.ncard) <
      F.ncard * F.ncard := by
  classical
  let _ := Fintype.ofFinite P
  have nt : ¬ t ≤ w := by
    intro le
    have zero : {f ∈ F | f w < f t} = ∅ := by
      ext f
      exact iff_of_false (fun h => h.2.not_ge (f.monotone le)) (Set.notMem_empty _)
    unfold Ahead at wt
    rw [zero,Set.ncard_empty] at wt
    omega
  have late : 3 * earlyMass F t w < F.ncard := by
    have h := split_count F full (show t ≠ w from fun e => nt e.le)
    unfold earlyMass
    unfold Ahead at wt
    omega
  have bound := successor_square F full nt
  let A := {f ∈ F | ∀ v, v < t → f v < f w}
  let B := {f ∈ F | Blocked f w z}
  have sub : F ⊆ A ∪ B := by
    intro f hf
    by_cases hb : Blocked f w z
    · exact .inr ⟨hf,hb⟩
    exact .inl ⟨hf,fun v vt => lt_of_not_ge (fun e => hb (.inr ⟨v,alt.2.2 v vt,e⟩))⟩
  have fin := ExactOrderRank.family_finite F full
  have sz := (Set.ncard_le_ncard sub (fin.subset fun _ h =>
    h.elim (fun a => a.1) (fun b => b.1))).trans (Set.ncard_union_le A B)
  have le : F.ncard - B.ncard ≤ enabled F t w := by
    change F.ncard - B.ncard ≤ A.ncard
    omega
  have u := (Nat.mul_le_mul_left (anySuccessor F t w) le).trans bound
  have d := Nat.mul_lt_mul_of_pos_left late (show 0 < F.ncard by omega)
  have e := Nat.mul_le_mul_right (3*earlyMass F t w) late.le
  change 9 * anySuccessor F t w * (F.ncard - B.ncard) < _
  nlinarith only [u,d,e]

end MinimumFrontier

namespace FiniteOrderCorrelation

variable {P : Type} [PartialOrder P] [Fintype P]

theorem group_after_time_counts (m : ℕ) (w z : P) (G L : List P) :
    timeCount m (fun r => r z < r w ∧ (∀ a ∈ G, r w < r a)) *
    timeCount m (fun r => r z < r w ∧ ∀ b ∈ L, r w < r b) ≤
    timeCount m (fun r => r z < r w ∧ (∀ a ∈ G, r w < r a) ∧ ∀ b ∈ L, r w < r b) * timeCount m (fun r => r z < r w) := by
  classical
  let Z (f : Grid m P) := (f (some z)).val < m
  let A (f : Grid m P) := ∀ a ∈ G, m < (f (some a)).val
  let B (f : Grid m P) := ∀ b ∈ L, m < (f (some b)).val
  have hA (r : P → Fin (m + 1)) : A (rebase m w r) ↔ ∀ a ∈ G, r w < r a := by
    simp only [A,rebase_after]
  have hB (r : P → Fin (m + 1)) : B (rebase m w r) ↔ ∀ b ∈ L, r w < r b := by
    simp only [B,rebase_after]
  let S := (feasibleFinset m w).filter Z
  have hm : ∀ ⦃f g⦄, f ∈ S → g ∈ S → f ⊓ g ∈ S := by
    intro f g hf hg
    obtain ⟨hf,hz⟩ := Finset.mem_filter.mp hf
    obtain ⟨hg,_⟩ := Finset.mem_filter.mp hg
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      feasible_inf (Finset.mem_filter.mp hf).2 (Finset.mem_filter.mp hg).2⟩,?_⟩
    exact lt_of_le_of_lt ((show f ⊓ g ≤ f from inf_le_left) (some z)) hz
  have hj : ∀ ⦃f g⦄, f ∈ S → g ∈ S → f ⊔ g ∈ S := by
    intro f g hf hg
    obtain ⟨hf,hz⟩ := Finset.mem_filter.mp hf
    obtain ⟨hg,ht⟩ := Finset.mem_filter.mp hg
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      feasible_sup (Finset.mem_filter.mp hf).2 (Finset.mem_filter.mp hg).2⟩,?_⟩
    unfold Z
    rw [val_sup]
    exact max_lt hz ht
  rw [timeCount_eq _ (fun f => Z f ∧ A f) (fun r => and_congr (rebase_before w z r) (hA r)),
    timeCount_eq _ (fun f => Z f ∧ B f) (fun r => and_congr (rebase_before w z r) (hB r)),
    timeCount_eq _ (fun f => Z f ∧ A f ∧ B f) (fun r => and_congr (rebase_before w z r)
      (and_congr (hA r) (hB r))),timeCount_eq _ Z (rebase_before w z)]
  have h := lower_event_counts (α := (Grid m P)ᵒᵈ) S hj hm A B
    (fun _ _ h ha a hag => lt_of_lt_of_le (ha a hag) (h (some a)))
    (fun _ _ h hb b hbl => lt_of_lt_of_le (hb b hbl) (h (some b)))
  simpa only [S,Finset.filter_filter] using (show ((S.filter A).card * (S.filter B).card ≤ (S.filter (fun f => A f ∧ B f)).card * S.card) from h)

private theorem group_timeSet_after (m : ℕ) (w z : P) (G L : List P) (hm : 0 < m) :
    (timeSet m (afterChecks w z G)).card * (timeSet m (afterChecks w z L)).card ≤
      (timeSet m (afterChecks w z (G ++ L))).card * (timeSet m [(z, w)]).card := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  classical
  simpa [timeSet, timeCount, Comparisons,afterChecks,or_imp,forall_and] using group_after_time_counts k w z G L

theorem group_after_rank_counts (w z : P) (G L : List P) :
    (injectiveTimes (Fintype.card P) (afterChecks w z G)).card *
      (injectiveTimes (Fintype.card P) (afterChecks w z L)).card ≤
    (injectiveTimes (Fintype.card P) (afterChecks w z (G ++ L))).card *
      (injectiveTimes (Fintype.card P) [(z, w)]).card := by
  let n := Fintype.card P
  let A := (injectiveTimes n (afterChecks w z G)).card
  let B := (injectiveTimes n (afterChecks w z L)).card
  let C := (injectiveTimes n (afterChecks w z (G ++ L))).card
  let D := (injectiveTimes n [(z, w)]).card
  let F := n ^ 2 * (n + 1) ^ (n - 1) * n.factorial
  let k := F * (C + D + 1) + 1
  let m := n + k
  let R := (collisions m P).card
  let K := m.choose n
  have hn : 0 < n := @Fintype.card_pos _ _ ⟨w⟩
  have hk : 0 < k := by dsimp only [k]; omega
  have hm : 0 < m := by dsimp only [m]; omega
  have hK : 0 < K := Nat.choose_pos (by dsimp only [m]; omega)
  have hR : k * R ≤ F * K :=
    (Nat.mul_le_mul_left k (collision_bound m (P := P))).trans (tie_error_growth n k hn hk)
  have hsmall : (C + D + 1) * R < K := by
    by_contra! hb
    have he := Nat.mul_le_mul_left F hb
    have hRpos : 0 < R := by
      by_contra! hnR
      have hzero : R = 0 := by omega
      simp [hzero] at hb
      omega
    change (F * (C + D + 1) + 1) * R ≤ F * K at hR
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at hR
    omega
  have factor (checks : List (P × P)) :
      (injectiveTimes n checks).card * K ≤ (timeSet m checks).card ∧
      (timeSet m checks).card ≤ (injectiveTimes n checks).card * K + R := by
    have ht := timeSet_between m checks
    rwa [injectiveTimes_factor] at ht
  apply count_product_of_small_error A B C D K R hK hsmall
  exact (Nat.mul_le_mul (factor (afterChecks w z G)).1 (factor (afterChecks w z L)).1).trans
    ((group_timeSet_after m w z G L hm).trans
      (Nat.mul_le_mul (factor (afterChecks w z (G ++ L))).2 (factor [(z, w)]).2))

theorem group_after_order_counts (w z : P) (G L : List P) :
    (oneBasedOrders (afterChecks w z G)).ncard * (oneBasedOrders (afterChecks w z L)).ncard ≤
      (oneBasedOrders (afterChecks w z (G ++ L))).ncard * (oneBasedOrders [(z, w)]).ncard := by
  simpa only [oneBasedOrders_ncard] using group_after_rank_counts w z G L

end FiniteOrderCorrelation

namespace MinimumFrontier

open FiniteOrderCorrelation

variable {P : Type} [PartialOrder P] [Finite P]

private theorem group_quiet_step (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P)) (z w : P) (G L : List P) :
    quiet F z w G * quiet F z w L ≤ quiet F z w (G ++ L) * {f ∈ F | f z < f w}.ncard := by
  classical
  let _ := Fintype.ofFinite P
  have h (K : List P) : (oneBasedOrders (afterChecks w z K)).ncard = quiet F z w K := by
    unfold quiet
    congr 1
    ext f
    simp [oneBasedOrders,afterChecks,full,Nat.card_eq_fintype_card]
  have u : (oneBasedOrders [(z,w)]).ncard = {f ∈ F | f z < f w}.ncard := by
    congr 1
    ext f
    simp [oneBasedOrders,full,Nat.card_eq_fintype_card]
  have hc := group_after_order_counts w z G L
  rwa [h,h,h,u] at hc

theorem block_power (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {z w : P} (pref : Preferred F z w) (K : P → List P) (base : List P)
    (d c : ℕ) (dc : d ≤ c) (n : ℕ) (L : List P) (len : L.length ≤ n)
    (bound : ∀ a ∈ L, d * earlyMass F z w ≤ c * quiet F z w (K a)) :
    d^n * quiet F z w base ≤ c^n * quiet F z w (L.flatMap K ++ base) := by
  let R := earlyMass F z w
  have hr : 0 < R := by
    have h : 2 * F.ncard < 3 * R := pref.2.2.2
    omega
  induction n generalizing L with
  | zero =>
    have e : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [e]
  | succ n ih =>
    cases L with
    | nil =>
      simp only [List.flatMap_nil,List.nil_append]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left dc _)
    | cons a L =>
      have hi := ih L (by simpa using len) (fun b hb => bound b (List.mem_cons_of_mem _ hb))
      have h := bound a (by simp)
      have e := group_quiet_step F full z w (K a) (L.flatMap K ++ base)
      rw [List.flatMap_cons,List.append_assoc,pow_succ,pow_succ]
      apply Nat.le_of_mul_le_mul_left _ hr
      calc
        _ = (d*R) * (d^n * quiet F z w base) := by ac_rfl
        _ ≤ (c * quiet F z w (K a)) * (c^n * quiet F z w (L.flatMap K ++ base)) :=
          Nat.mul_le_mul h hi
        _ = (c^n*c) * (quiet F z w (K a) * quiet F z w (L.flatMap K ++ base)) := by ac_rfl
        _ ≤ (c^n*c) * (quiet F z w (K a ++ (L.flatMap K ++ base))*R) :=
          Nat.mul_le_mul_left _ e
        _ = _ := by ac_rfl

private theorem quiet_cost (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (z w : P) (G : List P) (away : ∀ a ∈ G, a ≠ w) :
    earlyMass F z w ≤ quiet F z w G + {f ∈ F | ∃ a ∈ G, f a < f w}.ncard := by
  classical
  let _ := Fintype.ofFinite P
  let S := {f ∈ F | f z < f w ∧ ∀ a ∈ G, f w < f a}
  let T := {f ∈ F | ∃ a ∈ G, f a < f w}
  have sub : {f ∈ F | f z < f w} ⊆ S ∪ T := by
    rintro f ⟨hf,hz⟩
    by_cases h : ∀ a ∈ G, f w < f a
    · exact .inl ⟨hf,hz,h⟩
    push Not at h
    obtain ⟨a,ha,le⟩ := h
    exact .inr ⟨hf,a,ha,lt_of_le_of_ne le (fun eq =>
      away a ha (ExactOrderRank.range_injective ((full f).mp hf) eq))⟩
  exact (Set.ncard_le_ncard sub ((ExactOrderRank.family_finite F full).subset
    fun _ h => h.elim (fun l => l.1) (fun r => r.1))).trans (Set.ncard_union_le S T)

theorem four_group_limit (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {z w : P} (pref : Preferred F z w)
    (L : List P) (len : L.length ≤ 4)
    (alts : ∀ t ∈ L, Alternative z t ∧ Ahead F w t)
    (cover : ∀ a, z < a → ¬w ≤ a → ∃ t ∈ L, t < a) :
    100 * {f ∈ F | Blocked f w z}.ncard < 3 * F.ncard ∧
    100 * earlyMass F z w < 69 * F.ncard := by
  classical
  let _ := Fintype.ofFinite P
  let N := F.ncard
  let B := {f ∈ F | Blocked f w z}.ncard
  let R := earlyMass F z w
  let K (t : P) := (Finset.univ.filter (fun a => z < a ∧ t < a ∧ ¬w ≤ a)).toList
  have mem (t a : P) : a ∈ K t ↔ z < a ∧ t < a ∧ ¬w ≤ a := by simp [K]
  have above : ∀ a ∈ L.flatMap K, z < a := by
    intro a ha
    obtain ⟨t,_,ht⟩ := List.mem_flatMap.mp ha
    exact ((mem t a).mp ht).1
  have cov : ∀ a, z < a → ¬w ≤ a → ∃ u ∈ L.flatMap K, u ≤ a := by
    intro a za wa
    obtain ⟨t,ht,ta⟩ := cover a za wa
    exact ⟨a,List.mem_flatMap.mpr ⟨t,ht,(mem t a).mpr ⟨za,ta,wa⟩⟩,le_rfl⟩
  have split : quiet F z w (L.flatMap K) + (R+B) = N := by
    have s := quiet_split F full pref _ above cov
    have e := exchange_identity F full z w
    have sp := split_count F full (show z ≠ w from fun e => pref.1 e.le)
    unfold N B R earlyMass
    omega
  have win : 2*N < 3*R := pref.2.2.2
  have cost (t : P) (ht : t ∈ L) :
      R ≤ quiet F z w (K t) + anySuccessor F t w := by
    have h := quiet_cost F full z w (K t) (fun a ha e =>
      ((mem t a).mp ha).2.2 e.ge)
    refine h.trans (Nat.add_le_add_left ?_ _)
    apply Set.ncard_le_ncard _ ((ExactOrderRank.family_finite F full).subset fun _ h => h.1)
    rintro f ⟨hf,a,ha,lt⟩
    exact ⟨hf,a,((mem t a).mp ha).2.1,lt⟩
  have step (k l : ℕ) (kp : l ≤ k) (lp : 0 < l) (low : k*N ≤ 6*l*(N-B)) :
      (k-l)^4 * R ≤ k^4 * quiet F z w (L.flatMap K) := by
    have bound (t : P) (ht : t ∈ L) :
        (k-l)*R ≤ k * quiet F z w (K t) := by
      obtain ⟨alt,wt⟩ := alts t ht
      have u : 9 * anySuccessor F t w * (N-B) < N*N := outside_bound F full alt wt
      have lt : k * anySuccessor F t w < l*R := by
        apply lt_of_mul_lt_mul_right _ (Nat.zero_le N)
        nlinarith only [Nat.mul_le_mul_right (anySuccessor F t w) low,
          Nat.mul_le_mul_right (l*N) win.le,Nat.mul_lt_mul_of_pos_left u lp]
      have eq : k-l+l = k := by omega
      nlinarith only [Nat.mul_le_mul_left k (cost t ht),lt,congrArg (fun x => x*R) eq]
    have h := block_power F full pref K [] (k-l) k (by omega) 4 L len bound
    simpa only [List.append_nil,show quiet F z w [] = R by simp [quiet,R,earlyMass]] using h
  have h1 := step 4 1 (by decide) (by decide) (by omega)
  norm_num at h1
  have h2 := step 21 4 (by decide) (by decide) (by omega)
  norm_num at h2
  have h3 := step 57 10 (by decide) (by decide) (by omega)
  norm_num at h3
  change 100 * B < 3 * N ∧ 100 * R < 69 * N
  omega

theorem four_group_escape (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {p z w : P} (pz : p < z) (pw : Preferred F p w) (zw : Preferred F z w)
    (L : List P) (len : L.length ≤ 4)
    (alts : ∀ t ∈ L, Alternative z t ∧ Ahead F w t)
    (cover : ∀ a, z < a → ¬w ≤ a → ∃ t ∈ L, t < a)
    (M : List P) (ml : M.length ≤ 5)
    (late : ∀ t ∈ M, t ≠ w ∧ Ahead F w t) :
    ∃ u, p < u ∧ ¬w ≤ u ∧ ¬z ≤ u ∧ ∀ t ∈ M, ¬t ≤ u := by
  classical
  let _ := Fintype.ofFinite P
  obtain ⟨small,low⟩ := four_group_limit F full zw L len alts cover
  have big : 97 * F.ncard < 100 * earlyMass F p w := by
    have h : earlyMass F w p ≤ {f ∈ F | Blocked f w z}.ncard := by
      refine Set.ncard_le_ncard ?_ ((ExactOrderRank.family_finite F full).subset fun _ h => h.1)
      exact fun _ h => ⟨h.1,.inr ⟨p,pz,h.2.le⟩⟩
    have sp := split_count F full (show p ≠ w from fun e => pw.1 e.le)
    unfold earlyMass at h ⊢
    omega
  have bound (t : P) (ht : t ∈ M) :
      13 * earlyMass F p w ≤ 20 * quiet F p w [t] := by
    obtain ⟨ne,lt⟩ := late t ht
    have sp := split_count F full ne.symm
    have eq := quiet_cost F full p w [t] (by simpa using ne)
    simp only [List.mem_singleton,exists_eq_left] at eq
    unfold Ahead at lt
    unfold earlyMass at eq big ⊢
    omega
  have h := block_power F full pw (fun t => [t]) [z] 13 20 (by decide) 5 M ml bound
  have simpM : M.flatMap (fun t => [t]) = M := by
    suffices ∀ l : List P, l.flatMap (fun t => [t]) = l from this M
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => simp [ih]
  rw [simpM] at h
  by_contra! miss
  let J := (Finset.univ.filter (fun a => p < a ∧ ¬w ≤ a)).toList
  have mem (a : P) : a ∈ J ↔ p < a ∧ ¬w ≤ a := by simp [J]
  have eq := reserve_eq F full pw J (fun a ha => ((mem a).mp ha).1)
    (fun a pa wa => ⟨a,(mem a).mpr ⟨pa,wa⟩,le_rfl⟩)
  have sub : quiet F p w (M ++ [z]) ≤ reserve F p w := by
    rw [eq]
    refine Set.ncard_le_ncard ?_ ((ExactOrderRank.family_finite F full).subset fun _ h => h.1)
    rintro f ⟨hf,fp,fw⟩
    refine ⟨hf,fp,?_⟩
    intro u hu
    obtain ⟨pu,wu⟩ := (mem u).mp hu
    by_cases zu : z ≤ u
    · exact lt_of_lt_of_le (fw z (by simp)) (f.monotone zu)
    obtain ⟨a,ha,le⟩ := miss u pu wu zu
    exact lt_of_lt_of_le (fw a (List.mem_append.mpr (.inl ha))) (f.monotone le)
  have s := quiet_single F full pz zw.2.1
  norm_num at h
  unfold reserve earlyMass at sub
  unfold earlyMass at big low
  omega

private theorem find_alternative {z u : P} (uz : ¬u ≤ z) (mid : ∀ a, z ≤ a → a ≤ u → ¬a ≤ z → False) :
    ∃ t, Alternative z t ∧ t ≤ u := by
  let S := {a | a ≤ u ∧ ¬a ≤ z}
  obtain ⟨t,ht⟩ := S.toFinite.exists_minimal ⟨u,le_rfl,uz⟩
  have nz : ¬z ≤ t := fun h => mid _ h ht.1.1 ht.1.2
  refine ⟨t,⟨ht.1.2,nz,?_⟩,ht.1.1⟩
  intro p pt
  have le : p ≤ z := Classical.byContradiction (fun h =>
    pt.not_ge (ht.2 ⟨pt.le.trans ht.1.1,h⟩ pt.le))
  exact lt_of_le_of_ne le (fun e => nz (e.ge.trans pt.le))

theorem principal_frontier (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (no : ¬HasBalance F) {z w : P} (zw : Preferred F z w)
    (mw : ∀ p, ¬p < w)
    (top : ∀ t, Preferred F t w → t ≤ z)
    (nonmin : ∃ p, p < z)
    (few : {t | Alternative z t ∧ t ≠ w}.ncard ≤ 4) :
    ∃ c, z ⋖ c ∧ ¬w ≤ c ∧ ∀ p, p < c → p ≤ z := by
  classical
  let _ := Fintype.ofFinite P
  let S := {t | Alternative z t ∧ t ≠ w}
  let L := S.toFinite.toFinset.toList
  have len : L.length ≤ 4 := by
    have eq : L.length = S.ncard := by simp [L,Set.ncard_eq_toFinset_card _ S.toFinite]
    exact eq.le.trans few
  have mem (t : P) : t ∈ L ↔ Alternative z t ∧ t ≠ w := by simp [L,S]
  have alts (t : P) (ht : t ∈ L) : Alternative z t ∧ Ahead F w t := by
    obtain ⟨a,ne⟩ := (mem t).mp ht
    refine ⟨a,?_⟩
    rcases ahead_total F full no ne with tw|wt
    · have nw : ¬w ≤ t := by
        intro le
        have h := ahead_strict F full (lt_of_le_of_ne le ne.symm)
        exact ahead_irrefl F w (ahead_trans (ExactOrderRank.family_finite F full)
          no (order_family_positive F full) h tw)
      exact (a.1 (top t ⟨fun h => mw t (lt_of_le_of_ne h ne),nw,
        fun p hp => (mw p hp).elim,tw⟩)).elim
    · exact wt
  obtain ⟨p,hp⟩ := (Set.Iio z).toFinite.exists_maximal nonmin
  have pz : p ⋖ z := ⟨hp.1,fun t pt tz => pt.not_ge (hp.2 tz pt.le)⟩
  have pw : Preferred F p w := by
    have ne : p ≠ w := fun e => zw.2.1 (e.ge.trans pz.1.le)
    exact ⟨fun h => mw p (lt_of_le_of_ne h ne),fun h => zw.2.1 (h.trans pz.1.le),
      fun t ht => (mw t ht).elim, ahead_trans (ExactOrderRank.family_finite F full)
        no (order_family_positive F full) (ahead_strict F full pz.1) zw.2.2.2⟩
  by_contra! impure
  have cover (a : P) (za : z < a) (wa : ¬w ≤ a) : ∃ t ∈ L, t < a := by
    obtain ⟨c,hc⟩ := (Set.Ioc z a).toFinite.exists_minimal ⟨a,za,le_rfl⟩
    have zc : z ⋖ c := ⟨hc.1.1,fun i zi ic => ic.not_ge (hc.2 ⟨zi,ic.le.trans hc.1.2⟩ ic.le)⟩
    obtain ⟨v,vc,vz⟩ := impure c zc (fun e => wa (e.trans hc.1.2))
    obtain ⟨t,alt,tv⟩ := find_alternative vz (fun i zi iv iz =>
      zc.2 (lt_of_le_of_ne zi (fun e => iz e.ge)) (lt_of_le_of_lt iv vc))
    have ta := lt_of_le_of_lt tv (lt_of_lt_of_le vc hc.1.2)
    exact ⟨t,(mem t).mpr ⟨alt,fun e => wa (e.ge.trans ta.le)⟩,ta⟩
  obtain ⟨u,pu,wu,zu,miss⟩ := four_group_escape F full pz.1 pw zw L len alts cover L
    (by omega) (fun t ht => ⟨((mem t).mp ht).2,(alts t ht).2⟩)
  have uz : ¬u ≤ z := fun e => pz.2 pu (lt_of_le_of_ne e (fun h => zu h.ge))
  obtain ⟨t,alt,tu⟩ := find_alternative uz (fun i zi iu _ => zu (zi.trans iu))
  have tl := (mem t).mpr ⟨alt,fun e => wu (e.ge.trans tu)⟩
  exact miss t tl tu

def EndFork (F : Set (P →o ℕ)) (w z : P) : Prop :=
  Preferred F z w ∧ (∃ a b, z ⋖ a ∧ z ⋖ b ∧ a ≠ b ∧ ¬w ≤ a ∧ ¬w ≤ b) ∧
  ∀ c, z < c → ¬w ≤ c → 3 * earlyMass F c w < F.ncard

theorem minimum_fork_dichotomy (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (two_min : Set.ncard {m : P | ∀ y : P, ¬ y < m} = 2) :
    HasBalance F ∨ ∃ x w, (∀ p, ¬p < x) ∧ (∀ p, ¬p < w) ∧ Preferred F x w ∧
      ((∃ y z, EndFork F w y ∧ EndFork F w z ∧ ¬y ≤ z ∧ ¬z ≤ y) ∨
       (∃ z, EndFork F w z ∧ (∀ t, Preferred F t w → t ≤ z) ∧
         ((∃ c, z ⋖ c ∧ ¬w ≤ c ∧ ∀ p, p < c → p ≤ z) ∨
           5 ≤ {t | Alternative z t ∧ t ≠ w}.ncard))) := by
  classical
  by_cases no : HasBalance F
  · exact .inl no
  obtain ⟨x,w,_,mx,mw,xw,_⟩ := two_minimum_alternative F full two_min no
  refine .inr ⟨x,w,mx,mw,xw,?_⟩
  obtain ⟨z,a,b,_,zw,za,zb,ab,wa,wb,late⟩ := terminal_pair F full no xw
  have fork : EndFork F w z := ⟨zw,⟨a,b,za,zb,ab,wa,wb⟩,late⟩
  by_cases top : ∀ t, Preferred F t w → t ≤ z
  · refine .inr ⟨z,fork,top,?_⟩
    by_cases few : {t | Alternative z t ∧ t ≠ w}.ncard ≤ 4
    · left
      by_cases nz : ∃ p, p < z
      · exact principal_frontier F full no zw mw top nz few
      push Not at nz
      refine ⟨a,za,wa,?_⟩
      intro p pa
      by_contra pz
      obtain ⟨t,alt,tp⟩ := find_alternative pz (fun i zi ip iz =>
        za.2 (lt_of_le_of_ne zi (fun e => iz e.ge)) (lt_of_le_of_lt ip pa))
      let D := {m : P | ∀ v, ¬v < m}
      have sub : ({z,w} : Set P) ⊆ D := Set.insert_subset nz (Set.singleton_subset_iff.mpr mw)
      have eq : ({z,w} : Set P) = D := Set.eq_of_subset_of_ncard_le sub (by
        have diff : z ≠ w := fun e => zw.1 e.le
        rw [Set.ncard_pair diff]
        exact two_min.le)
      have h : t ∈ D := fun v vt => nz v (alt.2.2 v vt)
      rw [← eq,Set.mem_insert_iff,Set.mem_singleton_iff] at h
      rcases h with h|h
      · exact alt.1 h.le
      · exact wa (h.ge.trans (tp.trans pa.le))
    · right; omega
  · push Not at top
    obtain ⟨t,tw,tz⟩ := top
    obtain ⟨y,c,d,ty,yw,yc,yd,cd,wc,wd,yl⟩ := terminal_pair F full no tw
    have yz : ¬y ≤ z := fun le => tz (ty.trans le)
    have zy : ¬z ≤ y := by
      intro le
      have h : 3 * earlyMass F y w < F.ncard := late y (lt_of_le_of_ne le
        (fun e => yz e.ge)) yw.2.1
      have : 2 * F.ncard < 3 * earlyMass F y w := yw.2.2.2
      omega
    exact .inl ⟨y,z,⟨yw,⟨c,d,yc,yd,cd,wc,wd⟩,yl⟩,fork,yz,zy⟩

end MinimumFrontier

namespace MinimumFrontier

variable {P : Type} [PartialOrder P] [Finite P]

private theorem twin_anchor_arith {N R A B Q h : ℕ}
    (hw : 2*N < 3*R) (g1 : 3*R ≤ 4*A) (g2 : R ≤ 2*B)
    (prod : A*B ≤ Q*R) (hs : h ≤ 5)
    (tail : (h+1)*Q ≤ (h-1)*(N-R)) : False := by
  have pq : 3*R ≤ 8*Q := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < R by omega)
    nlinarith only [Nat.mul_le_mul g1 g2,prod]
  have cases_h : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨ h = 5 := by omega
  rcases cases_h with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

private theorem twin_peel {α : Type} (L : List α) (a : α)
    (al : a ∈ L) (size : L.length ≤ 2) :
    ∃ M : List α, M.length ≤ 1 ∧ (∀ t ∈ M, t ∈ L) ∧ ∀ t ∈ L, t = a ∨ t ∈ M := by
  match L with
  | [] => simp at al
  | [i] =>
    have e : a = i := by simpa using al
    exact ⟨[],by simp,by simp,by simp [e]⟩
  | [i,j] =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at al
    rcases al with rfl|rfl
    · exact ⟨[j],by simp,by simp,by simp⟩
    · exact ⟨[i],by simp,by simp,by simp [or_comm]⟩
  | _::_::_::_ => simp only [List.length_cons] at size; omega

private theorem twin_must_dominate (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {x y z w : P} (mw : ∀ a, a ≤ w → a = w) (py : Preferred F y w) (pz : Preferred F z w)
    (xz : x < z) (yz : ¬y ≤ z) (dy : Set.Iio y = {x}) (dz : Set.Iio z = {x})
    (L : List P) (size : L.length ≤ 2)
    (late : ∀ a ∈ L, w ≠ a ∧ 3 * {f ∈ F | f a < f w}.ncard < F.ncard)
    (cover : ∀ a, ¬w ≤ a → (a ≤ y ∨ a ≤ z) ∨ ∃ b ∈ L, b ≤ a) :
    ∀ t ∈ L, y ≤ t := by
  classical
  let _ := Fintype.ofFinite P
  by_contra! bad
  let T : Set P := {t | t ∈ L ∧ ¬y ≤ t}
  obtain ⟨a,ha⟩ := T.toFinite.exists_minimal bad
  have al : a ∈ L := ha.1.1
  have ya : ¬y ≤ a := ha.1.2
  obtain ⟨M,ml,incl,other⟩ := twin_peel L a al size
  have au : 6 * anySuccessor F a w < F.ncard := by
    have l : 3 * earlyMass F a w < F.ncard := (late a al).2
    have sub : anySuccessor F a w ≤ earlyMass F a w := by
      refine Set.ncard_le_ncard ?_ ((ExactOrderRank.family_finite F full).subset fun _ h => h.1)
      rintro f ⟨hf,u,aju,uw⟩
      exact ⟨hf,lt_of_le_of_lt (f.monotone aju.le) uw⟩
    by_cases wa : w ≤ a
    · have zero : {f ∈ F | f a < f w} = ∅ := by
        ext f
        exact iff_of_false (fun h => h.2.not_ge (f.monotone wa)) (Set.notMem_empty _)
      unfold earlyMass at sub l
      rw [zero,Set.ncard_empty] at sub l
      omega
    have na : ¬a ≤ w := fun e => (late a al).1 (mw a e).symm
    have par (p : P) (pa : p < a) : p ≤ z ∨ p < w := by
      rcases cover p (fun h => wa (h.trans pa.le)) with (h|h)|⟨t,ht,tp⟩
      · have lt := lt_of_le_of_ne h (fun e => ya (e.ge.trans pa.le))
        have e : p ∈ Set.Iio y := lt
        rw [dy,Set.mem_singleton_iff] at e
        exact .inl (e.le.trans xz.le)
      · exact .inl h
      · have ta := lt_of_le_of_lt tp pa
        exact (ta.not_ge (ha.2 ⟨ht,fun h => ya (h.trans ta.le)⟩ ta.le)).elim
    have s := link_square F full na par
    have d : 2*F.ncard < 3*earlyMass F z w := pz.2.2.2
    have t := guard_arithmetic (B := 0) s sub l (by omega)
    omega
  let G := (Finset.univ.filter (fun u => a < u)).toList
  have gm (u : P) : u ∈ G ↔ a < u := by simp [G]
  have aw : a ≠ w := (late a al).1.symm
  have ga : ∀ t ∈ G, t ≠ w := fun t ht e => aw (mw a (((gm t).mp ht).le.trans e.le))
  have qa : 3*earlyMass F y w ≤ 4*quiet F y w G := by
    have e := quiet_cost F full y w G ga
    have k : {f ∈ F | ∃ t ∈ G, f t < f w}.ncard ≤ anySuccessor F a w := by
      refine Set.ncard_le_ncard ?_ ((ExactOrderRank.family_finite F full).subset fun _ h => h.1)
      rintro f ⟨hf,t,ht,h⟩
      exact ⟨hf,t,(gm t).mp ht,h⟩
    have r : 2*F.ncard < 3*earlyMass F y w := py.2.2.2
    omega
  have qb : earlyMass F y w ≤ 2*quiet F y w M := by
    have h := quiet_power F full py M 2 1 (by
      intro b hb
      obtain ⟨wb,l⟩ := late b (incl b hb)
      have e := quiet_cost F full y w [b] (by simpa using wb.symm)
      simp only [List.mem_singleton,exists_eq_left] at e
      unfold earlyMass at e
      have r := py.2.2.2
      omega)
    rw [one_pow,one_mul] at h
    have p : 2^M.length ≤ 2 := Nat.pow_le_pow_right (by decide : 0 < 2) ml
    exact h.trans (Nat.mul_le_mul_right _ p)
  let S : Set P := {x,y,z,a}
  have small : S.ncard + 1 ≤ 5 := by
    have h1 := Set.ncard_insert_le x ({y,z,a} : Set P)
    have h2 := Set.ncard_insert_le y ({z,a} : Set P)
    have h3 := Set.ncard_insert_le z ({a} : Set P)
    rw [Set.ncard_singleton] at h3
    unfold S
    omega
  have escape (u : P) (wu : ¬w ≤ u) (nu : ¬u ≤ y) (nz : ¬u ≤ z) (ne : u ≠ a) :
      ∃ b ∈ G ++ M, b ≤ u := by
    obtain ⟨b,hb,bu⟩ := (cover u wu).resolve_left (fun h => h.elim nu nz)
    rcases other b hb with h|h
    · have lt := lt_of_le_of_ne (h.ge.trans bu) ne.symm
      exact ⟨u,List.mem_append.mpr (.inl ((gm u).mpr lt)),le_rfl⟩
    exact ⟨b,List.mem_append.mpr (.inr h),bu⟩
  have tail := restricted_comparison F full mw py.1 S (G ++ M)
    (by rw [dy]; simp [S])
    (by
      intro u hu
      rcases List.mem_append.mp hu with hg|hm
      · exact (ga u hg).symm
      · exact (late u (incl u hm)).1)
    (by
      intro u wu
      by_cases hu : u ∈ S
      · exact .inl hu
      right
      apply escape u wu
      · intro uy
        rcases uy.eq_or_lt with e|e
        · exact hu (by simp [S,e])
        have k : u ∈ Set.Iio y := e
        rw [dy,Set.mem_singleton_iff] at k
        exact hu (by simp [S,k])
      · intro uz
        rcases uz.eq_or_lt with e|e
        · exact hu (by simp [S,e])
        have k : u ∈ Set.Iio z := e
        rw [dz,Set.mem_singleton_iff] at k
        exact hu (by simp [S,k])
      · exact fun e => hu (by simp [S,e]))
    (by
      intro u yu wu
      exact escape u wu yu.not_ge (fun h => yz (yu.le.trans h)) (fun e => ya (yu.le.trans e.le)))
  dsimp only at tail
  rw [dy,Set.ncard_singleton] at tail
  exact twin_anchor_arith py.2.2.2 qa qb (group_quiet_step F full y w G M) small tail

private theorem twin_common_successors (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {i j w : P} (ij : Preferred F i j) (jw : Preferred F j w)
    (link : ∀ u, i < u → ¬w ≤ u → j ≤ u) : False := by
  classical
  let _ := Fintype.ofFinite P
  have small : {f ∈ F | Blocked f i j}.ncard ≤ {f ∈ F | f w < f j}.ncard := by
    refine Set.ncard_le_ncard ?_ ((ExactOrderRank.family_finite F full).subset fun _ h => h.1)
    rintro f ⟨hf,hit⟩
    have st {k l : P} (kl : k < l) : f k < f l :=
      lt_of_le_of_ne (f.monotone kl.le) (fun e => kl.ne (ExactOrderRank.range_injective ((full f).mp hf) e))
    rcases hit with ⟨u,iu,uj⟩|⟨u,uj,iu⟩
    · have lt := lt_of_le_of_ne uj (fun e =>
        ij.1 (iu.le.trans (ExactOrderRank.range_injective ((full f).mp hf) e).le))
      by_cases wu : w ≤ u
      · exact ⟨hf,lt_of_le_of_lt (f.monotone wu) lt⟩
      exact (lt.not_ge (f.monotone (link u iu wu))).elim
    · exact ((st (ij.2.2.1 u uj)).not_ge iu).elim
  have h := split_count F full (show i ≠ j from fun e => ij.1 e.le)
  have t := split_count F full (show j ≠ w from fun e => jw.1 e.le)
  have ex := exchange_identity F full i j
  have u := ij.2.2.2
  have v := jw.2.2.2
  omega

theorem two_anchor_escape (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (no : ¬HasBalance F) {x y z w : P}
    (mw : ∀ a, a ≤ w → a = w) (py : Preferred F y w) (pz : Preferred F z w)
    (xy : x < y) (xz : x < z) (yz : ¬y ≤ z) (zy : ¬z ≤ y)
    (L : List P)
    (late : ∀ a ∈ L, w ≠ a ∧ 3 * {f ∈ F | f a < f w}.ncard < F.ncard)
    (cover : ∀ a, ¬w ≤ a → (a ≤ y ∨ a ≤ z) ∨ ∃ b ∈ L, b ≤ a) :
    3 ≤ L.length := by
  classical
  let _ := Fintype.ofFinite P
  by_contra! bad
  have size : L.length ≤ 2 := by omega
  obtain ⟨dy,dz⟩ := two_anchor_delay F full mw py pz xy xz yz zy L size late cover
  have h1 := twin_must_dominate F full mw py pz xz yz dy dz L size late cover
  have h2 := twin_must_dominate F full mw pz py xy zy dz dy L size late
    (fun u hu => (cover u hu).imp Or.symm id)
  have same (t : P) : t < y ↔ t < z := by
    change t ∈ Set.Iio y ↔ t ∈ Set.Iio z
    rw [dy,dz]
  rcases preferred_of_twins F full (order_family_positive F full) no
      (show y ≠ z from fun e => yz e.le) same with h|h
  · apply twin_common_successors F full h pz
    intro u yu wu
    obtain ⟨b,hb,bu⟩ := (cover u wu).resolve_left (fun e =>
      e.elim yu.not_ge (fun t => yz (yu.le.trans t)))
    exact (h2 b hb).trans bu
  · apply twin_common_successors F full h py
    intro u zu wu
    obtain ⟨b,hb,bu⟩ := (cover u wu).resolve_left (fun e =>
      e.elim (fun t => zy (zu.le.trans t)) zu.not_ge)
    exact (h1 b hb).trans bu

end MinimumFrontier

namespace MinimumFrontier

open LaterMinimumChain

variable {P : Type} [PartialOrder P] [Finite P]

omit [PartialOrder P] [Finite P] in
set_option maxHeartbeats 1000000 in
private theorem two_rivals_score (K : List (P → ℕ)) (w z : P) (d : ℕ) (L : List P)
    (score : ∀ r ∈ K, r w ≤ d+1 + (if before z w r then 1 else 0) +
      L.countP (fun t => before t w r)) :
    3 * K.countP (fun r => decide (d < r w)) ≤
      3*K.countP (atRank w (d+1)) + 2*K.countP (atRank w (d+2)) +
      K.countP (atRank w (d+3)) + K.countP (before z w) +
      (L.map (fun t => K.countP (before t w))).sum := by
  rw [commute_counts K L (fun t => before t w)]
  induction K with
  | nil => simp
  | cons r K ih =>
    have h := score r (by simp)
    have i := ih (fun v hv => score v (List.mem_cons_of_mem _ hv))
    simp only [List.countP_cons, List.map_cons, List.sum_cons, atRank, decide_eq_true_eq]
    split_ifs at h ⊢ <;> omega

omit [PartialOrder P] [Finite P] in
set_option maxHeartbeats 2000000 in
private theorem five_rivals_score (K : List (P → ℕ)) (w z : P) (d : ℕ) (L : List P)
    (score : ∀ r ∈ K, r w ≤ d+1 + (if before z w r then 1 else 0) +
      L.countP (fun t => before t w r)) :
    5 * K.countP (fun r => decide (d < r w)) ≤
      5*K.countP (atRank w (d+1)) + 4*K.countP (atRank w (d+2)) +
      3*K.countP (atRank w (d+3)) + 2*K.countP (atRank w (d+4)) +
      K.countP (atRank w (d+5)) + K.countP (before z w) +
      (L.map (fun t => K.countP (before t w))).sum := by
  rw [commute_counts K L (fun t => before t w)]
  induction K with
  | nil => simp
  | cons r K ih =>
    have h := score r (by simp)
    have i := ih (fun v hv => score v (List.mem_cons_of_mem _ hv))
    simp only [List.countP_cons, List.map_cons, List.sum_cons, atRank, decide_eq_true_eq]
    split_ifs at h ⊢ <;> omega

set_option maxHeartbeats 1200000 in
theorem rival_scores (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {x z w : P} (xz : x < z) (mw : ∀ p, p ≤ w → p = w) (zw : ¬z ≤ w)
    (L G : List P) (ndL : L.Nodup)
    (late : ∀ t ∈ L, ¬t ≤ z ∧ t ≠ w ∧ Ahead F w t)
    (away : ∀ a ∈ G, w ≠ a)
    (cv : ∀ a, ¬w ≤ a → a ≤ z ∨ a ∈ L ∨ ∃ e ∈ G, e ≤ a)
    (hit : ∀ a, z < a → ¬w ≤ a → ∃ e ∈ G, e ≤ a)
    (small : 6*{f ∈ F | Blocked f w z}.ncard ≤ F.ncard) :
    (L.length ≤ 2 → 17*quiet F z w G ≤ 30*{f ∈ F | Blocked f w z}.ncard) ∧
    (L.length = 5 → (L.map (fun t => quiet F x w (t::G))).sum ≤
      15*{f ∈ F | Blocked f w z}.ncard + quiet F z w G) := by
  classical
  let _ := Fintype.ofFinite P
  let B := {f ∈ F | Blocked f w z}.ncard
  let N := F.ncard
  let J := earlyMass F x w
  have jb : N ≤ J+B := by
    have ne : x ≠ w := by
      intro e
      have h : B = N := by
        unfold B N
        congr 1
        ext f
        exact ⟨fun hf => hf.1,fun hf => ⟨hf,.inr ⟨x,xz,by rw [e]⟩⟩⟩
      have pos : 0 < N := order_family_positive F full
      change 6*B ≤ N at small
      omega
    have sw := split_count F full ne
    have rev : earlyMass F w x ≤ B :=
      Set.ncard_le_ncard (fun _ h => ⟨h.1,.inr ⟨x,xz,h.2.le⟩⟩)
        ((ExactOrderRank.family_finite F full).subset fun _ h => h.1)
    unfold J N
    unfold earlyMass at rev ⊢
    omega
  change 6*B ≤ N at small
  obtain ⟨E,nd,en,_,ev⟩ := ExactOrderRank.enumerate_order_homs F full
  let D := (Set.Iio z).toFinite.toFinset.toList
  have dn : D.Nodup := Finset.nodup_toList _
  have below (p : P) (hp : p ∈ D) : p < z := by simpa [D] using hp
  have dp : 0 < D.length := List.length_pos_of_mem (show x ∈ D by simpa [D] using xz)
  let keep (r : P → ℕ) := !exitsBefore w G r
  let K := E.filter keep
  let T := K.countP (fun r => decide (D.length < r w))
  let A := K.countP (atRank w 1)
  have mono (j : ℕ) (hj : 1 ≤ j) : K.countP (atRank w j) ≤ A :=
    no_exit_rank_count_mono E nd en mw G le_rfl hj
  have cap : K.countP (fun r => decide (r w ≤ D.length)) ≤ B := by
    refine le_trans (b := E.countP (fun r => decide (r w ≤ D.length))) ?_ ?_
    · unfold K
      rw [List.countP_filter]
      exact List.countP_mono_left (fun r _ h => (Bool.and_eq_true _ _ |>.mp h).1)
    rw [ev]
    apply Set.ncard_le_ncard _ ((ExactOrderRank.family_finite F full).subset fun _ h => h.1)
    rintro f ⟨hf,h⟩
    have hr : f w ≤ D.length := of_decide_eq_true h
    refine ⟨hf,.inr ?_⟩
    by_contra! bad
    have inj := ExactOrderRank.range_injective ((full f).mp hf)
    have lo (p : P) : 1 ≤ f p := by
      have h : f p ∈ Set.range f := ⟨p,rfl⟩
      rw [(full f).mp hf] at h
      exact h.1
    let times := D.map (fun p => f p - 1)
    have nt : times.Nodup := nodup_map_of_injOn _ dn fun i _ j _ e =>
      inj (by have hi := lo i; have hj := lo j; omega)
    have sub : times ⊆ List.range (f w - 1) := by
      intro k hk
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hk
      have lt := bad p (below p hp)
      have lp := lo p
      exact List.mem_range.mpr (by omega)
    have hh := nt.length_le_of_subset sub
    simp [times] at hh
    omega
  have ab : A ≤ B := by
    refine le_trans ?_ cap
    unfold A
    exact List.countP_mono_left (fun r _ h =>
    show decide (r w ≤ D.length) = true by
      have : r w = 1 := by simpa [atRank] using h
      rw [this]; exact decide_eq_true dp)
  have size : K.length ≤ T + B := by
    have eq : K.length = T + K.countP (fun r => decide (r w ≤ D.length)) := by
      unfold T
      generalize K = M
      induction M with
      | nil => simp
      | cons a M ih =>
        simp only [List.length_cons,List.countP_cons,decide_eq_true_eq]
        split_ifs <;> omega
    omega
  have convertQ (p : P) (H : List P) (awayH : ∀ a ∈ H, w ≠ a) :
      (E.filter (fun r => !exitsBefore w H r)).countP (before p w) = quiet F p w H := by
    rw [List.countP_filter,ev]
    unfold quiet
    congr 1
    ext f
    simp only [Set.mem_ofPred_eq]
    refine and_congr_right fun hf => ?_
    have ne (a : P) (ha : a ∈ H) : f w ≠ f a :=
      fun e => awayH a ha (ExactOrderRank.range_injective ((full f).mp hf) e)
    simp [exitsBefore,before]
    grind
  have q : K.countP (before z w) = quiet F z w G := convertQ _ _ away
  have pair : 2 * K.countP (before z w) ≤ T := quiet_tail_pair E nd en mw zw D G dn below hit
  have ub (t : P) (ht : t ∈ L) : K.countP (before t w) + A + quiet F x w (t::G) ≤ K.length := by
      have ne := (late t ht).2.1
      rw [← convertQ x (t::G) (by simp [ne.symm]; exact away)]
      let U (r : P → ℕ) := !exitsBefore w (t::G) r
      change K.countP (before t w) + K.countP (atRank w 1) +
        (E.filter U).countP (before x w) ≤ K.length
      unfold K
      have valid (r : P → ℕ) (h : r ∈ E) := (en r).mp h
      rw [List.countP_filter,List.countP_filter,List.countP_filter,← List.countP_eq_length_filter]
      suffices aux : ∀ M : List (P → ℕ), (∀ r ∈ M, 1 ≤ r t ∧ 1 ≤ r x) →
          M.countP (fun r => before t w r && keep r) + M.countP (fun r => atRank w 1 r && keep r) +
          M.countP (fun r => before x w r && U r) ≤ M.countP keep by
        exact aux E (fun r hr => ⟨((valid r hr).bounds t).1,((valid r hr).bounds x).1⟩)
      intro M
      induction M with
      | nil => simp
      | cons r M ih =>
        intro v
        have vr := v r (by simp)
        have i := ih (fun a ha => v a (List.mem_cons_of_mem _ ha))
        have e : U r = (!(before t w r) && keep r) := by simp [U,keep,exitsBefore]
        have alone : ¬(before t w r = true ∧ atRank w 1 r = true) := by
          simp [before,atRank]; omega
        have opp : ¬(atRank w 1 r = true ∧ before x w r = true) := by
          simp [before,atRank]; omega
        simp only [List.countP_cons, e, Bool.and_eq_true]
        cases ht' : before t w r <;> cases hx' : before x w r <;>
          cases hw' : atRank w 1 r <;> cases hk' : keep r <;>
          simp [ht',hx',hw'] at alone opp ⊢ <;> omega
  have indiv (t : P) (ht : t ∈ L) :
      5*K.countP (before t w) + 5*A ≤ 2*T + 5*B := by
    obtain ⟨_,ne,wt⟩ := late t ht
    have sp := split_count F full ne.symm
    have cost := quiet_cost F full x w [t] (by simpa using ne)
    simp only [List.mem_singleton,exists_eq_left] at cost
    have step : 3*J ≤ 5*quiet F x w [t] := by
      unfold Ahead at wt
      unfold N at jb small
      unfold J at jb ⊢
      unfold earlyMass at cost jb ⊢
      omega
    have fkg : 3*quiet F x w G ≤ 5*quiet F x w (t::G) := by
      have pos : 0 < J := by have h : 0 < N := order_family_positive F full; omega
      apply Nat.le_of_mul_le_mul_right _ pos
      have h : quiet F x w [t] * quiet F x w G ≤ quiet F x w (t::G)*J :=
        group_quiet_step F full x w [t] G
      nlinarith only [h,Nat.mul_le_mul_right (quiet F x w G) step]
    have low : K.length ≤ quiet F x w G + B := by
      rw [← convertQ x G away]
      have h := countP_add_le_ambient E keep (before x w) (fun _ => true)
        (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      have e : E.countP (before x w) = J := by
        rw [ev]
        simp [J,earlyMass,before]
      have n : E.length = N := by
        have e' := ev (fun _ => true)
        simpa [N] using e'
      have h' : K.length + E.countP (before x w) ≤ E.length + K.countP (before x w) := by
        simpa [K,List.countP_filter,← List.countP_eq_length_filter,Bool.and_comm] using h
      change K.length ≤ K.countP (before x w) + B
      omega
    have hu := ub t ht
    omega
  have ndc : (z :: (D ++ L)).Nodup := by
    rw [List.nodup_cons,List.nodup_append]
    refine ⟨?_,dn,ndL,?_⟩
    · intro h
      rcases List.mem_append.mp h with hd|hl
      · exact lt_irrefl _ (below z hd)
      · exact (late z hl).1 le_rfl
    · exact fun p hp q hq eq => (late q hq).1 (eq ▸ (below p hp).le)
  have cover (a : P) (ha : ¬ w ≤ a) : a ∈ z :: (D ++ L) ∨ ∃ e ∈ G, e ≤ a := by
    rcases cv a ha with az|al|ag
    · rcases az.eq_or_lt with e|lt
      · exact .inl (by simp [e])
      · exact .inl (by simp [D,lt])
    · exact .inl (by simp [al])
    · exact .inr ag
  have per : ∀ r ∈ K, r w ≤ D.length+1 + (if before z w r then 1 else 0) +
      L.countP (fun t => before t w r) := by
    intro r hr
    obtain ⟨he,hk⟩ := List.mem_filter.mp hr
    have h := no_exit_before_cut_score ((en r).mp he) _ G ndc cover hk
    have le := List.countP_le_length (l := D) (p := fun t => before t w r)
    simp only [List.countP_cons,List.countP_append] at h
    omega
  have a1 := mono (D.length+1) (by omega)
  have a2 := mono (D.length+2) (by omega)
  have a3 := mono (D.length+3) (by omega)
  constructor
  · intro len
    have score := two_rivals_score K w z D.length L per
    have sum : 5*(L.map (fun t => K.countP (before t w))).sum + 10*A ≤ 4*T + 10*B := by
      have bound : ∀ M : List P, M ⊆ L → M.length ≤ 2 →
          5*(M.map (fun t => K.countP (before t w))).sum + 10*A ≤ 4*T + 10*B := by
        rintro (_|⟨a,_|⟨b,_|⟨c,M⟩⟩⟩) sub ll
        · simp; omega
        · have ha := indiv a (sub (by simp))
          simp; omega
        · have ha := indiv a (sub (by simp))
          have hb := indiv b (sub (by simp))
          simp; omega
        · simp at ll
      exact bound L (fun _ h => h) len
    change 17*quiet F z w G ≤ 30*B
    unfold T at pair sum
    omega
  · intro len
    have score := five_rivals_score K w z D.length L per
    have a4 := mono (D.length+4) (by omega)
    have a5 := mono (D.length+5) (by omega)
    have both (M : List P) (sub : M ⊆ L) :
        (M.map (fun t => K.countP (before t w))).sum + M.length*A +
        (M.map (fun t => quiet F x w (t::G))).sum ≤ M.length*K.length := by
      induction M with
      | nil => simp
      | cons t M ih =>
        have i := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
        have h := ub t (sub (by simp))
        simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.succ_mul]
        omega
    have all := both L (fun _ h => h)
    rw [len] at all
    unfold T at size
    change _ ≤ 15*B + quiet F z w G
    omega

end MinimumFrontier

namespace MinimumFrontier

variable {P : Type} [PartialOrder P] [Finite P]

private theorem group_cut (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {z w : P} (pref : Preferred F z w)
    (base L : List P) (n : ℕ) (len : L.length ≤ n)
    (ba : ∀ a ∈ base, z < a ∧ ¬w ≤ a)
    (alts : ∀ t ∈ L, Alternative z t ∧ Ahead F w t)
    (cv : ∀ a, ¬w ≤ a → a ≤ z ∨ a ∈ L ∨ (∃ b ∈ base, b ≤ a) ∨ ∃ t ∈ L, t < a) :
    let R := earlyMass F z w
    let N := F.ncard
    let B := {f ∈ F | Blocked f w z}.ncard
    ∃ G : List P, (∀ a ∈ G, w ≠ a) ∧
      (∀ a, ¬w ≤ a → a ≤ z ∨ a ∈ L ∨ ∃ e ∈ G, e ≤ a) ∧
      (∀ a, z < a → ¬w ≤ a → ∃ e ∈ G, e ≤ a) ∧
      (∀ a ∈ G, a ∈ base ∨ ∃ t ∈ L, t < a) ∧
      quiet F z w G + (R+B) ≤ N ∧
      (∀ k l : ℕ, l ≤ k → 0 < l → k*N ≤ 6*l*(N-B) →
        (k-l)^n * quiet F z w base ≤ k^n * quiet F z w G) := by
  classical
  let _ := Fintype.ofFinite P
  let N := F.ncard
  let B := {f ∈ F | Blocked f w z}.ncard
  let R := earlyMass F z w
  let K (t : P) := (Finset.univ.filter (fun a => t < a ∧ ¬w ≤ a)).toList
  have mem (t a : P) : a ∈ K t ↔ t < a ∧ ¬w ≤ a := by simp [K]
  let G := L.flatMap K ++ base
  have away (a : P) (ha : a ∈ G) : w ≠ a := by
    rcases List.mem_append.mp ha with h|h
    · obtain ⟨t,_,ht⟩ := List.mem_flatMap.mp h
      exact fun e => ((mem t a).mp ht).2 e.le
    · exact fun e => (ba a h).2 e.le
  have cover (a : P) (wa : ¬w ≤ a) : a ≤ z ∨ a ∈ L ∨ ∃ e ∈ G, e ≤ a := by
    rcases cv a wa with az|al|⟨b,hb,h⟩|⟨t,ht,ta⟩
    · exact .inl az
    · exact .inr (.inl al)
    · exact .inr (.inr ⟨b,List.mem_append.mpr (.inr hb),h⟩)
    · exact .inr (.inr ⟨a,List.mem_append.mpr (.inl (List.mem_flatMap.mpr
        ⟨t,ht,(mem t a).mpr ⟨ta,wa⟩⟩)),le_rfl⟩)
  have hit (a : P) (za : z < a) (wa : ¬w ≤ a) : ∃ e ∈ G, e ≤ a :=
    ((cover a wa).resolve_left za.not_ge).resolve_left (fun h => (alts a h).1.2.1 za.le)
  refine ⟨G,away,cover,hit,?_,?_,?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with h|h
    · obtain ⟨t,ht,ta⟩ := List.mem_flatMap.mp h
      exact .inr ⟨t,ht,((mem t a).mp ta).1⟩
    · exact .inl h
  · let H := (Finset.univ.filter (fun a => z < a ∧ ¬w ≤ a)).toList
    have mh (a : P) : a ∈ H ↔ z < a ∧ ¬w ≤ a := by simp [H]
    have s := quiet_split F full pref H (fun a ha => ((mh a).mp ha).1)
      (fun a za wa => ⟨a,(mh a).mpr ⟨za,wa⟩,le_rfl⟩)
    have h : quiet F z w G ≤ quiet F z w H := by
      apply Set.ncard_le_ncard _ ((ExactOrderRank.family_finite F full).subset fun _ h => h.1)
      rintro f ⟨hf,hz,hg⟩
      refine ⟨hf,hz,?_⟩
      intro a ha
      obtain ⟨za,wa⟩ := (mh a).mp ha
      obtain ⟨e,he,ea⟩ := hit a za wa
      exact lt_of_lt_of_le (hg e he) (f.monotone ea)
    have e := exchange_identity F full z w
    have sp := split_count F full (show z ≠ w from fun e => pref.1 e.le)
    unfold earlyMass
    omega
  have win : 2*N < 3*R := pref.2.2.2
  have cost (t : P) (_ht : t ∈ L) :
      R ≤ quiet F z w (K t) + anySuccessor F t w := by
    have h := quiet_cost F full z w (K t) (fun a ha e =>
      ((mem t a).mp ha).2 e.ge)
    refine h.trans (Nat.add_le_add_left ?_ _)
    apply Set.ncard_le_ncard _ ((ExactOrderRank.family_finite F full).subset fun _ h => h.1)
    rintro f ⟨hf,a,ha,lt⟩
    exact ⟨hf,a,((mem t a).mp ha).1,lt⟩
  intro k l kp lp low
  have bound (t : P) (ht : t ∈ L) :
      (k-l)*R ≤ k * quiet F z w (K t) := by
    obtain ⟨alt,wt⟩ := alts t ht
    have u : 9 * anySuccessor F t w * (N-B) < N*N := outside_bound F full alt wt
    have lt : k * anySuccessor F t w < l*R := by
      apply lt_of_mul_lt_mul_right _ (Nat.zero_le N)
      nlinarith only [Nat.mul_le_mul_right (anySuccessor F t w) low,
        Nat.mul_le_mul_right (l*N) win.le,Nat.mul_lt_mul_of_pos_left u lp]
    have eq : k-l+l = k := by omega
    nlinarith only [Nat.mul_le_mul_left k (cost t ht),lt,congrArg (fun x => x*R) eq]
  exact block_power F full pref K base (k-l) k (by omega) n L len bound

end MinimumFrontier

namespace MinimumFrontier

variable {P : Type} [PartialOrder P] [Finite P]

def TwinBoundary (F : Set (P →o ℕ)) (w : P) : Set P :=
  {a | Minimal (fun b => ¬w ≤ b ∧ ¬Preferred F b w) a}

theorem two_fork_alternative (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (two_min : Set.ncard {m : P | ∀ p : P, ¬p < m} = 2)
    (no : ¬HasBalance F) {x w y z : P}
    (mx : ∀ p, ¬p < x) (mw : ∀ p, ¬p < w) (xw : Preferred F x w)
    (fy : EndFork F w y) (fz : EndFork F w z) (yz : ¬y ≤ z) (zy : ¬z ≤ y) :
    (∃ v, EndFork F w v ∧ ¬v ≤ y ∧ ¬y ≤ v ∧ ¬v ≤ z ∧ ¬z ≤ v) ∨
    3 ≤ (TwinBoundary F w).ncard := by
  classical
  let _ := Fintype.ofFinite P
  by_cases other : ∃ u, Preferred F u w ∧ ¬u ≤ y ∧ ¬u ≤ z
  · obtain ⟨u,up,uy,uz⟩ := other
    obtain ⟨v,a,b,uv,vw,va,vb,ab,wa,wb,late⟩ := terminal_pair F full no up
    have nc (t : P) (ft : EndFork F w t) (ut : ¬u ≤ t) : ¬t ≤ v := by
      intro tv
      have h := ft.2.2 v (lt_of_le_of_ne tv (fun e => ut (uv.trans e.ge))) vw.2.1
      have m : 2*F.ncard < 3*earlyMass F v w := vw.2.2.2
      omega
    exact .inl ⟨v,⟨vw,⟨a,b,va,vb,ab,wa,wb⟩,late⟩,fun h => uy (uv.trans h),
      nc y fy uy,fun h => uz (uv.trans h),nc z fz uz⟩
  right
  let D := {m : P | ∀ p, ¬p < m}
  have sub : ({x,w} : Set P) ⊆ D := Set.insert_subset mx (Set.singleton_subset_iff.mpr mw)
  have both : D = {x,w} := (Set.eq_of_subset_of_ncard_le sub (by
    rw [Set.ncard_pair (show x ≠ w from fun e => xw.1 e.le)]
    exact two_min.le)).symm
  have least (a : P) (wa : ¬w ≤ a) : x ≤ a := by
    obtain ⟨p,hp⟩ := (Set.Iic a).toFinite.exists_minimal ⟨a,le_rfl⟩
    have mm : p ∈ D := fun t h => h.not_ge (hp.2 (h.le.trans hp.1) h.le)
    rw [both,Set.mem_insert_iff,Set.mem_singleton_iff] at mm
    rcases mm with rfl|rfl
    · exact hp.1
    · exact (wa hp.1).elim
  have xy := least y fy.1.2.1
  have xz := least z fz.1.2.1
  let T := {a : P | ¬w ≤ a ∧ ¬Preferred F a w}
  let B := TwinBoundary F w
  let L := B.toFinite.toFinset.toList
  have eq : L.length = B.ncard := by simp [L,Set.ncard_eq_toFinset_card _ B.toFinite]
  have mem (a : P) : a ∈ L ↔ Minimal (· ∈ T) a := by simp [L,B,TwinBoundary,T]
  change 3 ≤ B.ncard
  rw [← eq]
  refine two_anchor_escape F full no (fun p h => h.eq_or_lt.resolve_right (mw p)) fy.1 fz.1
    (lt_of_le_of_ne xy (fun e => yz (e.ge.trans xz)))
    (lt_of_le_of_ne xz (fun e => zy (e.ge.trans xy))) yz zy L ?_ ?_
  · intro a ha
    obtain ⟨wa,np⟩ := ((mem a).mp ha).1
    have ne : w ≠ a := fun e => wa e.le
    refine ⟨ne,?_⟩
    rcases ahead_total F full no ne with h|h
    · have s := split_count F full ne
      unfold Ahead at h
      omega
    · have aw : ¬a ≤ w := fun e => mw a (lt_of_le_of_ne e ne.symm)
      exact (np ⟨aw,wa,fun p hp => (mw p hp).elim,h⟩).elim
  · intro a ha
    by_cases h : Preferred F a w
    · by_cases ay : a ≤ y
      · exact .inl (.inl ay)
      exact .inl (.inr (Classical.byContradiction (fun az => other ⟨a,h,ay,az⟩)))
    obtain ⟨b,hb⟩ := ({b ∈ T | b ≤ a}).toFinite.exists_minimal ⟨a,⟨ha,h⟩,le_rfl⟩
    exact .inr ⟨b,(mem b).mpr ⟨hb.1.1,fun c hc cb => hb.2 ⟨hc,cb.trans hb.1.2⟩ cb⟩,hb.1.2⟩

end MinimumFrontier

namespace MinimumFrontier

variable {P : Type} [PartialOrder P] [Finite P]

set_option maxHeartbeats 1500000 in
private theorem tighten_five {N R B Q : ℕ} (win : 2*N < 3*R) (total : Q+(R+B) ≤ N)
    (step : ∀ k l : ℕ, l ≤ k → 0 < l → k*N ≤ 6*l*(N-B) → (k-l)^5 * R ≤ k^5 * Q) :
    100000*B < 9135*N := by
  have h0 := step 4 1 (by decide) (by decide) (by omega)
  norm_num at h0
  have h1 := step 49 10 (by decide) (by decide) (by omega)
  norm_num at h1
  have h2 := step 52 10 (by decide) (by decide) (by omega)
  norm_num at h2
  have h3 := step 536 100 (by decide) (by decide) (by omega)
  norm_num at h3
  have h4 := step 541 100 (by decide) (by decide) (by omega)
  norm_num at h4
  have h5 := step 5436 1000 (by decide) (by decide) (by omega)
  norm_num at h5
  have h6 := step 5445 1000 (by decide) (by decide) (by omega)
  norm_num at h6
  have h7 := step 5449 1000 (by decide) (by decide) (by omega)
  norm_num at h7
  have h8 := step 5451 1000 (by decide) (by decide) (by omega)
  norm_num at h8
  omega

private theorem leave_one_out (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {x z w : P} (xw : Preferred F x w) (xz : x < z)
    (L G : List P) (len : L.length = 5)
    (alts : ∀ t ∈ L, Alternative z t ∧ Ahead F w t)
    (away : ∀ a ∈ G, w ≠ a)
    (src : ∀ a ∈ G, ∃ t ∈ L, t < a)
    (small : 100000*{f ∈ F | Blocked f w z}.ncard < 9135*F.ncard) :
    ∀ t ∈ L, 3225*F.ncard < 10000*quiet F x w (t::G) := by
  classical
  let _ := Fintype.ofFinite P
  let N := F.ncard
  let J := earlyMass F x w
  let B := {f ∈ F | Blocked f w z}.ncard
  change 100000*B < 9135*N at small
  have jb : N ≤ J + B := by
    have sp := split_count F full (show x ≠ w from fun e => xw.1 e.le)
    have rev : earlyMass F w x ≤ B :=
      Set.ncard_le_ncard (fun _ h => ⟨h.1,.inr ⟨x,xz,h.2.le⟩⟩)
        ((ExactOrderRank.family_finite F full).subset fun _ h => h.1)
    unfold N J
    unfold earlyMass at rev ⊢
    omega
  let K (t : P) := (Finset.univ.filter (fun a => t < a ∧ w ≠ a)).toList
  have mem (t a : P) : a ∈ K t ↔ t < a ∧ w ≠ a := by simp [K]
  have bound (u : P) (hu : u ∈ L) : 643*J ≤ 743*quiet F x w (K u) := by
    obtain ⟨alt,wt⟩ := alts u hu
    have cost : J ≤ quiet F x w (K u) + anySuccessor F u w := by
      have h := quiet_cost F full x w (K u) (fun a ha => ((mem u a).mp ha).2.symm)
      refine h.trans (Nat.add_le_add_left ?_ _)
      apply Set.ncard_le_ncard _ ((ExactOrderRank.family_finite F full).subset fun _ h => h.1)
      rintro f ⟨hf,a,ha,lt⟩
      exact ⟨hf,a,((mem u a).mp ha).1,lt⟩
    have sq : 9*anySuccessor F u w * (N-B) < N*N := outside_bound F full alt wt
    have h : 743 * anySuccessor F u w ≤ 100 * J := by
      have b : 90865*N ≤ 100000*(N-B) := by omega
      have j : 90865*N ≤ 100000*J := by omega
      apply Nat.le_of_mul_le_mul_right _ (show 0 < N by omega)
      nlinarith only [Nat.mul_le_mul_left (anySuccessor F u w) b,Nat.mul_le_mul_left N j,sq,
        Nat.zero_le (N*N)]
    omega
  intro t ht
  obtain ⟨A,C,eq⟩ := List.mem_iff_append.mp ht
  have ml : (A++C).length ≤ 4 := by simp [eq] at len; simp; omega
  have sub (u : P) (hu : u ∈ A++C) : u ∈ L := by
    rw [eq]
    rcases List.mem_append.mp hu with h|h <;> simp [h]
  have bp := block_power F full xw K [t] 643 743 (by decide) 4 (A++C) ml
    (fun u hu => bound u (sub u hu))
  have comp : quiet F x w ((A++C).flatMap K ++ [t]) ≤ quiet F x w (t::G) := by
    apply Set.ncard_le_ncard _ ((ExactOrderRank.family_finite F full).subset fun _ h => h.1)
    rintro f ⟨hf,wx,hg⟩
    have tw := hg t (by simp)
    refine ⟨hf,wx,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with e|h
    · exact e.symm ▸ tw
    obtain ⟨u,hu,ua⟩ := src a h
    have h' : u ∈ A++C ∨ u = t := by
      rw [eq] at hu
      simp only [List.mem_append,List.mem_cons] at hu ⊢
      tauto
    rcases h' with m|e
    · exact hg a (List.mem_append.mpr (.inl (List.mem_flatMap.mpr
        ⟨u,m,(mem u a).mpr ⟨ua,away a h⟩⟩)))
    · exact lt_of_lt_of_le tw (f.monotone (e ▸ ua.le))
  have ne : t ≠ w := fun e => ahead_irrefl F w (e ▸ (alts t ht).2)
  have sp := split_count F full ne.symm
  have late := (alts t ht).2
  have cost := quiet_cost F full x w [t] (by simpa using ne)
  simp only [List.mem_singleton,exists_eq_left] at cost
  norm_num at bp
  simp only [List.flatMap_append,List.append_assoc] at comp
  unfold Ahead at late
  unfold J N at jb
  unfold N at small
  unfold earlyMass at jb cost
  omega

omit [PartialOrder P] [Finite P] in
private theorem five_sum (M : List P) (v : P → ℕ) (N : ℕ)
    (h : ∀ t ∈ M, 3225*N < 10000*v t) :
    M.length * (3225*N) ≤ 10000*(M.map v).sum := by
  induction M with
  | nil => simp
  | cons t M ih =>
    have i := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ht := h t (by simp)
    rw [List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons]
    omega

end MinimumFrontier

namespace MinimumFrontier

variable {P : Type} [PartialOrder P] [Finite P]

def Direct (z w c : P) : Prop := z ⋖ c ∧ ¬w ≤ c ∧ ∀ p, p < c → p ≤ z

set_option maxHeartbeats 1400000 in
theorem principal_branches (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (no : ¬HasBalance F) {z w : P} (fork : EndFork F w z)
    (mw : ∀ p, ¬p < w)
    (top : ∀ t, Preferred F t w → t ≤ z) (nonmin : ∃ p, p < z) :
    let m := {t | Alternative z t ∧ t ≠ w}.ncard
    (∃ c d, Direct z w c ∧ Direct z w d ∧ c ≠ d) ∨
    ((∃ c, Direct z w c) ∧ 3 ≤ m) ∨ 6 ≤ m := by
  classical
  let _ := Fintype.ofFinite P
  let zw := fork.1
  let S := {t | Alternative z t ∧ t ≠ w}
  let L := S.toFinite.toFinset.toList
  have len : L.length = S.ncard := by simp [L,Set.ncard_eq_toFinset_card _ S.toFinite]
  have mem (t : P) : t ∈ L ↔ Alternative z t ∧ t ≠ w := by simp [L,S]
  have alts (t : P) (ht : t ∈ L) : Alternative z t ∧ Ahead F w t := by
    obtain ⟨a,ne⟩ := (mem t).mp ht
    refine ⟨a,?_⟩
    rcases ahead_total F full no ne with tw|wt
    · have nw : ¬w ≤ t := by
        intro le
        have h := ahead_strict F full (lt_of_le_of_ne le ne.symm)
        exact ahead_irrefl F w (ahead_trans (ExactOrderRank.family_finite F full)
          no (order_family_positive F full) h tw)
      exact (a.1 (top t ⟨fun h => mw t (lt_of_le_of_ne h ne),nw,
        fun p hp => (mw p hp).elim,tw⟩)).elim
    · exact wt
  have nd : L.Nodup := Finset.nodup_toList _
  have mw' : ∀ p, p ≤ w → p = w := fun p le => le.eq_or_lt.resolve_right (mw p)
  have late (t : P) (ht : t ∈ L) : ¬t ≤ z ∧ t ≠ w ∧ Ahead F w t :=
    ⟨(alts t ht).1.1,((mem t).mp ht).2,(alts t ht).2⟩
  obtain ⟨x,xz⟩ := nonmin
  have xw : Preferred F x w := by
    have ne : x ≠ w := fun e => zw.2.1 (e.ge.trans xz.le)
    exact ⟨fun h => mw x (lt_of_le_of_ne h ne),fun h => zw.2.1 (h.trans xz.le),
      fun p hp => (mw p hp).elim, ahead_trans (ExactOrderRank.family_finite F full)
        no (order_family_positive F full) (ahead_strict F full xz) zw.2.2.2⟩
  have cv (base : List P) (all : ∀ c, Direct z w c → c ∈ base)
      (a : P) (wa : ¬w ≤ a) :
      a ≤ z ∨ a ∈ L ∨ (∃ b ∈ base, b ≤ a) ∨ ∃ t ∈ L, t < a := by
    by_cases az : a ≤ z
    · exact .inl az
    right
    by_cases za : z ≤ a
    · right
      obtain ⟨c,hc⟩ := (Set.Ioc z a).toFinite.exists_minimal
        ⟨a,lt_of_le_of_ne za (fun e => az e.ge),le_rfl⟩
      have zc : z ⋖ c := ⟨hc.1.1,fun i zi ic => ic.not_ge (hc.2 ⟨zi,ic.le.trans hc.1.2⟩ ic.le)⟩
      by_cases pureC : ∀ p, p < c → p ≤ z
      · exact .inl ⟨c,all c ⟨zc,fun e => wa (e.trans hc.1.2),pureC⟩,hc.1.2⟩
      push Not at pureC
      obtain ⟨v,vc,vz⟩ := pureC
      obtain ⟨t,alt,tv⟩ := find_alternative vz (fun i zi iv iz =>
        zc.2 (lt_of_le_of_ne zi (fun e => iz e.ge)) (lt_of_le_of_lt iv vc))
      have ta := lt_of_le_of_lt tv (lt_of_lt_of_le vc hc.1.2)
      exact .inr ⟨t,(mem t).mpr ⟨alt,fun e => wa (e.ge.trans ta.le)⟩,ta⟩
    obtain ⟨t,alt,ta⟩ := find_alternative az (fun i zi ia _ => za (zi.trans ia))
    have ht := (mem t).mpr ⟨alt,fun e => wa (e.ge.trans ta)⟩
    rcases ta.eq_or_lt with e|lt
    · exact .inl (e ▸ ht)
    · exact .inr (.inr ⟨t,ht,lt⟩)
  have win : 2*F.ncard < 3*earlyMass F z w := zw.2.2.2
  by_cases direct : ∃ c, Direct z w c
  · by_cases many : 3 ≤ S.ncard
    · exact .inr (.inl ⟨direct,many⟩)
    obtain ⟨c,hc⟩ := direct
    left
    by_contra fail
    have all : ∀ d, Direct z w d → d ∈ [c] := by
      intro d hd
      exact List.mem_singleton.mpr (Classical.byContradiction fun e => fail ⟨c,d,hc,hd,Ne.symm e⟩)
    obtain ⟨G,away,cover,hit,_,total,step⟩ := group_cut F full zw [c] L 2 (by omega)
      (by simpa using And.intro hc.1.1 hc.2.1) alts (cv _ all)
    have cheap := quiet_cost F full z w [c] (by
      simpa using (show c ≠ w from fun e => hc.2.1 e.ge))
    simp only [List.mem_singleton,exists_eq_left] at cheap
    have lt := fork.2.2 c hc.1.1 hc.2.1
    unfold earlyMass at lt
    have h := step 4 1 (by decide) (by decide) (by omega)
    norm_num at h
    have u := step 41 8 (by decide) (by decide) (by omega)
    norm_num at u
    have score := (rival_scores F full xz mw' zw.1 L G nd late away cover hit
      (by omega)).1 (by omega)
    omega
  · right
    right
    by_contra few
    have five : 5 ≤ S.ncard := by
      by_contra h
      exact direct (principal_frontier F full no zw mw top ⟨x,xz⟩ (show S.ncard ≤ 4 by omega))
    change ¬6 ≤ S.ncard at few
    have l5 : L.length = 5 := by omega
    obtain ⟨G,away,cover,hit,src,total,step⟩ := group_cut F full zw [] L 5 l5.le
      (by simp) alts (cv _ (fun c h => (direct ⟨c,h⟩).elim))
    rw [show quiet F z w [] = earlyMass F z w by simp [quiet,earlyMass]] at step
    have small := tighten_five win total step
    have score := (rival_scores F full xz mw' zw.1 L G nd late away cover hit
      (by omega)).2 l5
    have bound := leave_one_out F full xw xz L G l5 alts away
      (fun a ha => (src a ha).resolve_left (by simp)) small
    have sum := five_sum L (fun t => quiet F x w (t::G)) F.ncard bound
    rw [l5] at sum
    omega

end MinimumFrontier

namespace MinimumFrontier

variable {P : Type} [PartialOrder P] [Finite P]

theorem minimum_branch_frontier (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (two_min : Set.ncard {m : P | ∀ y : P, ¬ y < m} = 2) :
    HasBalance F ∨ ∃ x w, (∀ p, ¬p < x) ∧ (∀ p, ¬p < w) ∧ Preferred F x w ∧
      ((∃ y z, EndFork F w y ∧ EndFork F w z ∧ ¬y ≤ z ∧ ¬z ≤ y ∧
         ((∃ v, EndFork F w v ∧ ¬v ≤ y ∧ ¬y ≤ v ∧ ¬v ≤ z ∧ ¬z ≤ v) ∨
         3 ≤ (TwinBoundary F w).ncard)) ∨
       (∃ z, EndFork F w z ∧ (∀ t, Preferred F t w → t ≤ z) ∧
        ((∃ c d, Direct z w c ∧ Direct z w d ∧ Preferred F c d) ∨
         ((∃ c, Direct z w c) ∧ 3 ≤ {t | Alternative z t ∧ t ≠ w}.ncard) ∨
         6 ≤ {t | Alternative z t ∧ t ≠ w}.ncard))) := by
  classical
  let _ := Fintype.ofFinite P
  by_cases no : HasBalance F
  · exact .inl no
  obtain ⟨x,w,mx,mw,xw,cases'⟩ := (minimum_fork_dichotomy F full two_min).resolve_left no
  refine .inr ⟨x,w,mx,mw,xw,?_⟩
  rcases cases' with ⟨y,z,fy,fz,yz,zy⟩|⟨z,fork,top,_⟩
  · exact .inl ⟨y,z,fy,fz,yz,zy,two_fork_alternative F full two_min no mx mw xw fy fz yz zy⟩
  refine .inr ⟨z,fork,top,?_⟩
  have pair : (∃ c d, Direct z w c ∧ Direct z w d ∧ c ≠ d) ∨
         ((∃ c, Direct z w c) ∧ 3 ≤ {t | Alternative z t ∧ t ≠ w}.ncard) ∨
         6 ≤ {t | Alternative z t ∧ t ≠ w}.ncard := by
    by_cases nz : ∃ p, p < z
    · exact principal_branches F full no fork mw top nz
    push Not at nz
    obtain ⟨a,b,za,zb,ab,wa,wb⟩ := fork.2.1
    have direct (c : P) (zc : z ⋖ c) (wc : ¬w ≤ c) : Direct z w c := by
      refine ⟨zc,wc,?_⟩
      intro p pc
      by_contra pz
      obtain ⟨t,alt,tp⟩ := find_alternative pz (fun i zi ip iz =>
        zc.2 (lt_of_le_of_ne zi (fun e => iz e.ge)) (lt_of_le_of_lt ip pc))
      let D := {m : P | ∀ v, ¬v < m}
      have sub : ({z,w} : Set P) ⊆ D := Set.insert_subset nz (Set.singleton_subset_iff.mpr mw)
      have eq : ({z,w} : Set P) = D := Set.eq_of_subset_of_ncard_le sub (by
        have diff : z ≠ w := fun e => fork.1.1 e.le
        rw [Set.ncard_pair diff]
        exact two_min.le)
      have h : t ∈ D := fun v vt => nz v (alt.2.2 v vt)
      rw [← eq,Set.mem_insert_iff,Set.mem_singleton_iff] at h
      rcases h with h|h
      · exact alt.1 h.le
      · exact wc (h.ge.trans (tp.trans pc.le))
    exact .inl ⟨a,b,direct a za wa,direct b zb wb,ab⟩
  rcases pair with ⟨c,d,hc,hd,ne⟩|rest
  · have same (p : P) : p < c ↔ p < d :=
      ⟨fun h => lt_of_le_of_lt (hc.2.2 p h) hd.1.1,fun h => lt_of_le_of_lt (hd.2.2 p h) hc.1.1⟩
    rcases preferred_of_twins F full (order_family_positive F full) no ne same with h|h
    · exact .inl ⟨c,d,hc,hd,h⟩
    · exact .inl ⟨d,c,hd,hc,h⟩
  · exact .inr rest

end MinimumFrontier

theorem OMA.solution : OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H2_R1_H1_R1.H2 := by
  intro P instF instP two F full
  exact MinimumFrontier.minimum_branch_frontier F full two
