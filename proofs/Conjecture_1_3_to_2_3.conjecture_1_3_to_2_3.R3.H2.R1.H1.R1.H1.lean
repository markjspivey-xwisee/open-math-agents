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
/- The key estimates count extensions at gaps one through four, then
compare the positive and negative parts of the rank difference.
The bounds apply to every finite nonchain, with no restriction on height.
See second49, consecutive49 and majority_separation50 below. -/

open scoped FinsetFamily

namespace FiniteOrderCorrelation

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

def before (a w : P) (rank : P → Nat) : Bool := decide (rank a < rank w)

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

variable {P : Type} [PartialOrder P]

noncomputable def reverseTimes (f : P →o ℕ) : Pᵒᵈ →o ℕ :=
  ⟨fun x => Nat.card P + 1 - f (OrderDual.ofDual x), fun _ _ h => Nat.sub_le_sub_left (f.monotone h) _⟩

private theorem reverse_full {f : P →o ℕ} (h : Set.range f = Set.Icc 1 (Nat.card P)) :
    Set.range (reverseTimes f) = Set.Icc 1 (Nat.card Pᵒᵈ) := by
  have hd : Nat.card Pᵒᵈ = Nat.card P := rfl
  rw [hd]
  ext k
  constructor
  · rintro ⟨x,rfl⟩
    have hx := ExactOrderRank.in_bounds h (OrderDual.ofDual x)
    rw [Set.mem_Icc] at hx ⊢
    change 1 ≤ Nat.card P + 1 - f (OrderDual.ofDual x) ∧ Nat.card P + 1 - f (OrderDual.ofDual x) ≤ Nat.card P
    omega
  · rw [Set.mem_Icc]
    rintro ⟨l,u⟩
    have hm : Nat.card P + 1 - k ∈ Set.range f := by rw [h,Set.mem_Icc]; omega
    obtain ⟨x,hx⟩ := hm
    refine ⟨OrderDual.toDual x,?_⟩
    change Nat.card P + 1 - f x = k
    omega

private theorem reverse_twice {f : P →o ℕ} (h : Set.range f = Set.Icc 1 (Nat.card P)) :
    reverseTimes (reverseTimes f) = f := by
  ext x
  change Nat.card P + 1 - (Nat.card P + 1 - f x) = f x
  have hx := (ExactOrderRank.in_bounds h x).2
  omega

private theorem reverse_order {f : P →o ℕ} (h : Set.range f = Set.Icc 1 (Nat.card P)) (a b : P) :
    reverseTimes f (OrderDual.toDual a) < reverseTimes f (OrderDual.toDual b) ↔ f b < f a := by
  change Nat.card P + 1 - f a < Nat.card P + 1 - f b ↔ _
  have ha := (ExactOrderRank.in_bounds h a).2
  have hb := (ExactOrderRank.in_bounds h b).2
  omega

private theorem reverse_count (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (A : (P →o ℕ) → Prop) (B : (Pᵒᵈ →o ℕ) → Prop)
    (h : ∀ f ∈ F, A f ↔ B (reverseTimes f)) :
    {f ∈ F | A f}.ncard = {g : Pᵒᵈ →o ℕ | Set.range g = Set.Icc 1 (Nat.card Pᵒᵈ) ∧ B g}.ncard := by
  refine Set.ncard_congr (fun f _ => reverseTimes f) ?_ ?_ ?_
  · exact fun f hf => ⟨reverse_full ((full f).mp hf.1),(h f hf.1).mp hf.2⟩
  · intro f g hf hg he
    exact (reverse_twice ((full f).mp hf.1)).symm.trans
      ((congrArg reverseTimes he).trans (reverse_twice ((full g).mp hg.1)))
  · rintro g ⟨hg,hb⟩
    have hm := (full (reverseTimes g)).mpr (reverse_full hg)
    refine ⟨reverseTimes g,⟨hm,(h _ hm).mpr ?_⟩,reverse_twice hg⟩
    exact (congrArg B (reverse_twice hg)).mpr hb

theorem dual_balance (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (bal : HasBalance {g : Pᵒᵈ →o ℕ | Set.range g = Set.Icc 1 (Nat.card Pᵒᵈ)}) : HasBalance F := by
  obtain ⟨a,b,ne,h⟩ := bal
  have ht := reverse_count F full (fun _ => True) (fun _ => True) (fun _ _ => Iff.rfl)
  simp only [and_true] at ht
  change F.ncard = _ at ht
  have hc := reverse_count F full (fun f => f (OrderDual.ofDual b) < f (OrderDual.ofDual a))
    (fun g => g a < g b) (fun f hf => (reverse_order ((full f).mp hf) _ _).symm)
  refine ⟨OrderDual.ofDual b,OrderDual.ofDual a,ne.symm,?_⟩
  rw [ht,hc]
  exact h

variable [Finite P]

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

namespace FiniteOrderCorrelation

noncomputable section

open scoped Classical

def volumeRanks (P : Type) [PartialOrder P] [Fintype P] : ℕ :=
  (injectiveTimes (Fintype.card P) ([] : List (P × P))).card

private def volumeGrid (P : Type) [PartialOrder P] [Fintype P] (m : ℕ) : ℕ :=
  (timeSet m ([] : List (P × P))).card

private theorem volume_approx (P : Type) [PartialOrder P] [Fintype P] (W : ℕ) :
    ∃ M : ℕ, ∀ m ≥ M,
      volumeRanks P * m.choose (Fintype.card P) ≤ volumeGrid P m ∧
      W * volumeGrid P m ≤ (W * volumeRanks P + 1) * m.choose (Fintype.card P) := by
  let n := Fintype.card P
  let C := n^2 * (n+1)^(n-1) * n.factorial
  refine ⟨n + (1+W*C), ?_⟩
  intro m hm
  have h := timeSet_between m ([] : List (P × P))
  rw [injectiveTimes_factor] at h
  refine ⟨h.1, ?_⟩
  let k := m - n
  have hk : 1+W*C ≤ k := by dsimp [k]; omega
  have he : m = n + k := by dsimp [k]; omega
  let R := (collisions m P).card
  let K := m.choose n
  have hR : k*R ≤ C*K := by
    by_cases hn : 0 < n
    · apply (Nat.mul_le_mul_left k (collision_bound m (P := P))).trans
      change k*(n^2*m^(n-1)) ≤ C*m.choose n
      rw [he]
      exact tie_error_growth n k hn (by omega)
    · have b : R ≤ n^2*m^(n-1) := collision_bound m (P := P)
      have z : n = 0 := by omega
      simp [z] at b
      simp [b]
  have small : W*R ≤ K := by
    by_contra! bad
    have g := Nat.mul_le_mul_left C bad.le
    have p := (Nat.mul_le_mul_right R hk).trans hR
    have a : 0 < R := by
      by_contra! e
      have z : R = 0 := by omega
      simp [z] at bad
    nlinarith only [g,p,a]
  have ub : volumeGrid P m ≤ volumeRanks P*K + R := h.2
  change W * volumeGrid P m ≤ (W * volumeRanks P + 1) * K
  rw [add_mul,one_mul,mul_assoc]
  exact (Nat.mul_le_mul_left _ ub).trans (by rw [mul_add]; exact Nat.add_le_add_left small _)

private theorem consecutive_choose (m k : ℕ) :
    (k+1) * m.choose (k+1) = (m-k) * m.choose k := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos k)
  rw [← mul_assoc, mul_comm _ (k+1), ← Nat.factorial_succ,
    ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_succ,
    Nat.descFactorial_eq_factorial_mul_choose]
  ring

variable {P : Type} [PartialOrder P] [Fintype P]

end

end FiniteOrderCorrelation

namespace MinimumFrontier

structure PivotCut {P : Type} [PartialOrder P] (w : P) where
  lower : P → Prop
  upper : P → Prop
  down : ∀ {a b}, a ≤ b → lower b → lower a
  up : ∀ {a b}, a ≤ b → upper a → upper b
  left : lower w
  right : upper w
  meet : ∀ {a}, lower a → upper a → a = w

namespace PivotCut

variable {P : Type} [PartialOrder P] {w : P}

structure Label (C : PivotCut w) where
  val : P

variable (C : PivotCut w)

def labelEquiv : C.Label ≃ P where
  toFun := Label.val
  invFun := Label.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance [Finite P] : Finite C.Label :=
  Finite.of_injective C.labelEquiv C.labelEquiv.injective

instance : PartialOrder C.Label where
  le x y := x.val ≤ y.val ∨ C.lower x.val ∧ C.upper y.val
  le_refl x := .inl le_rfl
  le_trans a b c ab bc := by
    rcases ab with l|⟨ha,hb⟩ <;> rcases bc with r|⟨hb',hc⟩
    · exact .inl (l.trans r)
    · exact .inr ⟨C.down l hb',hc⟩
    · exact .inr ⟨ha,C.up r hb⟩
    · exact .inr ⟨ha,hc⟩
  le_antisymm a b ab ba := by
    apply C.labelEquiv.injective
    change a.val = b.val
    rcases ab with l|⟨ha,hb⟩ <;> rcases ba with r|⟨hb',ha'⟩
    · exact le_antisymm l r
    · exact (C.meet (C.down l hb') ha').trans (C.meet hb' (C.up l ha')).symm
    · exact (C.meet ha (C.up r hb)).trans (C.meet (C.down r ha) hb).symm
    · exact (C.meet ha ha').trans (C.meet hb' hb).symm

def keep (f : P →o ℕ) : Prop :=
  (∀ x, C.lower x → f x ≤ f w) ∧ (∀ x, C.upper x → f w ≤ f x)

def forget (g : C.Label →o ℕ) : P →o ℕ :=
  ⟨fun x => g ⟨x⟩, fun _ _ h => g.monotone (.inl h)⟩

theorem respects (g : C.Label →o ℕ) : C.keep (C.forget g) := by
  exact ⟨fun _ h => g.monotone (.inr ⟨h,C.right⟩),fun _ h => g.monotone (.inr ⟨C.left,h⟩)⟩

def restrictOrder (f : P →o ℕ) (h : C.keep f) : C.Label →o ℕ :=
  ⟨fun x => f x.val,fun _ _ le => le.elim (fun e => f.monotone e)
    (fun e => (h.1 _ e.1).trans (h.2 _ e.2))⟩

theorem range_forget (g : C.Label →o ℕ) : Set.range (C.forget g) = Set.range g := by
  ext i
  exact ⟨fun ⟨x,h⟩ => ⟨⟨x⟩,h⟩,fun ⟨x,h⟩ => ⟨x.val,h⟩⟩

def family (F : Set (P →o ℕ)) := {f ∈ F | C.keep f}

theorem count [Finite P] (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (A : (P →o ℕ) → Prop) (B : (C.Label →o ℕ) → Prop)
    (test : ∀ g, A (C.forget g) ↔ B g) :
    {g : C.Label →o ℕ | Set.range g = Set.Icc 1 (Nat.card C.Label) ∧ B g}.ncard =
    {f ∈ C.family F | A f}.ncard := by
  have eq (g : C.Label →o ℕ) :
      C.forget g ∈ F ↔ Set.range g = Set.Icc 1 (Nat.card C.Label) := by
    rw [full,C.range_forget,Nat.card_congr C.labelEquiv]
  refine Set.ncard_congr (fun g _ => C.forget g) ?_ ?_ ?_
  · exact fun g hg => ⟨⟨(eq g).mpr hg.1,C.respects g⟩,(test g).mpr hg.2⟩
  · intro g h _ _ e
    ext x
    exact DFunLike.congr_fun e x.val
  · rintro f ⟨⟨hf,hc⟩,ha⟩
    let g := C.restrictOrder f hc
    have he : C.forget g = f := rfl
    exact ⟨g,⟨(eq g).mp (by rw [he]; exact hf),(test g).mp (by rw [he]; exact ha)⟩,he⟩

end PivotCut

end MinimumFrontier

namespace MinimumFrontier

variable {P : Type} [PartialOrder P] [Finite P]

noncomputable def prob (F : Set (P →o ℕ)) (A : (P →o ℕ) → Prop) : ℚ :=
  ({f ∈ F | A f}.ncard : ℚ) / F.ncard

theorem change_adj (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (x y : P) (xy : ¬ x ≤ y) (A B : (P →o ℕ) → Prop)
    (step : ∀ f ∈ F, A f → f y = f x + 1)
    (move : ∀ f ∈ F, A f → ∀ g ∈ F, g x = f y → g y = f x →
      (∀ t, t ≠ x → t ≠ y → g t = f t) → B g) :
    prob F A ≤ prob F B := by
  classical
  let X := {f ∈ F | A f}
  let Y := {f ∈ F | B f}
  let s := Equiv.swap x y
  have mono (f : P →o ℕ) (hf : f ∈ X) : Monotone (fun i => f (s i)) := by
    have inj := ExactOrderRank.range_injective ((full f).mp hf.1)
    have next := step f hf.1 hf.2
    have calcSwap (t : P) : f (s t) =
        if f t = f x then f y else if f t = f y then f x else f t := by
      by_cases tx : t = x
      · subst t
        simp [s]
      by_cases ty : t = y
      · subst t
        simp [s,show f y ≠ f x from fun e => tx (inj e)]
      simp [s,Equiv.swap_apply_of_ne_of_ne tx ty,
        show f t ≠ f x from fun e => tx (inj e),show f t ≠ f y from fun e => ty (inj e)]
    intro i j ij
    have le := f.monotone ij
    have bad : f i ≠ f x ∨ f j ≠ f y := by
      by_cases hi : f i = f x
      · exact .inr (fun hj => xy ((inj hi).symm.le.trans (ij.trans (inj hj).le)))
      exact .inl hi
    change f (s i) ≤ f (s j)
    rw [calcSwap i,calcSwap j]
    rcases bad with hi|hj <;> split_ifs <;> omega
  let swapOrder (f : P →o ℕ) (hf : f ∈ X) : P →o ℕ :=
    ⟨fun i => f (s i),mono f hf⟩
  let Z := {g : P →o ℕ | ∃ f, ∃ hf : f ∈ X, swapOrder f hf = g}
  have eq : X.ncard = Z.ncard := by
    refine Set.ncard_congr swapOrder (fun f hf => ⟨f,hf,rfl⟩) ?_ (fun _ h => h)
    intro f g hf hg h
    ext i
    have e := DFunLike.congr_fun h (s.symm i)
    change f (s (s.symm i)) = g (s (s.symm i)) at e
    simpa using e
  have sub : Z ⊆ Y := by
    rintro _ ⟨f,hf,rfl⟩
    have rangeEq : Set.range (swapOrder f hf) = Set.range f := by
      ext i
      constructor
      · rintro ⟨a,rfl⟩
        exact ⟨s a,rfl⟩
      · rintro ⟨a,rfl⟩
        exact ⟨s.symm a,show f (s (s.symm a)) = f a by simp⟩
    have hg := (full (swapOrder f hf)).mpr (rangeEq.trans ((full f).mp hf.1))
    refine ⟨hg,move f hf.1 hf.2 _ hg ?_ ?_ ?_⟩
    · change f (s x) = f y
      simp [s]
    · change f (s y) = f x
      simp [s]
    · intro t tx ty
      change f (s t) = f t
      rw [show s t = t from Equiv.swap_apply_of_ne_of_ne tx ty]
  have bound : X.ncard ≤ Y.ncard :=
    eq.le.trans (Set.ncard_le_ncard sub ((ExactOrderRank.family_finite F full).subset fun _ h => h.1))
  unfold prob
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast bound

end MinimumFrontier

namespace MinimumFrontier

variable {P : Type} [PartialOrder P] [Finite P]

theorem prob_mono (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {A B : (P →o ℕ) → Prop} (sub : ∀ f ∈ F, A f → B f) :
    prob F A ≤ prob F B := by
  have size : {f ∈ F | A f}.ncard ≤ {f ∈ F | B f}.ncard :=
    Set.ncard_le_ncard (fun f h => ⟨h.1,sub f h.1 h.2⟩)
      ((ExactOrderRank.family_finite F full).subset fun _ h => h.1)
  unfold prob
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast size

theorem prob_add (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {A B C : (P →o ℕ) → Prop}
    (dis : ∀ f ∈ F, A f → B f → False) (eq : ∀ f ∈ F, C f ↔ A f ∨ B f) :
    prob F A + prob F B = prob F C := by
  have fin := ExactOrderRank.family_finite F full
  have d : Disjoint {f ∈ F | A f} {f ∈ F | B f} :=
    Set.disjoint_left.mpr (fun f h k => dis f h.1 h.2 k.2)
  have e : {f ∈ F | C f} = {f ∈ F | A f} ∪ {f ∈ F | B f} := by
    ext f
    constructor
    · rintro ⟨hf,hc⟩
      exact ((eq f hf).mp hc).imp (fun h => ⟨hf,h⟩) (fun h => ⟨hf,h⟩)
    rintro (⟨hf,ha⟩|⟨hf,hb⟩)
    · exact ⟨hf,(eq f hf).mpr (.inl ha)⟩
    exact ⟨hf,(eq f hf).mpr (.inr hb)⟩
  unfold prob
  rw [← add_div,e,Set.ncard_union_eq d (fin.subset fun _ h => h.1)
    (fin.subset fun _ h => h.1),Nat.cast_add]

theorem prob_join (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {A B C : (P →o ℕ) → Prop}
    (dis : ∀ f ∈ F, A f → B f → False) (sub : ∀ f ∈ F, A f ∨ B f → C f) :
    prob F A + prob F B ≤ prob F C := by
  rw [prob_add F full (C := fun f => A f ∨ B f) dis (fun _ _ => Iff.rfl)]
  exact prob_mono F full sub

theorem prob_one (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P)) :
    prob F (fun _ => True) = 1 := by
  classical
  let _ := Fintype.ofFinite P
  have pos : 0 < (F.ncard : ℚ) := by exact_mod_cast order_family_positive F full
  have e : {f ∈ F | True} = F := by ext f; simp
  unfold prob
  rw [e,div_self pos.ne']

theorem prob_win (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {x y : P} (h : Ahead F x y) :
    2/3 < prob F (fun f => f x < f y) := by
  classical
  let _ := Fintype.ofFinite P
  have pos : 0 < (F.ncard : ℚ) := by exact_mod_cast order_family_positive F full
  have ht : 2 * (F.ncard : ℚ) < 3 * ({f ∈ F | f x < f y}.ncard : ℚ) := by
    unfold Ahead at h
    exact_mod_cast h
  unfold prob
  apply (lt_div_iff₀ pos).mpr
  linarith only [ht]

theorem prob_lost (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {x y : P} (h : Ahead F x y) :
    prob F (fun f => f y < f x) < 1/3 := by
  have split : prob F (fun f => f x < f y) + prob F (fun f => f y < f x) ≤
      prob F (fun _ => True) := by
    apply prob_join F full
    · exact fun _ _ u v => u.asymm v
    exact fun _ _ _ => trivial
  rw [prob_one F full] at split
  linarith only [split,prob_win F full h]

end MinimumFrontier

namespace MinimumFrontier

def both {P : Type} [PartialOrder P] (z j t : P) (f : P →o ℕ) := f z < f j ∧ f z < f t

end MinimumFrontier

namespace MinimumFrontier

open scoped Classical

variable {P : Type} [PartialOrder P] [Finite P]

def Cut35 (I : Set P) (T : (P →o ℕ) → ℕ) : Prop :=
  ∀ f n, T f ≤ n ↔ ∀ u ∈ I, f u ≤ n

omit [Finite P] in
theorem Cut35.late {I : Set P} {T : (P →o ℕ) → ℕ} (cut : Cut35 I T)
    (f : P →o ℕ) {x : P} (pos : 1 ≤ f x) (lt : ∀ u ∈ I, f u < f x) :
    T f < f x := by
  have e : T f ≤ f x - 1 := (cut f _).mpr (fun u hu => by have := lt u hu; omega)
  omega

end MinimumFrontier

namespace MinimumFrontier

variable {P : Type} [PartialOrder P] [Finite P]

private def slide36 (j k i : ℕ) : ℕ :=
  if i = j then k else if j < i ∧ i ≤ k then i-1 else i

private theorem unslide36 {j k : ℕ} (jk : j < k) : Function.Injective (slide36 j k) := by
  intro i l e
  unfold slide36 at e
  split_ifs at e <;> omega

private theorem slide_range36 {j k n : ℕ} (pos : 1 ≤ j) (jk : j < k)
    (kn : k ≤ n) (i : ℕ) (h : i ∈ Set.Icc 1 n) :
    ∃ a ∈ Set.Icc 1 n, slide36 j k a = i := by
  obtain ⟨lo,hi⟩ := h
  by_cases e : i = k
  · exact ⟨j,⟨pos,by omega⟩,by simp [slide36,e]⟩
  by_cases p : j ≤ i ∧ i < k
  · refine ⟨i+1,⟨by omega,by omega⟩,?_⟩
    unfold slide36
    split_ifs <;> omega
  refine ⟨i,⟨lo,hi⟩,?_⟩
  unfold slide36
  split_ifs <;> omega

set_option maxHeartbeats 1500000 in
theorem tilt_left36 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {x v : P} (vx : ¬v ≤ x) (k : ℕ) :
    {f ∈ F | f x = k ∧ f v < k}.ncard ≤
      (k-1) * {f ∈ F | f x = k-1}.ncard := by
  classical
  let A := {f ∈ F | f x = k ∧ f v < k}
  let B := {f ∈ F | f x = k-1}
  have finB : B.Finite := (ExactOrderRank.family_finite F full).subset (fun _ h => h.1)
  let _ : Finite B := finB.to_subtype
  have move (u : A) : ∃ j : Fin (k-1), ∃ g : B,
      ∀ i, g.val i = slide36 (j.val+1) k (u.val i) := by
    let f := u.val
    have hf : Set.range f = Set.Icc 1 (Nat.card P) := (full f).mp u.property.1
    have xk : f x = k := u.property.2.1
    let S := {a : P | f a < k ∧ ¬a ≤ x}
    obtain ⟨a,ha⟩ := Set.Finite.exists_maximalFor f S S.toFinite (show S.Nonempty from ⟨v,u.property.2.2,vx⟩)
    have ak : f a < k := ha.1.1
    have pos := (ExactOrderRank.in_bounds hf a).1
    have kn := (ExactOrderRank.in_bounds hf x).2
    rw [xk] at kn
    have safe (b : P) (ab : a < b) : k < f b := by
      have nb : ¬b ≤ x := fun h => ha.1.2 (ab.le.trans h)
      have ne : f b ≠ k := fun e => nb (ExactOrderRank.range_injective hf (e.trans xk.symm)).le
      have ab' : f a < f b := lt_of_le_of_ne (f.monotone ab.le)
        (fun e => ab.ne (ExactOrderRank.range_injective hf e))
      exact (lt_or_gt_of_ne ne).elim
        (fun h => (ab'.not_ge (ha.2 ⟨h,nb⟩ ab'.le)).elim) id
    have mono : Monotone (fun b => slide36 (f a) k (f b)) := by
      intro c b cb
      rcases cb.eq_or_lt with rfl|h
      · exact le_rfl
      have lt := lt_of_le_of_ne (f.monotone h.le)
        (fun e => h.ne (ExactOrderRank.range_injective hf e))
      have guard : f c = f a → k < f b :=
        fun e => safe b ((ExactOrderRank.range_injective hf e) ▸ h)
      change slide36 (f a) k (f c) ≤ slide36 (f a) k (f b)
      unfold slide36
      split_ifs <;> omega
    let g : P →o ℕ := ⟨fun b => slide36 (f a) k (f b),mono⟩
    have good : Set.range g = Set.Icc 1 (Nat.card P) := by
      ext i
      constructor
      · rintro ⟨b,rfl⟩
        obtain ⟨lo,hi⟩ := ExactOrderRank.in_bounds hf b
        change slide36 (f a) k (f b) ∈ Set.Icc 1 (Nat.card P)
        rw [Set.mem_Icc]
        unfold slide36
        split_ifs <;> omega
      intro hi
      obtain ⟨t,ht,e⟩ := slide_range36 pos ak kn i hi
      obtain ⟨b,rfl⟩ := show t ∈ Set.range f by rw [hf]; exact ht
      exact ⟨b,e⟩
    have gx : g x = k-1 := by
      change slide36 (f a) k (f x) = _
      rw [xk]
      simp [slide36,ak.ne',ak]
    refine ⟨⟨f a-1,by omega⟩,⟨g,(full g).mpr good,gx⟩,?_⟩
    intro i
    change slide36 (f a) k (f i) = slide36 (f a-1+1) k (f i)
    rw [Nat.sub_add_cancel pos]
  choose j g hg using move
  let code := fun u : A => (j u,g u)
  have inj : Function.Injective code := by
    intro u v e
    have je : j u = j v := congrArg Prod.fst e
    have ge : g u = g v := congrArg Prod.snd e
    apply Subtype.ext
    ext i
    have lt : (j v).val+1 < k := by have h := (j v).isLt; omega
    apply unslide36 lt
    rw [← je,← hg u i,ge,je,hg v i]
  have h := Nat.card_le_card_of_injective code inj
  rw [Nat.card_prod,Nat.card_coe_set_eq,Nat.card_fin,Nat.card_coe_set_eq] at h
  exact h

end MinimumFrontier

namespace MinimumFrontier

variable {P : Type} [PartialOrder P] [Finite P]

theorem rank_neighbors36 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {x v : P} (vx : ¬v ≤ x) (xv : ¬x ≤ v) (k : ℕ)
    (hi : k ≤ Nat.card P) :
    {f ∈ F | f x = k}.ncard ≤
      (k-1) * {f ∈ F | f x = k-1}.ncard +
      (Nat.card P-k) * {f ∈ F | f x = k+1}.ncard := by
  let L := {f ∈ F | f x = k ∧ f v < k}
  let R := {f ∈ F | f x = k ∧ k < f v}
  let n := Nat.card P
  have sub : {f ∈ F | f x = k} ⊆ L ∪ R := by
    intro f hf
    have ne : f v ≠ k := fun e => vx (ExactOrderRank.range_injective
      ((full f).mp hf.1) (e.trans hf.2.symm)).le
    exact (ne.lt_or_gt).imp (fun h => ⟨hf.1,hf.2,h⟩) (fun h => ⟨hf.1,hf.2,h⟩)
  have fin : (L ∪ R).Finite := (ExactOrderRank.family_finite F full).subset
    (fun _ h => h.elim (fun a => a.1) (fun a => a.1))
  refine (Set.ncard_le_ncard sub fin).trans ((Set.ncard_union_le L R).trans
    (Nat.add_le_add (tilt_left36 F full vx k) ?_))
  let G := {g : Pᵒᵈ →o ℕ | Set.range g = Set.Icc 1 (Nat.card Pᵒᵈ)}
  let X := OrderDual.toDual x
  let V := OrderDual.toDual v
  have right := tilt_left36 G (fun _ => Iff.rfl) (x := X) (v := V) xv (n+1-k)
  have a : R.ncard = {g ∈ G | g X = n+1-k ∧ g V < n+1-k}.ncard := by
    apply reverse_count F full (fun f => f x = k ∧ k < f v) (fun g => g X = n+1-k ∧ g V < n+1-k)
    intro f hf
    have bx : f x ≤ n := (ExactOrderRank.in_bounds ((full f).mp hf) x).2
    have bv : f v ≤ n := (ExactOrderRank.in_bounds ((full f).mp hf) v).2
    change f x = k ∧ k < f v ↔ n+1-f x = n+1-k ∧ n+1-f v < n+1-k
    change k ≤ n at hi
    omega
  have b : {f ∈ F | f x = k+1}.ncard = {g ∈ G | g X = n+1-k-1}.ncard := by
    apply reverse_count F full (fun f => f x = k+1) (fun g => g X = n+1-k-1)
    intro f hf
    have bx : f x ≤ n := (ExactOrderRank.in_bounds ((full f).mp hf) x).2
    change f x = k+1 ↔ n+1-f x = n+1-k-1
    change k ≤ n at hi
    omega
  rw [a,b,show Nat.card P-k = n+1-k-1 by unfold n; omega]
  exact right

end MinimumFrontier

namespace MinimumFrontier

variable {P : Type} [PartialOrder P] [Finite P]

theorem rank_peak36 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {x v : P} (vx : ¬ v ≤ x) (xv : ¬ x ≤ v) (k m : ℕ)
    (lo : 1 ≤ k) (hi : k ≤ Nat.card P) (left : k-1 ≤ m) (right : Nat.card P-k ≤ m) :
    ((m : ℚ)+1)*prob F (fun f => f x = k) ≤ m := by
  have b : {f ∈ F | f x = k}.ncard ≤
      m * ({f ∈ F | f x = k-1}.ncard + {f ∈ F | f x = k+1}.ncard) := by
    rw [Nat.mul_add]
    exact (rank_neighbors36 F full vx xv k hi).trans
      (Nat.add_le_add (Nat.mul_le_mul_right _ left) (Nat.mul_le_mul_right _ right))
  have u : prob F (fun f => f x = k) ≤
      (m : ℚ) * (prob F (fun f => f x = k-1) + prob F (fun f => f x = k+1)) := by
    unfold prob
    rw [← add_div, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast b
  have sub : prob F (fun f => f x = k-1) + prob F (fun f => f x = k+1) ≤
      prob F (fun f => f x ≠ k) := by
    apply prob_join F full
    · intro f _ a d
      omega
    · intro f _ a
      omega
  have total : prob F (fun f => f x = k) + prob F (fun f => f x ≠ k) = 1 := by
    rw [← prob_one F full]
    apply prob_add F full
    · exact fun _ _ e ne => ne e
    · exact fun f _ => iff_of_true trivial (em (f x = k))
  linarith only [u, mul_le_mul_of_nonneg_left sub (Nat.cast_nonneg m : (0 : ℚ) ≤ m),
    congrArg (fun t : ℚ => (m : ℚ)*t) total]

end MinimumFrontier

namespace MinimumFrontier

variable {P : Type} [PartialOrder P] [Finite P]

private theorem push37 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (f : P →o ℕ) (hf' : f ∈ F) (a : P) (k : ℕ)
    (ak : f a < k) (kn : k ≤ Nat.card P) (safe : ∀ b, a < b → k < f b) :
    ∃ g ∈ F, ∀ i, g i = slide36 (f a) k (f i) := by
  have hf := (full f).mp hf'
  have pos := (ExactOrderRank.in_bounds hf a).1
  have mono : Monotone (fun b => slide36 (f a) k (f b)) := by
    intro c b cb
    rcases cb.eq_or_lt with rfl|h
    · exact le_rfl
    have lt := lt_of_le_of_ne (f.monotone h.le)
      (fun e => h.ne (ExactOrderRank.range_injective hf e))
    have guard : f c = f a → k < f b :=
      fun e => safe b ((ExactOrderRank.range_injective hf e) ▸ h)
    change slide36 (f a) k (f c) ≤ slide36 (f a) k (f b)
    unfold slide36
    split_ifs <;> omega
  let g : P →o ℕ := ⟨fun b => slide36 (f a) k (f b),mono⟩
  have good : Set.range g = Set.Icc 1 (Nat.card P) := by
    ext i
    constructor
    · rintro ⟨b,rfl⟩
      obtain ⟨lo,hi⟩ := ExactOrderRank.in_bounds hf b
      change slide36 (f a) k (f b) ∈ Set.Icc 1 (Nat.card P)
      rw [Set.mem_Icc]
      unfold slide36
      split_ifs <;> omega
    intro hi
    obtain ⟨t,ht,e⟩ := slide_range36 pos ak kn i hi
    obtain ⟨b,rfl⟩ := show t ∈ Set.range f by rw [hf]; exact ht
    exact ⟨b,e⟩
  exact ⟨g,(full g).mpr good,fun _ => rfl⟩

end MinimumFrontier

namespace MinimumFrontier

variable {P : Type} [PartialOrder P] [Finite P]

private theorem lower_rank37 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (x : P) (f : P →o ℕ) (hf : f ∈ F) : (Set.Iio x).ncard < f x := by
  have h := (full f).mp hf
  have bound : (Set.Iio x).ncard ≤ (Finset.range (f x-1)).card := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn (fun p => f p - 1) ?_ ?_
    · intro y hy
      have lt := lt_of_le_of_ne (f.monotone (Set.mem_Iio.mp hy).le)
        (fun e => (Set.mem_Iio.mp hy).ne (ExactOrderRank.range_injective h e))
      have pos := (ExactOrderRank.in_bounds h y).1
      exact Finset.mem_range.mpr (by omega)
    · intro y _ z _ eq
      have a := (ExactOrderRank.in_bounds h y).1
      have b := (ExactOrderRank.in_bounds h z).1
      apply ExactOrderRank.range_injective h
      change f y-1 = f z-1 at eq
      omega
  rw [Finset.card_range] at bound
  have pos := (ExactOrderRank.in_bounds h x).1
  omega

end MinimumFrontier

namespace MinimumFrontier

variable {P : Type} [PartialOrder P] [Finite P]

private def pull38 (j k i : ℕ) : ℕ :=
  if i = j then k else if k ≤ i ∧ i < j then i+1 else i

private theorem unpull38 {j k : ℕ} (kj : k ≤ j) : Function.Injective (pull38 j k) := by
  intro a b h
  unfold pull38 at h
  split_ifs at h <;> omega

private theorem earlier38 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {f : P →o ℕ} (hf : f ∈ F) {x : P} {i : ℕ}
    (after : i < f x) (clear : ∀ p, p < x → f p ≤ i) :
    ∃ g ∈ F, ∀ t, g t = pull38 (f x) (i+1) (f t) := by
  have h := (full f).mp hf
  let n := Nat.card P
  have bx : f x ≤ n := (ExactOrderRank.in_bounds h x).2
  rcases Nat.eq_or_lt_of_le after with e|l
  · refine ⟨f,hf,fun t => ?_⟩
    unfold pull38
    split_ifs <;> omega
  let G := {g : Pᵒᵈ →o ℕ | Set.range g = Set.Icc 1 (Nat.card Pᵒᵈ)}
  let X := OrderDual.toDual x
  have a : reverseTimes f X < n-i := by
    change n+1-f x < n-i
    omega
  have safe : ∀ p, X < p → n-i < reverseTimes f p := by
    intro p xp
    have r := clear (OrderDual.ofDual p) xp
    change n-i < n+1-f (OrderDual.ofDual p)
    omega
  obtain ⟨g,hg,move⟩ := push37 G (fun _ => Iff.rfl) (reverseTimes f) (reverse_full h)
    X (n-i) a (Nat.sub_le _ _) safe
  refine ⟨reverseTimes g,(full _).mpr (reverse_full hg),fun t => ?_⟩
  have bt : f t ≤ n := (ExactOrderRank.in_bounds h t).2
  change n+1-g (OrderDual.toDual t) = pull38 (f x) (i+1) (f t)
  rw [move]
  change n+1-slide36 (n+1-f x) (n-i) (n+1-f t) = pull38 (f x) (i+1) (f t)
  unfold slide36 pull38
  split_ifs <;> omega

end MinimumFrontier

namespace MinimumFrontier

variable {P : Type} [PartialOrder P] [Finite P]

theorem local_prior39 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (no : ¬HasBalance F) {w z t : P}
    (zw : Ahead F z w) (tz : t ≤ z) : Ahead F t w := by
  let _ := Fintype.ofFinite P
  rcases tz.eq_or_lt with h|h
  · exact h.symm ▸ zw
  exact ahead_trans (ExactOrderRank.family_finite F full) no
    (order_family_positive F full) (ahead_strict F full h) zw

end MinimumFrontier

namespace MinimumFrontier

variable {P : Type} [PartialOrder P] [Finite P]

def Next41 (F : Set (P →o ℕ)) (w v : P) :=
  Ahead F w v ∧ ∀ i, Ahead F w i → i = v ∨ Ahead F v i

end MinimumFrontier

namespace MinimumFrontier

open ExactOrderRank

variable {P : Type} [PartialOrder P] [Finite P]

noncomputable def triple42 (F : Set (P →o ℕ)) (x y z : P) : ℚ :=
  prob F (fun f => f y = f x+1 ∧ f z = f y+1)

theorem adj_eq42 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {x y : P} (xy : ¬ x ≤ y) (yx : ¬ y ≤ x) :
    prob F (fun f => f y = f x+1) = prob F (fun f => f x = f y+1) := by
  have one (a b : P) (ab : ¬a ≤ b) :
      prob F (fun f => f b = f a+1) ≤ prob F (fun f => f a = f b+1) := by
    apply change_adj F full a b ab _ _ (fun _ _ h => h)
    intro f _ h g _ ga gb _
    omega
  exact le_antisymm (one x y xy) (one y x yx)

theorem swap_left42 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {x y z : P} (xy : ¬ x ≤ y) (yx : ¬ y ≤ x) (zx : z ≠ x) (zy : z ≠ y) :
    triple42 F x y z = triple42 F y x z := by
  have one (a b : P) (ab : ¬a ≤ b) (za : z ≠ a) (zb : z ≠ b) :
      triple42 F a b z ≤ triple42 F b a z := by
    unfold triple42
    apply change_adj F full a b ab _ _ (fun _ _ h => h.1)
    rintro f _ ⟨h,k⟩ g _ ga gb keep
    rw [keep z za zb,ga,gb]
    exact ⟨h,k⟩
  exact le_antisymm (one x y xy zx zy) (one y x yx zy zx)

theorem swap_right42 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {x y z : P} (xy : ¬ x ≤ y) (yx : ¬ y ≤ x) (zx : z ≠ x) (zy : z ≠ y) :
    triple42 F z x y = triple42 F z y x := by
  have one (a b : P) (ab : ¬a ≤ b) (za : z ≠ a) (zb : z ≠ b) :
      triple42 F z a b ≤ triple42 F z b a := by
    unfold triple42
    apply change_adj F full a b ab _ _ (fun _ _ h => h.2)
    rintro f _ ⟨h,k⟩ g _ ga gb keep
    rw [keep z za zb,ga,gb]
    exact ⟨h,k⟩
  exact le_antisymm (one x y xy zx zy) (one y x yx zy zx)

omit [Finite P] in
theorem triple_zero42 (F : Set (P →o ℕ)) (x y z : P)
    (bad : y ≤ x ∨ z ≤ y ∨ z ≤ x) : triple42 F x y z = 0 := by
  have e : {f ∈ F | f y = f x+1 ∧ f z = f y+1} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro f ⟨_,h,k⟩
    rcases bad with p|p|p <;> have := f.monotone p <;> omega
  simp [triple42,prob,e]

open scoped Classical in

noncomputable def loss42 (F : Set (P →o ℕ)) (x y h : P) : ℚ :=
  if (h < x ∧ h < y) ∨ (x < h ∧ y < h)
  then triple42 F h x y + triple42 F x y h else 0

theorem local_gap42 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {x y : P} (xy : ¬ x ≤ y) (yx : ¬ y ≤ x) (h : P) :
    triple42 F x h y + triple42 F y h x + loss42 F x y h =
      triple42 F h x y + triple42 F x y h := by
  classical
  have ne : x ≠ y := fun e => xy e.le
  by_cases hx : h = x
  · subst h
    simp only [loss42,lt_self_iff_false,false_and,or_self,if_false]
    rw [triple_zero42 F x x y (.inl le_rfl),triple_zero42 F y x x (.inr (.inl le_rfl)),
      triple_zero42 F x y x (.inr (.inr le_rfl)),add_zero]
  by_cases hy : h = y
  · subst h
    simp only [loss42,lt_self_iff_false,and_false,or_self,if_false]
    rw [triple_zero42 F x y y (.inr (.inl le_rfl)),triple_zero42 F y y x (.inl le_rfl),
      triple_zero42 F y x y (.inr (.inr le_rfl)),add_zero]
  by_cases shared : (h < x ∧ h < y) ∨ (x < h ∧ y < h)
  · rw [loss42,if_pos shared]
    have a : h ≤ x ∨ y ≤ h ∨ y ≤ x :=
      shared.elim (fun t => .inl t.1.le) (fun t => .inr (.inl t.2.le))
    have b : h ≤ y ∨ x ≤ h ∨ x ≤ y :=
      shared.elim (fun t => .inl t.2.le) (fun t => .inr (.inl t.1.le))
    rw [triple_zero42 F x h y a,triple_zero42 F y h x b,zero_add,zero_add]
  rw [loss42,if_neg shared,add_zero]
  by_cases u : h ≤ x ∨ x ≤ h
  · have v : ¬ h ≤ y := by
      intro a
      exact u.elim (fun b => shared (.inl ⟨lt_of_le_of_ne b hx,lt_of_le_of_ne a hy⟩))
        (fun b => xy (b.trans a))
    have w : ¬ y ≤ h := by
      intro a
      exact u.elim (fun b => yx (a.trans b))
        (fun b => shared (.inr ⟨lt_of_le_of_ne b (Ne.symm hx),lt_of_le_of_ne a (Ne.symm hy)⟩))
    rw [swap_right42 F full v w (Ne.symm hx) ne,swap_left42 F full w v ne (Ne.symm hx),
        swap_right42 F full yx xy hy hx,add_comm]
  have v : ¬ h ≤ x := fun e => u (.inl e)
  have w : ¬ x ≤ h := fun e => u (.inr e)
  rw [swap_left42 F full w v ne.symm (Ne.symm hy),swap_right42 F full v w (Ne.symm hy) ne.symm,
      swap_left42 F full yx xy hy hx]

theorem sum_unique42 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (A : P → (P →o ℕ) → Prop)
    (un : ∀ f ∈ F, ∀ i j, A i f → A j f → i = j) (s : Finset P) :
    (∑ i ∈ s, prob F (A i)) = prob F (fun f => ∃ i ∈ s, A i f) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [prob]
  | @insert i s ni ih =>
    rw [Finset.sum_insert ni,ih]
    apply prob_add F full
    · rintro f hf a ⟨j,hj,b⟩
      exact ni ((un f hf i j a b).symm ▸ hj)
    · intro f _
      simp only [Finset.mem_insert]
      constructor
      · rintro ⟨j,e|h,b⟩
        · exact .inl (e ▸ b)
        · exact .inr ⟨j,h,b⟩
      · rintro (a|⟨j,h,b⟩)
        · exact ⟨i,.inl rfl,a⟩
        · exact ⟨j,.inr h,b⟩

end MinimumFrontier

namespace MinimumFrontier

open ExactOrderRank

variable {P : Type} [PartialOrder P] [Fintype P]

theorem sum_middle42 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P)) (x y : P) :
    (∑ h, triple42 F x h y) = prob F (fun f => f y = f x+2) := by
  let A (h : P) (f : P →o ℕ) := f h = f x + 1 ∧ f y = f h + 1
  have u (f : P →o ℕ) (hf : f ∈ F) (a b : P) (ha : A a f) (hb : A b f) : a = b :=
    range_injective ((full f).mp hf) (ha.1.trans hb.1.symm)
  have eq : {f ∈ F | ∃ h ∈ (Finset.univ : Finset P), A h f} = {f ∈ F | f y = f x+2} := by
    ext f
    constructor
    · rintro ⟨hf,h,_,a,b⟩
      exact ⟨hf,by omega⟩
    rintro ⟨hf,b⟩
    have r := (full f).mp hf
    have top := (in_bounds r y).2
    have e : f x+1 ∈ Set.range f := by rw [r]; exact ⟨by omega,by omega⟩
    obtain ⟨h,a⟩ := e
    exact ⟨hf,h,Finset.mem_univ h,a,by omega⟩
  change (∑ h, prob F (A h)) = _
  rw [sum_unique42 F full A u]
  unfold prob
  rw [eq]

theorem sum_before42 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P)) (x y : P) :
    (∑ h, triple42 F h x y) + prob F (fun f => f y = f x+1 ∧ f x = 1) =
      prob F (fun f => f y = f x+1) := by
  let A (h : P) (f : P →o ℕ) := f x = f h+1 ∧ f y = f x+1
  have u (f : P →o ℕ) (hf : f ∈ F) (a b : P) (ha : A a f) (hb : A b f) : a = b :=
    range_injective ((full f).mp hf) (Nat.succ.inj (ha.1.symm.trans hb.1))
  change (∑ h, prob F (A h)) + _ = _
  rw [sum_unique42 F full A u]
  apply prob_add F full
  · rintro f hf ⟨h,_,e,_⟩ ⟨_,p⟩
    have := (in_bounds ((full f).mp hf) h).1
    omega
  intro f hf
  constructor
  · intro step
    by_cases fst : f x = 1
    · exact .inr ⟨step,fst⟩
    have r := (full f).mp hf
    obtain ⟨low,up⟩ := in_bounds r x
    have e : f x-1 ∈ Set.range f := by rw [r]; exact ⟨by omega,by omega⟩
    obtain ⟨h,hx⟩ := e
    exact .inl ⟨h,Finset.mem_univ h,by omega,step⟩
  rintro (⟨_,_,_,h⟩|⟨h,_⟩) <;> exact h

theorem sum_after42 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P)) (x y : P) :
    (∑ h, triple42 F x y h) + prob F (fun f => f y = f x+1 ∧ f y = Nat.card P) =
      prob F (fun f => f y = f x+1) := by
  let A (h : P) (f : P →o ℕ) := f y = f x+1 ∧ f h = f y+1
  have u (f : P →o ℕ) (hf : f ∈ F) (a b : P) (ha : A a f) (hb : A b f) : a = b :=
    range_injective ((full f).mp hf) (ha.2.trans hb.2.symm)
  change (∑ h, prob F (A h)) + _ = _
  rw [sum_unique42 F full A u]
  apply prob_add F full
  · rintro f hf ⟨h,_,_,e⟩ ⟨_,p⟩
    have := (in_bounds ((full f).mp hf) h).2
    omega
  intro f hf
  constructor
  · intro step
    by_cases last : f y = Nat.card P
    · exact .inr ⟨step,last⟩
    have r := (full f).mp hf
    have up := (in_bounds r y).2
    have e : f y+1 ∈ Set.range f := by rw [r]; exact ⟨by omega,by omega⟩
    obtain ⟨h,hy⟩ := e
    exact .inl ⟨h,Finset.mem_univ h,step,hy⟩
  rintro (⟨_,_,h,_⟩|⟨h,_⟩) <;> exact h

theorem gap_identity42 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {x y : P} (xy : ¬ x ≤ y) (yx : ¬ y ≤ x) :
    prob F (fun f => f y = f x+2) + prob F (fun f => f x = f y+2) +
    (∑ h, loss42 F x y h) + prob F (fun f => f y = f x+1 ∧ f x = 1) +
    prob F (fun f => f y = f x+1 ∧ f y = Nat.card P) =
    2 * prob F (fun f => f y = f x+1) := by
  have eq := Finset.sum_congr (show (Finset.univ : Finset P) = Finset.univ from rfl)
    (fun h _ => local_gap42 F full xy yx h)
  simp only [Finset.sum_add_distrib] at eq
  rw [sum_middle42 F full x y,sum_middle42 F full y x] at eq
  linarith only [eq,sum_before42 F full x y,sum_after42 F full x y]

end MinimumFrontier

namespace MinimumFrontier

variable {P : Type} [PartialOrder P] [Finite P]

theorem gap_bound42 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {x y : P} (xy : ¬ x ≤ y) (yx : ¬ y ≤ x) :
    prob F (fun f => f y = f x+2) + prob F (fun f => f x = f y+2) ≤
    2 * prob F (fun f => f y = f x+1) := by
  classical
  let _ := Fintype.ofFinite P
  rw [← gap_identity42 F full xy yx]
  have h : 0 ≤ ∑ z, loss42 F x y z := by
    apply Finset.sum_nonneg
    intro z _
    unfold loss42
    split
    · unfold triple42 prob
      positivity
    · exact le_rfl
  have pos (A : (P →o ℕ) → Prop) : 0 ≤ prob F A := by unfold prob; positivity
  exact le_trans (le_trans (le_add_of_nonneg_right h)
    (le_add_of_nonneg_right (pos _))) (le_add_of_nonneg_right (pos _))

end MinimumFrontier

namespace MinimumFrontier

open ExactOrderRank

variable {P : Type} [PartialOrder P] [Finite P]

noncomputable def rankMass42 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P)) (x : P) : ℚ :=
  ∑ f ∈ (family_finite F full).toFinset, (f x : ℚ)

theorem comparable_rank42 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {x y : P} (lt : x < y) :
    rankMass42 F full x + F.ncard ≤ rankMass42 F full y := by
  have each : ∀ f ∈ (family_finite F full).toFinset, (f x : ℚ)+1 ≤ (f y : ℚ) := by
    intro f hf
    have ord : f x < f y := lt_of_le_of_ne (f.monotone lt.le) (fun e =>
      lt.ne (range_injective ((full f).mp ((family_finite F full).mem_toFinset.mp hf)) e))
    exact_mod_cast (show f x + 1 ≤ f y from ord)
  have h := Finset.sum_le_sum each
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,
    ← Set.ncard_eq_toFinset_card F (family_finite F full)] at h
  exact h

noncomputable def earlierCount42 (F : Set (P →o ℕ)) (a : P) : ℕ :=
  {p | Ahead F p a}.ncard

theorem score_lt42 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (no : ¬HasBalance F) {x y : P} (xy : Ahead F x y) :
    earlierCount42 F x < earlierCount42 F y := by
  classical
  let _ := Fintype.ofFinite P
  have sub : {p | Ahead F p x} ⊂ {p | Ahead F p y} :=
    ⟨fun _ h => ahead_trans (family_finite F full) no
      (order_family_positive F full) h xy,fun h => ahead_irrefl F x (h xy)⟩
  exact Set.ncard_lt_ncard sub

theorem score_next42 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (no : ¬HasBalance F) {x y : P} (next : Next41 F x y) :
    earlierCount42 F y = earlierCount42 F x + 1 := by
  classical
  let _ := Fintype.ofFinite P
  have trans {a b c : P} (ab : Ahead F a b) (bc : Ahead F b c) : Ahead F a c :=
    ahead_trans (family_finite F full) no (order_family_positive F full) ab bc
  have eq : {p | Ahead F p y} = insert x {p | Ahead F p x} := by
    ext p
    constructor
    · intro py
      by_cases e : p = x
      · exact .inl e
      right
      apply (ahead_total F full no e).resolve_right
      intro xp
      rcases next.2 p xp with h|h
      · subst p; exact ahead_irrefl F y py
      · exact ahead_irrefl F p (trans py h)
    rintro (rfl|px)
    · exact next.1
    exact trans px next.1
  unfold earlierCount42
  rw [eq,Set.ncard_insert_of_notMem (show x ∉ {p | Ahead F p x} from ahead_irrefl F x)]

end MinimumFrontier

open scoped FinsetFamily

namespace FiniteOrderCorrelation

noncomputable section

open scoped Classical

variable {P : Type} [PartialOrder P] [Fintype P]

private def center43 {m : ℕ} (p : (P → Fin (m+1)) × Fin (m+1)) : Grid m P
  | none => ⟨m - p.2.val, by omega⟩
  | some a => ⟨(p.1 a).val + (m - p.2.val), by have := (p.1 a).isLt; omega⟩

omit [PartialOrder P] [Fintype P] in
private theorem center_inj43 {m : ℕ} :
    Function.Injective (center43 (P := P) (m := m)) := by
  intro p q he
  have h := congrArg (fun f : Grid m P => (f none).val) he
  change m - p.2.val = m - q.2.val at h
  apply Prod.ext
  · funext a
    apply Fin.ext
    have b := congrArg (fun f : Grid m P => (f (some a)).val) he
    change (p.1 a).val + (m - p.2.val) = (q.1 a).val + (m - q.2.val) at b
    omega
  · apply Fin.ext
    have := p.2.isLt
    have := q.2.isLt
    omega

omit [Fintype P] in
private theorem translate_bounds43 {m : ℕ} (p : (P → Fin (m+1)) × Fin (m+1))
    (h : Monotone p.1) (x y : P) (lo : p.1 x < p.2) (hi : p.2 < p.1 y) :
    (center43 p none).val ≤ m ∧ (center43 p (some x)).val < m ∧
    m < (center43 p (some y)).val ∧
    (∀ a : P, (center43 p none).val ≤ (center43 p (some a)).val ∧
      (center43 p (some a)).val ≤ (center43 p none).val + m) ∧
    (∀ ⦃a b : P⦄, a ≤ b → (center43 p (some a)).val ≤ (center43 p (some b)).val) := by
  have hm := p.2.isLt
  change (p.1 x).val < p.2.val at lo
  change p.2.val < (p.1 y).val at hi
  simp only [center43]
  refine ⟨Nat.sub_le _ _, by omega, by omega, ?_, ?_⟩
  · intro a
    have := (p.1 a).isLt
    omega
  · intro a b hab
    exact Nat.add_le_add_right (h hab) _

private theorem translated_member43 {m : ℕ} (x y z : P) (f : Grid m P)
    (hf : Feasible m z f) (lt : (f (some x)).val < (f (some y)).val) :
    f ∈ (timeSet (m+1) [(x,y)]).image (rebase m z) := by
  refine Finset.mem_image.mpr ⟨unbase hf, mem_timeSet.mpr
    ⟨unbase_mono hf, ?_⟩, rebase_unbase hf⟩
  have h : unbase hf x < unbase hf y := by
    change (f (some x)).val - (f none).val < (f (some y)).val - (f none).val
    have := (hf.2.2.1 x).1
    omega
  simpa [Comparisons] using h

theorem gap_grid43 (m : ℕ) (x y : P) (hm : 0 < m) :
    (((timeSet m ([] : List (P × P))) ×ˢ (Finset.univ : Finset (Fin m))).filter
      (fun p => p.1 x < p.2 ∧ p.2 < p.1 y)).card *
    ((timeSet m ([] : List (P × P))).filter (fun r => r x = r y)).card ≤
    (timeSet m [(x,y)]).card * (timeSet m [(x,y)]).card := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let A := ((timeSet (k+1) ([] : List (P × P))) ×ˢ (Finset.univ : Finset (Fin (k+1)))).filter
    (fun p => p.1 x < p.2 ∧ p.2 < p.1 y)
  let B := (timeSet (k+1) ([] : List (P × P))).filter (fun r => r x = r y)
  let C := timeSet (k+1) [(x,y)]
  let S := A.image center43
  let T := B.image (rebase k x)
  have cs : S.card = A.card := Finset.card_image_of_injective _ center_inj43
  have ct : T.card = B.card := by
    apply Finset.card_image_of_injective
    intro r s e
    have h : center43 (r,r x) = center43 (s,s x) := by
      funext a
      cases a with
      | none => exact congrFun e none
      | some t => exact congrFun e (some t)
    exact congrArg Prod.fst (center_inj43 h)
  have both (f g : Grid k P) (sf : f ∈ S) (tg : g ∈ T) :
      f ⊓ g ∈ C.image (rebase k y) ∧ f ⊔ g ∈ C.image (rebase k x) := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp sf
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp tg
    obtain ⟨pa,px,py⟩ := Finset.mem_filter.mp hp
    obtain ⟨rb,eq⟩ := Finset.mem_filter.mp hr
    obtain ⟨fa,fx,fy,fb,fm⟩ := translate_bounds43 p
      (mem_timeSet.mp (Finset.mem_product.mp pa).1).1 x y px py
    obtain ⟨ga,gx,gb,gm⟩ := rebase_feasible (w := x) (mem_timeSet.mp rb).1
    have gy : (rebase k x r (some y)).val = k := by
      change (r y).val + (k - (r x).val) = k
      rw [← eq]
      exact gx
    constructor
    · apply translated_member43
      · refine ⟨?_, ?_, ?_, ?_⟩
        · rw [val_inf]
          exact (min_le_left _ _).trans fa
        · rw [val_inf,gy,min_eq_right fy.le]
        · intro a
          rw [val_inf,val_inf]
          exact ⟨min_le_min (fb a).1 (gb a).1,
            min_add _ _ k ▸ min_le_min (fb a).2 (gb a).2⟩
        · intro a b hab
          simp only [val_inf]
          exact min_le_min (fm hab) (gm hab)
      · rw [val_inf,val_inf,gx,gy,min_eq_left fx.le,min_eq_right fy.le]
        exact fx
    · apply translated_member43
      · refine ⟨?_, ?_, ?_, ?_⟩
        · rw [val_sup]
          exact max_le fa ga
        · rw [val_sup,gx,max_eq_right fx.le]
        · intro a
          rw [val_sup,val_sup]
          exact ⟨max_le_max (fb a).1 (gb a).1,
            max_add _ _ k ▸ max_le_max (fb a).2 (gb a).2⟩
        · intro a b hab
          simp only [val_sup]
          exact max_le_max (fm hab) (gm hab)
      · rw [val_sup,val_sup,gx,gy,max_eq_right fx.le,max_eq_left fy.le]
        exact fy
  have il : S ⊼ T ⊆ C.image (rebase k y) := by
    intro z hz
    obtain ⟨f,sf,g,tg,rfl⟩ := Finset.mem_infs.mp hz
    exact (both f g sf tg).1
  have su : S ⊻ T ⊆ C.image (rebase k x) := by
    intro z hz
    obtain ⟨f,sf,g,tg,rfl⟩ := Finset.mem_sups.mp hz
    exact (both f g sf tg).2
  change A.card * B.card ≤ C.card * C.card
  rw [← cs, ← ct]
  exact (Finset.le_card_infs_mul_card_sups S T).trans
    (Nat.mul_le_mul ((Finset.card_le_card il).trans Finset.card_image_le)
      ((Finset.card_le_card su).trans Finset.card_image_le))

private theorem ordered_approx43 (x y : P) (W : ℕ) :
    ∃ M : ℕ, ∀ m ≥ M,
      (oneBasedOrders [(x,y)]).ncard * m.choose (Fintype.card P) ≤ (timeSet m [(x,y)]).card ∧
      W * (timeSet m [(x,y)]).card ≤ (W * (oneBasedOrders [(x,y)]).ncard + 1) * m.choose (Fintype.card P) := by
  rw [oneBasedOrders_ncard]
  let n := Fintype.card P
  let C := n^2 * (n+1)^(n-1) * n.factorial
  refine ⟨n + (1+W*C), ?_⟩
  intro m hm
  have h := timeSet_between m [(x,y)]
  rw [injectiveTimes_factor] at h
  refine ⟨h.1, ?_⟩
  let k := m - n
  have hk : 1+W*C ≤ k := by dsimp [k]; omega
  have he : m = n + k := by dsimp [k]; omega
  let R := (collisions m P).card
  let K := m.choose n
  have hR : k*R ≤ C*K := by
    by_cases hn : 0 < n
    · apply (Nat.mul_le_mul_left k (collision_bound m (P := P))).trans
      change k*(n^2*m^(n-1)) ≤ C*m.choose n
      rw [he]
      exact tie_error_growth n k hn (by omega)
    · have b : R ≤ n^2*m^(n-1) := collision_bound m (P := P)
      have z : n = 0 := by omega
      simp [z] at b
      simp [b]
  have small : W*R ≤ K := by
    by_contra! bad
    have g := Nat.mul_le_mul_left C bad.le
    have p := (Nat.mul_le_mul_right R hk).trans hR
    have a : 0 < R := by
      by_contra! e
      have z : R = 0 := by omega
      simp [z] at bad
    nlinarith only [g,p,a]
  have ub : (timeSet m [(x,y)]).card ≤ (injectiveTimes (Fintype.card P) [(x,y)]).card*K + R := h.2
  change W * (timeSet m [(x,y)]).card ≤ (W * (injectiveTimes (Fintype.card P) [(x,y)]).card + 1) * K
  rw [add_mul,one_mul,mul_assoc]
  exact (Nat.mul_le_mul_left _ ub).trans (by rw [mul_add]; exact Nat.add_le_add_left small _)

end

end FiniteOrderCorrelation

namespace FiniteOrderCorrelation

noncomputable section

open scoped Classical

private theorem marked_image43 {A : Type} [Fintype A] {m n : ℕ}
    {r : A → Fin n} (hr : Function.Surjective r)
    {s : Finset (Fin m)} (hs : s.card = n) :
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

private theorem marked_cancel43 {m n : ℕ} {s t : Finset (Fin m)}
    (hs : s.card = n) (ht : t.card = n) (he : s = t) {i j : Fin n}
    (h : s.orderEmbOfFin hs i = t.orderEmbOfFin ht j) : i = j := by
  subst t
  exact (s.orderEmbOfFin hs).injective h

variable {P : Type} [PartialOrder P] [Fintype P]

set_option maxHeartbeats 1000000 in
theorem marked_lower43 (m : ℕ) (x y : P) (F : Finset (P →o ℕ))
    (hF : ∀ f ∈ F, f ∈ oneBasedOrders [(x,y)]) :
    (∑ f ∈ F, (f y - f x)) * m.choose (Fintype.card P + 1) ≤
      (((timeSet m ([] : List (P × P))) ×ˢ (Finset.univ : Finset (Fin m))).filter
        (fun p => p.1 x < p.2 ∧ p.2 < p.1 y)).card := by
  let n := Fintype.card P
  let gaps : Finset (Σ _ : P →o ℕ, ℕ) :=
    F.sigma (fun f => Finset.Ico (f x) (f y))
  let choices := (Finset.univ : Finset (Fin m)).powersetCard (n + 1)
  let src := gaps ×ˢ choices
  let dst := ((timeSet m ([] : List (P × P))) ×ˢ (Finset.univ : Finset (Fin m))).filter
    (fun p => p.1 x < p.2 ∧ p.2 < p.1 y)
  have src_card : src.card = (∑ f ∈ F, (f y - f x)) * m.choose (Fintype.card P + 1) := by
    simp [src, gaps, choices, n, Finset.card_sigma, Finset.card_powersetCard]
  rw [← src_card]
  let f (p : ↥src) : P →o ℕ := p.val.1.1
  let j (p : ↥src) : ℕ := p.val.1.2
  let s (p : ↥src) : Finset (Fin m) := p.val.2
  have full (p : ↥src) : Set.range (f p) = Set.Icc 1 n := by
    have hf : f p ∈ F := (Finset.mem_sigma.mp (Finset.mem_product.mp p.property).1).1
    exact (hF _ hf).1
  have bounds (p : ↥src) (a : P) : 1 ≤ f p a ∧ f p a ≤ n := by
    have ha : f p a ∈ Set.range (f p) := ⟨a, rfl⟩
    rw [full p] at ha
    exact ha
  have gap (p : ↥src) : f p x ≤ j p ∧ j p < f p y :=
    Finset.mem_Ico.mp (Finset.mem_sigma.mp (Finset.mem_product.mp p.property).1).2
  have top (p : ↥src) : j p < n := lt_of_lt_of_le (gap p).2 (bounds p y).2
  have sc (p : ↥src) : (s p).card = n + 1 :=
    (Finset.mem_powersetCard.mp (Finset.mem_product.mp p.property).2).2
  let rank (p : ↥src) : Option P → Fin (n + 1)
    | none => ⟨j p, Nat.lt_succ_of_lt (top p)⟩
    | some a => ⟨if f p a ≤ j p then f p a - 1 else f p a, by
        have hb := bounds p a
        split_ifs <;> omega⟩
  have onto (p : ↥src) : Function.Surjective (rank p) := by
    intro k
    rcases lt_trichotomy k.val (j p) with hk | hk | hk
    · have h : k.val + 1 ∈ Set.range (f p) := by
        rw [full p]
        have ht := top p
        exact Set.mem_Icc.mpr ⟨by omega, by omega⟩
      obtain ⟨a, ha⟩ := h
      refine ⟨some a, Fin.ext ?_⟩
      change (if f p a ≤ j p then f p a - 1 else f p a) = k.val
      split_ifs <;> omega
    · exact ⟨none, Fin.ext hk.symm⟩
    · have h : k.val ∈ Set.range (f p) := by
        rw [full p]
        have ht := k.isLt
        exact Set.mem_Icc.mpr ⟨by omega, by omega⟩
      obtain ⟨a, ha⟩ := h
      refine ⟨some a, Fin.ext ?_⟩
      change (if f p a ≤ j p then f p a - 1 else f p a) = k.val
      split_ifs <;> omega
  let emb (p : ↥src) := (s p).orderEmbOfFin (sc p)
  let time (p : ↥src) : Option P → Fin m := emb p ∘ rank p
  let code (p : ↥src) : (P → Fin m) × Fin m :=
    (fun a => time p (some a), time p none)
  have valid (p : ↥src) : code p ∈ dst := by
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨mem_timeSet.mpr ⟨?_, ?_⟩, Finset.mem_univ _⟩, ?_, ?_⟩
    · intro a b hab
      apply (emb p).monotone
      have hm := (f p).monotone hab
      change (if f p a ≤ j p then f p a - 1 else f p a) ≤
        (if f p b ≤ j p then f p b - 1 else f p b)
      split_ifs <;> omega
    · simp [Comparisons]
    · apply (emb p).strictMono
      have hx := bounds p x
      have hg := gap p
      change (if f p x ≤ j p then f p x - 1 else f p x) < j p
      split_ifs <;> omega
    · apply (emb p).strictMono
      have hg := gap p
      change j p < (if f p y ≤ j p then f p y - 1 else f p y)
      split_ifs <;> omega
  have inj : Function.Injective code := by
    intro p q eq
    have he : time p = time q := by
      funext a
      cases a with
      | none => exact congrArg Prod.snd eq
      | some a => exact congrFun (congrArg Prod.fst eq) a
    have hs : s p = s q := by
      calc
        s p = Finset.univ.image (time p) := (marked_image43 (onto p) (sc p)).symm
        _ = Finset.univ.image (time q) := congrArg (Finset.univ.image) he
        _ = s q := marked_image43 (onto q) (sc q)
    have hr : rank p = rank q := by
      funext a
      exact marked_cancel43 (sc p) (sc q) hs (congrFun he a)
    have hj : j p = j q := congrArg Fin.val (congrFun hr none)
    have hf : f p = f q := by
      ext a
      have h := congrArg Fin.val (congrFun hr (some a))
      change (if f p a ≤ j p then f p a - 1 else f p a) =
        (if f q a ≤ j q then f q a - 1 else f q a) at h
      have hp := bounds p a
      have hq := bounds q a
      split_ifs at h <;> omega
    apply Subtype.ext
    apply Prod.ext
    · change (⟨f p, j p⟩ : Σ _ : P →o ℕ, ℕ) = ⟨f q, j q⟩
      rw [hf, hj]
    · exact hs
  let put (p : ↥src) : ↥dst := ⟨code p, valid p⟩
  have hi : Function.Injective put :=
    fun _ _ eq => inj (congrArg Subtype.val eq)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective put hi

end

end FiniteOrderCorrelation

namespace FiniteOrderCorrelation

noncomputable section

open scoped Classical

variable {P : Type} [PartialOrder P] [Fintype P]

private def adjacentOrders43 (x y : P) : Set (P →o ℕ) :=
  {f ∈ oneBasedOrders ([(x,y)] : List (P × P)) | f x + 1 = f y}

private theorem adjacentBounds43 {x y : P} {f : P →o ℕ}
    (hf : f ∈ adjacentOrders43 x y) (a : P) :
    1 ≤ f a ∧ f a ≤ Fintype.card P := by
  have hr : Set.range f = Set.Icc 1 (Fintype.card P) := hf.1.1
  have ha : f a ∈ Set.range f := ⟨a, rfl⟩
  rw [hr] at ha
  exact ha

private theorem adjacentFinite43 (x y : P) : (adjacentOrders43 x y).Finite := by
  apply Set.Finite.of_finite_image (f := fun f : P →o ℕ => (f : P → ℕ))
  · apply Set.Finite.subset (Set.Finite.pi (fun _ : P => Set.finite_Icc 1 (Fintype.card P)))
    rintro _ ⟨f, hf, rfl⟩ a _
    exact adjacentBounds43 hf a
  · intro a _ b _ h
    exact DFunLike.coe_injective h

private theorem adjacentInjective43 {x y : P} {f : P →o ℕ}
    (hf : f ∈ adjacentOrders43 x y) : Function.Injective f := by
  have hr : Set.range f = Set.Icc 1 (Fintype.card P) := hf.1.1
  have him : (Finset.univ.image f : Finset ℕ) = Finset.Icc 1 (Fintype.card P) := by
    ext k
    simpa using Set.ext_iff.mp hr k
  have hc : (Finset.univ.image f : Finset ℕ).card = (Finset.univ : Finset P).card := by
    rw [him]
    simp
  simpa using Finset.card_image_iff.mp hc

private def collapseRank43 {x y : P} {f : P →o ℕ}
    (hf : f ∈ adjacentOrders43 x y) (a : P) : Fin (Fintype.card P - 1) :=
  ⟨if f a ≤ f x then f a - 1 else f a - 2, by
    have ha := adjacentBounds43 hf a
    have hx := adjacentBounds43 hf x
    have hy := adjacentBounds43 hf y
    have he : f x + 1 = f y := hf.2
    split <;> omega⟩

private theorem collapseMono43 {x y : P} {f : P →o ℕ}
    (hf : f ∈ adjacentOrders43 x y) : Monotone (collapseRank43 hf) := by
  intro a b hab
  have h := f.monotone hab
  change (if f a ≤ f x then f a - 1 else f a - 2) ≤
    (if f b ≤ f x then f b - 1 else f b - 2)
  split_ifs <;> omega

private theorem collapseTie43 {x y : P} {f : P →o ℕ}
    (hf : f ∈ adjacentOrders43 x y) : collapseRank43 hf x = collapseRank43 hf y := by
  apply Fin.ext
  have he : f x + 1 = f y := hf.2
  change (if f x ≤ f x then f x - 1 else f x - 2) =
    (if f y ≤ f x then f y - 1 else f y - 2)
  split_ifs <;> omega

private theorem collapseSurj43 {x y : P} {f : P →o ℕ}
    (hf : f ∈ adjacentOrders43 x y) : Function.Surjective (collapseRank43 hf) := by
  intro j
  have hj : j.val < Fintype.card P - 1 := j.isLt
  have hr : Set.range f = Set.Icc 1 (Fintype.card P) := hf.1.1
  by_cases hx : j.val < f x
  · have hm : j.val + 1 ∈ Set.range f := by
      rw [hr]
      exact Set.mem_Icc.mpr ⟨by omega, by omega⟩
    obtain ⟨a, ha⟩ := hm
    refine ⟨a, Fin.ext ?_⟩
    change (if f a ≤ f x then f a - 1 else f a - 2) = j.val
    split <;> omega
  · have hm : j.val + 2 ∈ Set.range f := by
      rw [hr]
      exact Set.mem_Icc.mpr ⟨by omega, by omega⟩
    obtain ⟨a, ha⟩ := hm
    refine ⟨a, Fin.ext ?_⟩
    change (if f a ≤ f x then f a - 1 else f a - 2) = j.val
    split <;> omega

private theorem collapseRecover43 {x y : P} {f g : P →o ℕ}
    (hf : f ∈ adjacentOrders43 x y) (hg : g ∈ adjacentOrders43 x y)
    (he : collapseRank43 hf = collapseRank43 hg) : f = g := by
  have eq (a : P) : (if f a ≤ f x then f a - 1 else f a - 2) =
      (if g a ≤ g x then g a - 1 else g a - 2) :=
    congrArg Fin.val (congrFun he a)
  have fx := adjacentBounds43 hf x
  have gx := adjacentBounds43 hg x
  have ex : f x = g x := by
    have h := eq x
    split_ifs at h <;> omega
  have fy : f x + 1 = f y := hf.2
  have gy : g x + 1 = g y := hg.2
  ext a
  by_cases ay : a = y
  · subst a
    omega
  · have nf : f a ≠ f y := fun h => ay (adjacentInjective43 hf h)
    have ng : g a ≠ g y := fun h => ay (adjacentInjective43 hg h)
    have fa := adjacentBounds43 hf a
    have ga := adjacentBounds43 hg a
    have h := eq a
    split_ifs at h <;> omega

omit [PartialOrder P] in
private theorem collapseImage43 {m n : ℕ} {r : P → Fin n}
    (hr : Function.Surjective r) {s : Finset (Fin m)} (hs : s.card = n) :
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

omit [PartialOrder P] in
private theorem collapsePlace43 {m n : ℕ} {r r' : P → Fin n}
    (hr : Function.Surjective r) (hr' : Function.Surjective r')
    {s s' : Finset (Fin m)} (hs : s.card = n) (hs' : s'.card = n)
    (he : s.orderEmbOfFin hs ∘ r = s'.orderEmbOfFin hs' ∘ r') :
    r = r' ∧ s = s' := by
  have hss : s = s' := by
    calc
      s = Finset.univ.image (s.orderEmbOfFin hs ∘ r) := (collapseImage43 hr hs).symm
      _ = Finset.univ.image (s'.orderEmbOfFin hs' ∘ r') := congrArg (Finset.univ.image) he
      _ = s' := collapseImage43 hr' hs'
  subst s'
  refine ⟨?_, rfl⟩
  funext a
  exact (s.orderEmbOfFin hs).injective (congrFun he a)

theorem collapse_lower43 (m : ℕ) (x y : P) (_ne : x ≠ y) :
    {f ∈ oneBasedOrders ([(x,y)] : List (P × P)) | f x + 1 = f y}.ncard *
      m.choose (Fintype.card P - 1) ≤
      ((timeSet m ([] : List (P × P))).filter (fun r => r x = r y)).card := by
  classical
  let fin := adjacentFinite43 x y
  let ranks := fin.toFinset
  let choices := (Finset.univ : Finset (Fin m)).powersetCard (Fintype.card P - 1)
  let pairs := ranks ×ˢ choices
  have hr (p : ↥pairs) : p.val.1 ∈ adjacentOrders43 x y :=
    fin.mem_toFinset.mp (Finset.mem_product.mp p.property).1
  have hs (p : ↥pairs) : p.val.2.card = Fintype.card P - 1 :=
    (Finset.mem_powersetCard.mp (Finset.mem_product.mp p.property).2).2
  let encode (p : ↥pairs) : P → Fin m :=
    p.val.2.orderEmbOfFin (hs p) ∘ collapseRank43 (hr p)
  have hle : pairs.attach.card ≤
      ((timeSet m ([] : List (P × P))).filter (fun r => r x = r y)).card := by
    refine Finset.card_le_card_of_injOn encode ?_ ?_
    · intro p _
      refine Finset.mem_filter.mpr ⟨mem_timeSet.mpr ⟨?_, ?_⟩, ?_⟩
      · exact (p.val.2.orderEmbOfFin (hs p)).monotone.comp (collapseMono43 (hr p))
      · simp [Comparisons]
      · exact congrArg (p.val.2.orderEmbOfFin (hs p)) (collapseTie43 (hr p))
    · intro p _ q _ he
      have h := collapsePlace43 (collapseSurj43 (hr p)) (collapseSurj43 (hr q))
        (hs p) (hs q) he
      exact Subtype.ext (Prod.ext (collapseRecover43 (hr p) (hr q) h.1) h.2)
  have hchoices : choices.card = m.choose (Fintype.card P - 1) := by
    simp [choices, Finset.card_powersetCard]
  change (adjacentOrders43 x y).ncard * _ ≤ _
  rw [Set.ncard_eq_toFinset_card _ fin, ← hchoices, ← Finset.card_product]
  rw [Finset.card_attach] at hle
  exact hle

end

end FiniteOrderCorrelation

namespace FiniteOrderCorrelation

private theorem choose_neighbors43 (m n : ℕ) (hn : 0 < n) (hm : n ≤ m) :
    (n+1) * (m-n+1) * (m.choose (n+1) * m.choose (n-1)) =
      n * (m-n) * (m.choose n * m.choose n) := by
  have prev := consecutive_choose m (n-1)
  rw [show n-1+1 = n by omega, show m-(n-1) = m-n+1 by omega] at prev
  calc
    _ = ((n+1) * m.choose (n+1)) * ((m-n+1) * m.choose (n-1)) := by ring
    _ = ((m-n) * m.choose n) * (n * m.choose n) := by
      rw [consecutive_choose m n, ← prev]
    _ = _ := by ring

private theorem remove_offset43 (x y d : ℕ) (hd : y < d)
    (h : x*d ≤ y*(d+1)) : x ≤ y := by
  by_contra! bad
  have lower := Nat.mul_le_mul_right d (show y+1 ≤ x from bad)
  rw [add_mul, one_mul] at lower
  rw [mul_add, mul_one] at h
  omega

private theorem remove_square43 (x p C W : ℕ) (hw : p*(C+C+1) < W)
    (h : x*(W*W) ≤ p*((W*C+1)*(W*C+1))) : x ≤ p*(C*C) := by
  have pw : 0 < W := Nat.lt_of_le_of_lt (Nat.zero_le _) hw
  have err : p*(C+C)*W + p*W < W*W := by
    calc
      _ = p*(C+C+1)*W := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right hw pw
  have small := Nat.le_mul_of_pos_right p pw
  have upper : p*((W*C+1)*(W*C+1)) < (p*(C*C)+1)*(W*W) := by
    calc
      _ = p*(C*C)*(W*W) + (p*(C+C)*W + p) := by ring
      _ < p*(C*C)*(W*W) + W*W := by omega
      _ = _ := by ring
  by_contra! bad
  have lower := Nat.mul_le_mul_right (W*W) (show p*(C*C)+1 ≤ x from bad)
  exact (not_lt_of_ge (lower.trans h)) upper

theorem grid_transfer43 (n A B C : ℕ) (hn : 0 < n)
    (h : ∀ W : ℕ, ∃ M : ℕ, ∀ m ≥ M,
      (A * m.choose (n+1)) * (B * m.choose (n-1)) * (W*W) ≤
        ((W*C+1) * m.choose n) * ((W*C+1) * m.choose n)) :
    n * (A*B) ≤ (n+1)*(C*C) := by
  let W := (n+1)*(C+C+1)+1
  let U := W*C+1
  let Y := (n+1)*(U*U)
  obtain ⟨M, hM⟩ := h W
  let m := M+n+Y+1
  have hmn : n ≤ m := by unfold m; omega
  have hm := hM m (by unfold m; omega)
  have pos : 0 < m.choose n := Nat.choose_pos hmn
  have key : n*(A*B)*(W*W)*(m-n) ≤ Y*(m-n+1) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos pos pos)
    calc
      _ = ((A*B)*(W*W)) * (n*(m-n)*(m.choose n*m.choose n)) := by ring
      _ = ((A*B)*(W*W)) * ((n+1)*(m-n+1)*(m.choose (n+1)*m.choose (n-1))) := by
        rw [choose_neighbors43 m n hn hmn]
      _ = (n+1)*(m-n+1)*((A*m.choose (n+1))*(B*m.choose (n-1))*(W*W)) := by ring
      _ ≤ (n+1)*(m-n+1)*((U*m.choose n)*(U*m.choose n)) :=
        Nat.mul_le_mul_left _ hm
      _ = _ := by unfold Y; ring
  have ct := remove_offset43 _ Y (m-n) (by unfold m; omega) key
  exact remove_square43 (n*(A*B)) (n+1) C W (Nat.lt_succ_self _) ct

end FiniteOrderCorrelation

namespace FiniteOrderCorrelation

noncomputable section

open scoped Classical

variable {P : Type} [PartialOrder P] [Fintype P]

theorem weak_moment43 (x y : P) (ne : x ≠ y) (F : Finset (P →o ℕ))
    (hF : ∀ f, f ∈ F ↔ f ∈ oneBasedOrders [(x,y)]) :
    Fintype.card P * ((∑ f ∈ F, (f y - f x)) *
      (F.filter (fun f => f x + 1 = f y)).card) ≤ (Fintype.card P + 1)*(F.card*F.card) := by
  have pc : 0 < Fintype.card P := Fintype.card_pos_iff.mpr ⟨x⟩
  have e : (oneBasedOrders [(x,y)]).ncard = F.card := by
    have ht : oneBasedOrders [(x,y)] = (F : Set (P →o ℕ)) := Set.ext (fun f => (hF f).symm)
    rw [ht, Set.ncard_coe_finset]
  have b : {f ∈ oneBasedOrders [(x,y)] | f x + 1 = f y}.ncard =
      (F.filter (fun f => f x + 1 = f y)).card := by
    have ht : {f ∈ oneBasedOrders [(x,y)] | f x + 1 = f y} =
        ((F.filter (fun f => f x + 1 = f y)) : Set (P →o ℕ)) := by
      ext f
      simp only [Finset.mem_coe, Finset.mem_filter, hF, Set.mem_ofPred_eq]
    rw [ht, Set.ncard_coe_finset]
  apply grid_transfer43 _ _ _ _ pc
  intro W
  obtain ⟨M, hu⟩ := ordered_approx43 x y W
  refine ⟨M+1, ?_⟩
  intro m hm
  have hi := (hu m (by omega)).2
  rw [e] at hi
  have lo := collapse_lower43 m x y ne
  rw [b] at lo
  have c := (Nat.mul_le_mul (marked_lower43 m x y F (fun f h => (hF f).mp h)) lo).trans
    (gap_grid43 m x y (by omega))
  apply (Nat.mul_le_mul_right (W*W) c).trans
  let K := (timeSet m [(x,y)]).card
  have sq : K * K * (W * W) = (W*K) * (W*K) := by ring
  rw [sq]
  exact Nat.mul_le_mul hi hi

end

end FiniteOrderCorrelation

namespace FiniteOrderCorrelation

noncomputable section

open scoped Classical

def Realizes43 (n A B C : ℕ) : Prop :=
  ∃ (P : Type) (o : PartialOrder P) (t : Fintype P),
    letI : PartialOrder P := o
    letI : Fintype P := t
    ∃ (x y : P) (F : Finset (P →o ℕ)),
      x ≠ y ∧ (∀ f, f ∈ F ↔ f ∈ oneBasedOrders [(x,y)]) ∧
      Fintype.card P = n ∧
      A = (∑ f ∈ F, (f y - f x)) ∧
      B = (F.filter (fun f => f x + 1 = f y)).card ∧ C = F.card

namespace Pad43

inductive Label (P : Type) where
  | old (p : P)
  | last

variable {P : Type}

def opt (P : Type) : Option P ≃ Label P where
  toFun
    | none => .last
    | some p => .old p
  invFun
    | .last => none
    | .old p => some p
  left_inv a := by cases a <;> rfl
  right_inv a := by cases a <;> rfl

instance [Fintype P] : Fintype (Label P) :=
  Fintype.ofEquiv (Option P) (opt P)

theorem card_label (P : Type) [Fintype P] :
    Fintype.card (Label P) = Fintype.card P + 1 := by
  rw [← Fintype.card_congr (opt P), Fintype.card_option]

variable [PartialOrder P]

def relates : Label P → Label P → Prop
  | .old p, .old q => p ≤ q
  | .last, .old _ => False
  | _, .last => True

instance : PartialOrder (Label P) where
  le := relates
  le_refl a := by
    cases a with
    | old p => exact le_refl p
    | last => exact True.intro
  le_trans a b c ab bc := by
    change relates a b at ab
    change relates b c at bc
    cases a <;> cases b <;> cases c <;> simp [relates] at ab bc ⊢
    exact le_trans ab bc
  le_antisymm a b ab ba := by
    change relates a b at ab
    change relates b a at ba
    cases a <;> cases b <;> simp [relates] at ab ba ⊢
    exact le_antisymm ab ba

variable [Fintype P]

def value (f : P →o ℕ) : Label P → ℕ
  | .old p => f p
  | .last => max (Fintype.card P + 1) (Finset.univ.sup (fun p => f p))

def extend (f : P →o ℕ) : Label P →o ℕ := by
  refine ⟨value f, ?_⟩
  intro a b h
  cases a with
  | old p =>
    cases b with
    | old q => exact f.monotone (show p ≤ q from h)
    | last =>
      have s : Finset.univ.sup (fun i => f i) ≤ Finset.univ.sup (fun i => f i) := le_rfl
      exact ((Finset.sup_le_iff.mp s) p (Finset.mem_univ p)).trans (le_max_right _ _)
  | last =>
    cases b with
    | old q => exact False.elim (show False from h)
    | last => exact le_rfl

def embed : (P →o ℕ) ↪ (Label P →o ℕ) where
  toFun := extend
  inj' := by
    intro f g h
    ext p
    exact DFunLike.congr_fun h (.old p)

def restrict (g : Label P →o ℕ) : P →o ℕ :=
  ⟨fun p => g (.old p), fun _ _ h => g.monotone h⟩

theorem one (x y : P) (f : P →o ℕ) :
    f ∈ oneBasedOrders [(x,y)] ↔
    Set.range f = Set.Icc 1 (Fintype.card P) ∧ f x < f y := by
  simp [oneBasedOrders]

omit [Fintype P] in
theorem bounds {f : P →o ℕ} {n : ℕ}
    (h : Set.range f = Set.Icc 1 n) (p : P) : 1 ≤ f p ∧ f p ≤ n := by
  have hp : f p ∈ Set.range f := ⟨p,rfl⟩
  rw [h] at hp
  exact hp

theorem rank_inj {f : P →o ℕ}
    (hr : Set.range f = Set.Icc 1 (Fintype.card P)) : Function.Injective f := by
  have hImage : (Finset.univ.image f : Finset ℕ) = Finset.Icc 1 (Fintype.card P) := by
    ext k
    simpa using Set.ext_iff.mp hr k
  have hCard : (Finset.univ.image f : Finset ℕ).card = (Finset.univ : Finset P).card := by
    rw [hImage]
    simp
  simpa using Finset.card_image_iff.mp hCard

theorem last_rank {f : P →o ℕ}
    (h : Set.range f = Set.Icc 1 (Fintype.card P)) :
    extend f .last = Fintype.card P + 1 := by
  change max (Fintype.card P + 1) (Finset.univ.sup (fun p => f p)) = _
  apply max_eq_left
  apply Finset.sup_le_iff.mpr
  intro p _
  exact (bounds h p).2.trans (Nat.le_succ _)

theorem extend_range {f : P →o ℕ}
    (h : Set.range f = Set.Icc 1 (Fintype.card P)) :
    Set.range (extend f) = Set.Icc 1 (Fintype.card (Label P)) := by
  rw [card_label]
  ext k
  constructor
  · rintro ⟨p,rfl⟩
    cases p with
    | old p => exact ⟨(bounds h p).1, (bounds h p).2.trans (Nat.le_succ _)⟩
    | last =>
      rw [last_rank h]
      exact ⟨by omega, le_rfl⟩
  · intro hk
    obtain ⟨hl,hu⟩ := Set.mem_Icc.mp hk
    by_cases e : k = Fintype.card P + 1
    · exact ⟨.last,(last_rank h).trans e.symm⟩
    have m : k ∈ Set.range f := by
      rw [h]
      exact ⟨hl,by omega⟩
    obtain ⟨p,hp⟩ := m
    exact ⟨.old p,hp⟩

theorem restrict_range {g : Label P →o ℕ}
    (h : Set.range g = Set.Icc 1 (Fintype.card (Label P))) :
    Set.range (restrict g) = Set.Icc 1 (Fintype.card P) ∧
      extend (restrict g) = g := by
  have inj := rank_inj h
  rw [card_label] at h
  have top : g .last = Fintype.card P + 1 := by
    have mem : Fintype.card P + 1 ∈ Set.range g := by
      rw [h]
      exact ⟨by omega,le_rfl⟩
    obtain ⟨p,hp⟩ := mem
    have le : p ≤ Label.last := by cases p <;> exact True.intro
    exact le_antisymm (bounds h .last).2 (hp ▸ g.monotone le)
  have hr : Set.range (restrict g) = Set.Icc 1 (Fintype.card P) := by
    ext k
    constructor
    · rintro ⟨p,rfl⟩
      change 1 ≤ g (.old p) ∧ g (.old p) ≤ Fintype.card P
      have b := bounds h (.old p)
      have ne : g (.old p) ≠ g .last := by
        intro eq
        cases inj eq
      omega
    · intro hk
      obtain ⟨hl,hu⟩ := Set.mem_Icc.mp hk
      have m : k ∈ Set.range g := by
        rw [h]
        exact ⟨hl,by omega⟩
      obtain ⟨p,hp⟩ := m
      cases p with
      | old p => exact ⟨p,hp⟩
      | last => omega
  refine ⟨hr,?_⟩
  ext p
  cases p with
  | old p => rfl
  | last => exact (last_rank hr).trans top.symm

theorem image_full (x y : P) (F : Finset (P →o ℕ))
    (hF : ∀ f, f ∈ F ↔ f ∈ oneBasedOrders [(x,y)]) :
    ∀ g, g ∈ F.map embed ↔ g ∈ oneBasedOrders [(Label.old x,Label.old y)] := by
  intro g
  rw [one]
  constructor
  · intro hg
    obtain ⟨f,hf,rfl⟩ := Finset.mem_map.mp hg
    obtain ⟨hr,lt⟩ := (one x y f).mp ((hF f).mp hf)
    exact ⟨extend_range hr,lt⟩
  · rintro ⟨hr,lt⟩
    obtain ⟨rf,eq⟩ := restrict_range hr
    exact Finset.mem_map.mpr
      ⟨restrict g, (hF _).mpr ((one x y _).mpr ⟨rf,lt⟩),eq⟩

theorem image_adj (x y : P) (F : Finset (P →o ℕ)) :
    (F.map embed).filter (fun g => g (.old x) + 1 = g (.old y)) =
      (F.filter (fun f => f x + 1 = f y)).map embed := by
  ext g
  constructor
  · intro hg
    obtain ⟨hm,ha⟩ := Finset.mem_filter.mp hg
    obtain ⟨f,hf,rfl⟩ := Finset.mem_map.mp hm
    exact Finset.mem_map.mpr ⟨f,Finset.mem_filter.mpr ⟨hf,ha⟩,rfl⟩
  · intro hg
    obtain ⟨f,hf,rfl⟩ := Finset.mem_map.mp hg
    obtain ⟨hm,ha⟩ := Finset.mem_filter.mp hf
    exact Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨f,hm,rfl⟩,ha⟩

end Pad43

theorem pad43 (n A B C : ℕ) (h : Realizes43 n A B C) :
    Realizes43 (n+1) A B C := by
  rcases h with ⟨P,o,t,x,y,F,ne,hF,card,hA,hB,hC⟩
  let _ : PartialOrder P := o
  let _ : Fintype P := t
  refine ⟨Pad43.Label P, inferInstance, inferInstance, .old x, .old y,
    F.map Pad43.embed, ?_, Pad43.image_full x y F hF, ?_, ?_, ?_, ?_⟩
  · intro e
    exact ne (Pad43.Label.old.inj e)
  · rw [Pad43.card_label, card]
  · rw [Finset.sum_map]
    exact hA
  · rw [Pad43.image_adj, Finset.card_map]
    exact hB
  · rw [Finset.card_map]
    exact hC

end

end FiniteOrderCorrelation

namespace FiniteOrderCorrelation

noncomputable section

open scoped Classical

private theorem iterate_pad43 {n A B C : ℕ} (h : Realizes43 n A B C) (k : ℕ) :
    Realizes43 (n+k) A B C := by
  induction k with
  | zero => exact h
  | succ k ih => exact pad43 (n+k) A B C ih

theorem sharp_counts43 {n A B C : ℕ} (h : Realizes43 n A B C) : A * B ≤ C * C := by
  let d := n + (C*C + 1)
  have hd : Realizes43 d A B C := iterate_pad43 h (C*C + 1)
  have hp : d * (A*B) ≤ (d+1)*(C*C) := by
    rcases hd with ⟨P,o,t,x,y,F,ne,hF,card,hA,hB,hC⟩
    let _ : PartialOrder P := o
    let _ : Fintype P := t
    rw [← card,hA,hB,hC]
    exact weak_moment43 x y ne F hF
  by_contra! bad
  have lo := Nat.mul_le_mul_left d (show C*C+1 ≤ A*B from bad)
  rw [mul_add,mul_one] at lo
  rw [add_mul d 1 (C*C),one_mul] at hp
  have big : C*C < d := by unfold d; omega
  omega

theorem gap_moment43 {P : Type} [PartialOrder P] [Fintype P]
    (x y : P) (ne : x ≠ y) (F : Finset (P →o ℕ))
    (hF : ∀ f, f ∈ F ↔ f ∈ oneBasedOrders [(x,y)]) :
    (∑ f ∈ F, (f y - f x)) * (F.filter (fun f => f x + 1 = f y)).card ≤
      F.card * F.card :=
  sharp_counts43 (n := Fintype.card P) ⟨P,inferInstance,inferInstance,x,y,F,ne,hF,rfl,rfl,rfl,rfl⟩

end

end FiniteOrderCorrelation

namespace MinimumFrontier

open ExactOrderRank

open FiniteOrderCorrelation

noncomputable section

open scoped Classical

variable {P : Type} [PartialOrder P] [Finite P]

def directedGap43 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P)) (x y : P) : ℚ :=
  (∑ f ∈ (family_finite F full).toFinset, ((f y - f x : ℕ) : ℚ)) / F.ncard

private theorem hit_eq43 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (A : (P →o ℕ) → Prop) [DecidablePred A] :
    (∑ f ∈ (family_finite F full).toFinset, if A f then (1 : ℚ) else 0) / F.ncard =
      prob F A := by
  have fin := (family_finite F full).subset (show {f ∈ F | A f} ⊆ F from fun _ h => h.1)
  have e : (family_finite F full).toFinset.filter A = fin.toFinset := by
    ext f
    simp
  rw [← Finset.sum_filter,e,prob,Set.ncard_eq_toFinset_card _ fin]
  simp

theorem directed_moment43 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {x y : P} (ne : x ≠ y) :
    directedGap43 F full x y * prob F (fun f => f y = f x+1) ≤
      prob F (fun f => f x < f y) * prob F (fun f => f x < f y) := by
  let _ := Fintype.ofFinite P
  let S := (family_finite F full).toFinset
  let T := S.filter (fun f => f x < f y)
  have mt (f : P →o ℕ) : f ∈ T ↔ f ∈ F ∧ f x < f y := by simp [T,S]
  have ht (f : P →o ℕ) : f ∈ T ↔ f ∈ oneBasedOrders [(x,y)] := by
    rw [mt,full,Nat.card_eq_fintype_card]
    exact (Pad43.one x y f).symm
  have g := gap_moment43 x y ne T ht
  have e : {f ∈ F | f x < f y} = (T : Set (P →o ℕ)) := Set.ext (fun f => (mt f).symm)
  have a : {f ∈ F | f y = f x+1} =
      ((T.filter (fun f => f x+1 = f y)) : Set (P →o ℕ)) := by
    ext f
    simp only [Set.mem_ofPred_eq,Finset.mem_coe,Finset.mem_filter,mt]
    constructor
    · rintro ⟨hf,h⟩
      exact ⟨⟨hf,by omega⟩,h.symm⟩
    · rintro ⟨⟨hf,_⟩,h⟩
      exact ⟨hf,h.symm⟩
  have sums : (∑ f ∈ S, ((f y - f x : ℕ) : ℚ)) =
      (∑ f ∈ T, ((f y - f x : ℕ) : ℚ)) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro f fs ft
    have le : f y ≤ f x := le_of_not_gt (fun h => ft (Finset.mem_filter.mpr ⟨fs,h⟩))
    simp [Nat.sub_eq_zero_of_le le]
  unfold directedGap43 prob
  rw [sums,e,a,Set.ncard_coe_finset,Set.ncard_coe_finset,div_mul_div_comm,div_mul_div_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast g

theorem signed_gap43 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P)) (x y : P) :
    directedGap43 F full x y - directedGap43 F full y x =
      (rankMass42 F full y - rankMass42 F full x) / F.ncard := by
  unfold directedGap43 rankMass42
  rw [← sub_div, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro f _
  rcases le_total (f x) (f y) with h|h
  · rw [Nat.cast_sub h,Nat.sub_eq_zero_of_le h,Nat.cast_zero,sub_zero]
  · rw [Nat.cast_sub h,Nat.sub_eq_zero_of_le h,Nat.cast_zero]
    ring

theorem three_tails43 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P)) (x y : P) :
    3 * prob F (fun f => f x < f y) ≤ directedGap43 F full x y +
      2 * prob F (fun f => f y = f x+1) + prob F (fun f => f y = f x+2) := by
  let S := (family_finite F full).toFinset
  have le : ∀ f ∈ S, 3 * (if f x < f y then (1 : ℚ) else 0) ≤
      ((f y - f x : ℕ) : ℚ) + 2 * (if f y = f x+1 then (1 : ℚ) else 0) +
      (if f y = f x+2 then (1 : ℚ) else 0) := by
    intro f _
    by_cases h : f x < f y
    · rw [if_pos h]
      by_cases a : f y = f x+1
      · rw [if_pos a,if_neg (show f y ≠ f x+2 by omega),show f y - f x = 1 by omega]
        norm_num
      rw [if_neg a]
      by_cases b : f y = f x+2
      · rw [if_pos b,show f y - f x = 2 by omega]
        norm_num
      rw [if_neg b]
      have p : (3 : ℚ) ≤ ((f y - f x : ℕ) : ℚ) := by
        exact_mod_cast (show 3 ≤ f y - f x by omega)
      linarith only [p]
    rw [if_neg h,if_neg (show f y ≠ f x+1 by omega),if_neg (show f y ≠ f x+2 by omega)]
    simp
  have total := Finset.sum_le_sum le
  rw [← Finset.mul_sum, Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at total
  rw [← hit_eq43 F full (fun f => f x < f y),← hit_eq43 F full (fun f => f y = f x+1),
    ← hit_eq43 F full (fun f => f y = f x+2),directedGap43,
    ← mul_div_assoc,← mul_div_assoc,← add_div,← add_div]
  exact div_le_div_of_nonneg_right total (by positivity)

end

end MinimumFrontier

namespace FiniteOrderCorrelation

noncomputable section

open scoped Classical

open scoped FinsetFamily

variable {P : Type} [PartialOrder P] [Fintype P]

omit [PartialOrder P] [Fintype P] in
private theorem rebase_inj43 (k : ℕ) (x : P) :
    Function.Injective (rebase k x) := by
  intro r s e
  have h : center43 (r,r x) = center43 (s,s x) := by
    funext a
    cases a with
    | none => exact congrFun e none
    | some t => exact congrFun e (some t)
  exact congrArg Prod.fst (center_inj43 h)

private def offset43 (k : ℕ) (x : P) (j : ℕ) (r : P → Fin (k+1)) : Grid k P :=
  center43 (r,⟨min ((r x).val + j) k, Nat.lt_succ_of_le (min_le_right _ _)⟩)

omit [Fintype P] in
private theorem offset_image43 {k : ℕ} (x : P) (j : ℕ) (f : Grid k P)
    (pin : (f (some x)).val + j = k)
    (fb : ∀ a : P, (f none).val ≤ (f (some a)).val ∧ (f (some a)).val ≤ (f none).val + k)
    (fm : ∀ ⦃a b : P⦄, a ≤ b → (f (some a)).val ≤ (f (some b)).val) :
    ∃ r : P → Fin (k+1), Monotone r ∧ offset43 k x j r = f ∧
      ∀ a, (r a).val + (f none).val = (f (some a)).val := by
  let r : P → Fin (k+1) := fun a =>
    ⟨(f (some a)).val - (f none).val, by have := (fb a).2; omega⟩
  have recover (a : P) : (r a).val + (f none).val = (f (some a)).val :=
    Nat.sub_add_cancel (fb a).1
  refine ⟨r, fun _ _ h => Nat.sub_le_sub_right (fm h) _, ?_, recover⟩
  have b := recover x
  have e : k - min ((r x).val + j) k = (f none).val := by omega
  funext a
  apply Fin.ext
  cases a with
  | none => exact e
  | some a =>
    change (r a).val + (k - min ((r x).val + j) k) = (f (some a)).val
    rw [e,recover]

theorem shift_step43 (m : ℕ) (x y : P) (hm : 0 < m) (i : ℕ) :
    ((timeSet m ([] : List (P × P))).filter
      (fun r => (r x).val + (i+1) = (r y).val)).card *
      (timeSet m [(y,x)]).card ≤
    ((timeSet m ([] : List (P × P))).filter
      (fun r => (r y).val ≤ (r x).val + i)).card *
    ((timeSet m ([] : List (P × P))).filter (fun r => r y = r x)).card := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let D := timeSet (k+1) ([] : List (P × P))
  let A := D.filter (fun r => (r x).val + (i+1) = (r y).val)
  let B := timeSet (k+1) [(y,x)]
  let U := D.filter (fun r => (r y).val ≤ (r x).val + i)
  let V := D.filter (fun r => r y = r x)
  let S := A.image (rebase k y)
  let T := B.image (rebase k x)
  have cs : S.card = A.card := Finset.card_image_of_injective _ (rebase_inj43 k y)
  have ct : T.card = B.card := Finset.card_image_of_injective _ (rebase_inj43 k x)
  have both (f g : Grid k P) (sf : f ∈ S) (tg : g ∈ T) :
      f ⊓ g ∈ U.image (offset43 k x (i+1)) ∧ f ⊔ g ∈ V.image (offset43 k x 0) := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp sf
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp tg
    obtain ⟨pa,dist⟩ := Finset.mem_filter.mp hp
    obtain ⟨rb,lt⟩ := mem_timeSet.mp hr
    have gy := (rebase_before x y r).mpr (lt (y,x) (by simp))
    obtain ⟨_,fy,fb,fm⟩ := rebase_feasible (w := y) (mem_timeSet.mp pa).1
    obtain ⟨_,gx,gb,gm⟩ := rebase_feasible (w := x) rb
    have fx : (rebase k y p (some x)).val + (i+1) = k := by
      change (p x).val + (k - (p y).val) + (i+1) = k
      have := (p y).isLt
      omega
    let u := rebase k y p ⊓ rebase k x r
    let v := rebase k y p ⊔ rebase k x r
    have ux : (u (some x)).val + (i+1) = k := by
      unfold u
      rw [val_inf,gx,min_eq_left (by omega)]
      exact fx
    have uy : (u (some y)).val < k := by
      unfold u
      rw [val_inf,fy,min_eq_right gy.le]
      exact gy
    have vx : (v (some x)).val + 0 = k := by
      unfold v
      rw [val_sup,gx,max_eq_right (by omega),add_zero]
    have vy : (v (some y)).val = k := by
      unfold v
      rw [val_sup,fy,max_eq_left gy.le]
    constructor
    · have ub : ∀ a : P, (u none).val ≤ (u (some a)).val ∧
          (u (some a)).val ≤ (u none).val + k := by
        intro a
        unfold u
        rw [val_inf,val_inf]
        exact ⟨min_le_min (fb a).1 (gb a).1,
          min_add _ _ k ▸ min_le_min (fb a).2 (gb a).2⟩
      have um : ∀ ⦃a b : P⦄, a ≤ b → (u (some a)).val ≤ (u (some b)).val := by
        intro a b h
        simp only [u,val_inf]
        exact min_le_min (fm h) (gm h)
      obtain ⟨w,mw,ew,re⟩ := offset_image43 x (i+1) u ux ub um
      refine Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr
        ⟨mem_timeSet.mpr ⟨mw,by simp [Comparisons]⟩, ?_⟩,ew⟩
      have := re x
      have := re y
      omega
    · have vb : ∀ a : P, (v none).val ≤ (v (some a)).val ∧
          (v (some a)).val ≤ (v none).val + k := by
        intro a
        unfold v
        rw [val_sup,val_sup]
        exact ⟨max_le_max (fb a).1 (gb a).1,
          max_add _ _ k ▸ max_le_max (fb a).2 (gb a).2⟩
      have vm : ∀ ⦃a b : P⦄, a ≤ b → (v (some a)).val ≤ (v (some b)).val := by
        intro a b h
        simp only [v,val_sup]
        exact max_le_max (fm h) (gm h)
      obtain ⟨w,mw,ew,re⟩ := offset_image43 x 0 v vx vb vm
      refine Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr
        ⟨mem_timeSet.mpr ⟨mw,by simp [Comparisons]⟩, ?_⟩,ew⟩
      apply Fin.ext
      have := re x
      have := re y
      omega
  have il : S ⊼ T ⊆ U.image (offset43 k x (i+1)) := by
    intro z hz
    obtain ⟨f,sf,g,tg,rfl⟩ := Finset.mem_infs.mp hz
    exact (both f g sf tg).1
  have su : S ⊻ T ⊆ V.image (offset43 k x 0) := by
    intro z hz
    obtain ⟨f,sf,g,tg,rfl⟩ := Finset.mem_sups.mp hz
    exact (both f g sf tg).2
  change A.card * B.card ≤ U.card * V.card
  rw [← cs,← ct]
  exact (Finset.le_card_infs_mul_card_sups S T).trans
    (Nat.mul_le_mul ((Finset.card_le_card il).trans Finset.card_image_le)
      ((Finset.card_le_card su).trans Finset.card_image_le))

end

end FiniteOrderCorrelation

namespace FiniteOrderCorrelation

noncomputable section

open scoped Classical

variable {P : Type} [PartialOrder P] [Fintype P]

def tail43 (m : ℕ) (x y : P) (i : ℕ) : ℕ :=
  ((timeSet m ([] : List (P × P))).filter
    (fun r => (r x).val + i < (r y).val)).card

theorem layer43 (m : ℕ) (x y : P) :
    (∑ i ∈ Finset.range m, tail43 m x y i) =
      (((timeSet m ([] : List (P × P))) ×ˢ (Finset.univ : Finset (Fin m))).filter
        (fun p => p.1 x < p.2 ∧ p.2 ≤ p.1 y)).card := by
  have cnt {α : Type} (S : Finset α) (p : α → Prop) [DecidablePred p] :
      (S.filter p).card = ∑ a ∈ S, if p a then (1 : ℕ) else 0 := by
    rw [← Finset.sum_filter]
    simp
  unfold tail43
  simp only [cnt]
  rw [Finset.sum_comm, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro r _
  rw [← cnt (Finset.range m) (fun i => (r x).val + i < (r y).val),
    ← cnt (Finset.univ : Finset (Fin m)) (fun j => r x < j ∧ j ≤ r y)]
  let mark (i : ℕ) (hi : i ∈ (Finset.range m).filter
      (fun t => (r x).val + t < (r y).val)) : Fin m :=
    ⟨(r x).val + i + 1, by
      have h := (Finset.mem_filter.mp hi).2
      have b := (r y).isLt
      omega⟩
  refine Finset.card_bij mark ?_ ?_ ?_
  · intro i hi
    have h := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change (r x).val < (r x).val + i + 1 ∧ (r x).val + i + 1 ≤ (r y).val
    omega
  · intro i hi j hj eq
    have h := congrArg Fin.val eq
    change (r x).val + i + 1 = (r x).val + j + 1 at h
    omega
  · intro j hj
    have h := (Finset.mem_filter.mp hj).2
    change (r x).val < j.val ∧ j.val ≤ (r y).val at h
    have b := j.isLt
    refine ⟨j.val - ((r x).val + 1), Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), by omega⟩, ?_⟩
    apply Fin.ext
    change (r x).val + (j.val - ((r x).val + 1)) + 1 = j.val
    omega

theorem tail_diff43 (m : ℕ) (x y : P) (i : ℕ) :
    tail43 m x y i - tail43 m x y (i+1) =
      ((timeSet m ([] : List (P × P))).filter
        (fun r => (r x).val + (i+1) = (r y).val)).card := by
  have cnt (S : Finset (P → Fin m)) (p : (P → Fin m) → Prop) [DecidablePred p] :
      (S.filter p).card = ∑ r ∈ S, if p r then (1 : ℕ) else 0 := by
    rw [← Finset.sum_filter]
    simp
  have split : tail43 m x y i = tail43 m x y (i+1) +
      ((timeSet m ([] : List (P × P))).filter
        (fun r => (r x).val + (i+1) = (r y).val)).card := by
    unfold tail43
    simp only [cnt, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    split_ifs <;> omega
  omega

theorem tail_compl43 (m : ℕ) (x y : P) (i : ℕ) :
    (timeSet m ([] : List (P × P))).card - tail43 m x y i =
      ((timeSet m ([] : List (P × P))).filter
        (fun r => (r y).val ≤ (r x).val + i)).card := by
  have cnt (S : Finset (P → Fin m)) (p : (P → Fin m) → Prop) [DecidablePred p] :
      (S.filter p).card = ∑ r ∈ S, if p r then (1 : ℕ) else 0 := by
    rw [← Finset.sum_filter]
    simp
  have split : tail43 m x y i +
      ((timeSet m ([] : List (P × P))).filter
        (fun r => (r y).val ≤ (r x).val + i)).card =
      (timeSet m ([] : List (P × P))).card := by
    unfold tail43
    simp only [cnt, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _r ∈ timeSet m ([] : List (P × P)), (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro r _
        split_ifs <;> omega
      _ = _ := by simp
  omega

end

end FiniteOrderCorrelation

namespace FiniteOrderCorrelation

noncomputable section

open scoped Classical

private theorem mem_collision43 {A : Type} [Fintype A] {m : ℕ} {f : A → Fin m}
    (h : ¬Function.Injective f) : f ∈ collisions m A :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩

private def marked_all43 {P : Type} {m : ℕ} (p : (P → Fin m) × Fin m) :
    Option P → Fin m
  | none => p.2
  | some a => p.1 a

private theorem marked_all_inj43 {P : Type} {m : ℕ} :
    Function.Injective (marked_all43 (P := P) (m := m)) := by
  intro p q e
  apply Prod.ext
  · funext a
    exact congrFun e (some a)
  · exact congrFun e none

private theorem marked_emb_eq43 {m n : ℕ} {s t : Finset (Fin m)}
    (hs : s.card = n) (ht : t.card = n) (he : s = t) (a : Fin n) :
    s.orderEmbOfFin hs a = t.orderEmbOfFin ht a := by
  subst t
  rfl

variable {P : Type} [PartialOrder P] [Fintype P]

set_option maxHeartbeats 1400000 in
private theorem marked_inj_upper43 (m : ℕ) (x y : P) (F : Finset (P →o ℕ))
    (hF : ∀ f, f ∈ F ↔ f ∈ oneBasedOrders [(x,y)])
    (G : Finset ((P → Fin m) × Fin m))
    (hG : ∀ p ∈ G, Monotone p.1 ∧ p.1 x < p.2 ∧ p.2 ≤ p.1 y ∧
      Function.Injective (marked_all43 p)) :
    G.card ≤ (∑ f ∈ F, (f y - f x)) * m.choose (Fintype.card P + 1) := by
  let n := Fintype.card P
  let gaps : Finset (Σ _ : P →o ℕ, ℕ) :=
    F.sigma (fun f => Finset.Ico (f x) (f y))
  let choices := (Finset.univ : Finset (Fin m)).powersetCard (n + 1)
  let dst := gaps ×ˢ choices
  have dst_card : dst.card = (∑ f ∈ F, (f y - f x)) * m.choose (Fintype.card P + 1) := by
    simp [dst, gaps, choices, n, Finset.card_sigma, Finset.card_powersetCard]
  rw [← dst_card]
  let allTimes (p : ↥G) := marked_all43 p.val
  have ai (p : ↥G) : Function.Injective (allTimes p) := (hG _ p.property).2.2.2
  let s (p : ↥G) := Finset.univ.image (allTimes p)
  have sc (p : ↥G) : (s p).card = n + 1 := by
    simp [s, n, Finset.card_image_of_injective _ (ai p), Fintype.card_option]
  let iso (p : ↥G) := (s p).orderIsoOfFin (sc p)
  let rank (p : ↥G) (a : Option P) : Fin (n + 1) :=
    (iso p).symm ⟨allTimes p a, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩
  let emb (p : ↥G) := (s p).orderEmbOfFin (sc p)
  have recov (p : ↥G) (a : Option P) : emb p (rank p a) = allTimes p a := by
    change ((iso p) (rank p a)).val = allTimes p a
    simp [rank]
  have ri (p : ↥G) : Function.Injective (rank p) := by
    intro a b e
    apply ai p
    rw [← recov p a, ← recov p b, e]
  have onto (p : ↥G) : Function.Surjective (rank p) :=
    ((Fintype.bijective_iff_injective_and_card (rank p)).2
      ⟨ri p, by simp [n, Fintype.card_option]⟩).2
  let j (p : ↥G) := (rank p none).val
  let k (p : ↥G) (a : P) := (rank p (some a)).val
  have diff (p : ↥G) (a : P) : k p a ≠ j p := by
    intro e
    have h : some a = (none : Option P) := ri p (Fin.ext e)
    cases h
  let val (p : ↥G) (a : P) := if k p a < j p then k p a + 1 else k p a
  have mono (p : ↥G) : Monotone (val p) := by
    intro a b hab
    have hk : k p a ≤ k p b := by
      change rank p (some a) ≤ rank p (some b)
      apply (emb p).le_iff_le.mp
      rw [recov, recov]
      exact (hG _ p.property).1 hab
    unfold val
    split_ifs <;> omega
  let f (p : ↥G) : P →o ℕ := ⟨val p, mono p⟩
  have full (p : ↥G) : Set.range (f p) = Set.Icc 1 n := by
    ext b
    constructor
    · rintro ⟨a, rfl⟩
      have hk : k p a < n+1 := (rank p (some a)).isLt
      have hj : j p < n+1 := (rank p none).isLt
      have hn := diff p a
      change 1 ≤ val p a ∧ val p a ≤ n
      unfold val
      split_ifs <;> omega
    · intro hb
      obtain ⟨hl, hu⟩ := Set.mem_Icc.mp hb
      let t := if b ≤ j p then b - 1 else b
      have ht : t < n+1 := by unfold t; split_ifs <;> omega
      have hne : t ≠ j p := by unfold t; split_ifs <;> omega
      obtain ⟨o, ho⟩ := onto p ⟨t, ht⟩
      cases o with
      | none =>
        have h : j p = t := congrArg Fin.val ho
        exact (hne h.symm).elim
      | some a =>
        have h : k p a = t := congrArg Fin.val ho
        refine ⟨a, ?_⟩
        change val p a = b
        unfold val
        rw [h]
        unfold t
        split_ifs <;> omega
  have gap (p : ↥G) : f p x ≤ j p ∧ j p < f p y := by
    have hx : k p x < j p := by
      change rank p (some x) < rank p none
      apply (emb p).lt_iff_lt.mp
      rw [recov, recov]
      exact (hG _ p.property).2.1
    have hy : j p ≤ k p y := by
      change rank p none ≤ rank p (some y)
      apply (emb p).le_iff_le.mp
      rw [recov, recov]
      exact (hG _ p.property).2.2.1
    have hn := diff p y
    change val p x ≤ j p ∧ j p < val p y
    unfold val
    split_ifs <;> omega
  have member (p : ↥G) : f p ∈ F := by
    apply (hF _).mpr
    refine ⟨full p, ?_⟩
    have h : f p x < f p y := lt_of_le_of_lt (gap p).1 (gap p).2
    simpa using h
  let code (p : ↥G) : (Σ _ : P →o ℕ, ℕ) × Finset (Fin m) :=
    (⟨f p, j p⟩, s p)
  have valid (p : ↥G) : code p ∈ dst :=
    Finset.mem_product.mpr
      ⟨Finset.mem_sigma.mpr ⟨member p, Finset.mem_Ico.mpr (gap p)⟩,
       Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, sc p⟩⟩
  have ci : Function.Injective code := by
    intro p q e
    have es : s p = s q := congrArg Prod.snd e
    have eg : (⟨f p, j p⟩ : Σ _ : P →o ℕ, ℕ) = ⟨f q, j q⟩ := congrArg Prod.fst e
    have ef : f p = f q := congrArg Sigma.fst eg
    have ej : j p = j q := congrArg (fun z : (Σ _ : P →o ℕ, ℕ) => (z.2 : ℕ)) eg
    have er (o : Option P) : rank p o = rank q o := by
      apply Fin.ext
      cases o with
      | none => exact ej
      | some a =>
        have h : val p a = val q a := DFunLike.congr_fun ef a
        have hp := diff p a
        have hq := diff q a
        change k p a = k q a
        unfold val at h
        split_ifs at h <;> omega
    apply Subtype.ext
    apply marked_all_inj43
    funext o
    change allTimes p o = allTimes q o
    rw [← recov p o, ← recov q o, er o]
    exact marked_emb_eq43 (sc p) (sc q) es _
  let put (p : ↥G) : ↥dst := ⟨code p, valid p⟩
  have hi : Function.Injective put := fun _ _ e => ci (congrArg Subtype.val e)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective put hi

theorem marked_upper43 (m : ℕ) (x y : P) (F : Finset (P →o ℕ))
    (hF : ∀ f, f ∈ F ↔ f ∈ oneBasedOrders [(x,y)]) :
    (((timeSet m ([] : List (P × P))) ×ˢ (Finset.univ : Finset (Fin m))).filter
      (fun p => p.1 x < p.2 ∧ p.2 ≤ p.1 y)).card ≤
      (∑ f ∈ F, (f y - f x)) * m.choose (Fintype.card P + 1) +
        (collisions m (Option P)).card := by
  let src := ((timeSet m ([] : List (P × P))) ×ˢ (Finset.univ : Finset (Fin m))).filter
    (fun p => p.1 x < p.2 ∧ p.2 ≤ p.1 y)
  let good := src.filter (fun p => Function.Injective (marked_all43 p))
  let bad := src.filter (fun p => ¬Function.Injective (marked_all43 p))
  have bound : good.card ≤ (∑ f ∈ F, (f y - f x)) * m.choose (Fintype.card P + 1) := by
    apply marked_inj_upper43 m x y F hF
    intro p hp
    obtain ⟨hs, hi⟩ := Finset.mem_filter.mp hp
    obtain ⟨ht, hx, hy⟩ := Finset.mem_filter.mp hs
    exact ⟨(mem_timeSet.mp (Finset.mem_product.mp ht).1).1, hx, hy, hi⟩
  have error : bad.card ≤ (collisions m (Option P)).card := by
    refine Finset.card_le_card_of_injOn marked_all43 ?_ ?_
    · intro p hp
      exact mem_collision43 (Finset.mem_filter.mp hp).2
    · intro p _ q _ he
      exact marked_all_inj43 he
  have cover : src ⊆ good ∪ bad := by
    intro p hp
    by_cases hi : Function.Injective (marked_all43 p)
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hp, hi⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hp, hi⟩))
  exact ((Finset.card_le_card cover).trans (Finset.card_union_le _ _)).trans
    (Nat.add_le_add bound error)

end

end FiniteOrderCorrelation

namespace FiniteOrderCorrelation

private def tailPhi43 (N t : ℕ) : ℕ :=
  6*N*N*(t*t) + 4*N*(t*t*t) + 3*(t*t*t*t)

private theorem tailPhi_mono43 (N s t : ℕ) (h : s ≤ t) :
    tailPhi43 N s ≤ tailPhi43 N t := by
  have h₂ := Nat.mul_le_mul h h
  have h₃ := Nat.mul_le_mul h₂ h
  have h₄ := Nat.mul_le_mul h₃ h
  unfold tailPhi43
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ h₂)
    (Nat.mul_le_mul_left _ h₃)) (Nat.mul_le_mul_left _ h₄)

private theorem tailPhi_increment43 (N u d : ℕ) :
    tailPhi43 N (u+d) ≤ tailPhi43 N u +
      d * (12*(u+d)*(N*N+N*(u+d)+(u+d)*(u+d))) := by
  calc
    _ ≤ tailPhi43 N (u+d) +
        d*d*(6*N*N+12*N*u+8*N*d+18*u*u+24*u*d+9*d*d) :=
      Nat.le_add_right _ _
    _ = _ := by unfold tailPhi43; ring

private theorem tailPhi_cubic43 (t r : ℕ) :
    r*((t+r)*(t+r)+(t+r)*t+t*t) ≤ (t+r)*(t+r)*(t+r) := by
  calc
    _ ≤ r*((t+r)*(t+r)+(t+r)*t+t*t) + t*t*t := Nat.le_add_right _ _
    _ = _ := by ring

private theorem tailPhi_step43 (N Q B t u : ℕ) (ht : t ≤ N) (hu : u ≤ t)
    (step : (t-u)*Q ≤ (N-t)*B) :
    Q * tailPhi43 N t ≤ Q * tailPhi43 N u + (12*N*N*N*B)*t := by
  have inc := tailPhi_increment43 N u (t-u)
  rw [Nat.add_sub_of_le hu] at inc
  have cub := tailPhi_cubic43 t (N-t)
  rw [Nat.add_sub_of_le ht] at cub
  have charge : Q * ((t-u) * (12*t*(N*N+N*t+t*t))) ≤ (12*N*N*N*B)*t := by
    calc
      _ = ((t-u)*Q) * (12*t*(N*N+N*t+t*t)) := by ring
      _ ≤ ((N-t)*B) * (12*t*(N*N+N*t+t*t)) := Nat.mul_le_mul_right _ step
      _ = (12*t*B) * ((N-t)*(N*N+N*t+t*t)) := by ring
      _ ≤ (12*t*B) * (N*N*N) := Nat.mul_le_mul_left _ cub
      _ = _ := by ring
  have scaled := Nat.mul_le_mul_left Q inc
  rw [Nat.mul_add Q (tailPhi43 N u)] at scaled
  exact scaled.trans (Nat.add_le_add_left charge _)

private theorem tailPhi_sum43 (m N Q B : ℕ) (T : ℕ → ℕ) (zero : T m = 0)
    (bound : T 0 ≤ N) (mono : ∀ i < m, T (i+1) ≤ T i)
    (step : ∀ i < m, (T i - T (i+1))*Q ≤ (N - T i)*B) :
    Q * tailPhi43 N (T 0) ≤ (12*N*N*N*B) * (∑ i ∈ Finset.range m, T i) := by
  have run : ∀ k ≤ m, T k ≤ N ∧
      Q * tailPhi43 N (T 0) ≤ Q * tailPhi43 N (T k) +
        (12*N*N*N*B) * (∑ i ∈ Finset.range k, T i) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨bound, by simp⟩
    | succ k ih =>
      intro hk
      have lt : k < m := hk
      obtain ⟨top, part⟩ := ih lt.le
      have down := mono k lt
      have localStep := tailPhi_step43 N Q B (T k) (T (k+1)) top down (step k lt)
      refine ⟨down.trans top, ?_⟩
      rw [Finset.sum_range_succ]
      calc
        _ ≤ Q * tailPhi43 N (T k) + (12*N*N*N*B) * (∑ i ∈ Finset.range k, T i) :=
          part
        _ ≤ (Q * tailPhi43 N (T (k+1)) + (12*N*N*N*B)*T k) +
            (12*N*N*N*B) * (∑ i ∈ Finset.range k, T i) :=
          Nat.add_le_add_right localStep _
        _ = _ := by ring
  have total := (run m (Nat.le_refl _)).2
  rw [zero] at total
  simpa [tailPhi43] using total

private theorem tailPhi_initial43 (N Q t p q r a b : ℕ) (hp : 0 < p)
    (small : p*Q ≤ q*N) (large : r*N ≤ p*t)
    (coeff : 12*a*p*p*p*q ≤ b*tailPhi43 p r) :
    (12*N*N*N)*(a*Q) ≤ b*tailPhi43 N t := by
  have scale : 0 < p*p*p*p := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp hp) hp) hp
  apply Nat.le_of_mul_le_mul_left _ scale
  calc
    _ = (12*a*p*p*p*N*N*N)*(p*Q) := by ring
    _ ≤ (12*a*p*p*p*N*N*N)*(q*N) := Nat.mul_le_mul_left _ small
    _ = (12*a*p*p*p*q)*(N*N*N*N) := by ring
    _ ≤ (b*tailPhi43 p r)*(N*N*N*N) := Nat.mul_le_mul_right _ coeff
    _ = b*tailPhi43 (p*N) (r*N) := by unfold tailPhi43; ring
    _ ≤ b*tailPhi43 (p*N) (p*t) := Nat.mul_le_mul_left _ (tailPhi_mono43 _ _ _ large)
    _ = _ := by unfold tailPhi43; ring

private theorem tailPhi_finish43 (N Q B S a b : ℕ) (pos : 0 < N)
    (h : (12*N*N*N)*(a*Q) ≤ b*S) (total : Q*S ≤ (12*N*N*N)*B) :
    a*(Q*Q) ≤ b*B := by
  have scale : 0 < 12*N*N*N :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) pos) pos) pos
  apply Nat.le_of_mul_le_mul_left _ scale
  calc
    _ = ((12*N*N*N)*(a*Q))*Q := by ring
    _ ≤ (b*S)*Q := Nat.mul_le_mul_right _ h
    _ = b*(Q*S) := by ring
    _ ≤ b*((12*N*N*N)*B) := Nat.mul_le_mul_left _ total
    _ = _ := by ring

theorem poly_tails43 (m N Q B : ℕ) (T : ℕ → ℕ) (zero : T m = 0)
    (pos : 0 < N) (small : 4001*Q ≤ 1001*N) (large : 3000*N ≤ 4001*T 0)
    (bound : T 0 ≤ N) (mono : ∀ i < m, T (i+1) ≤ T i)
    (step : ∀ i < m, (T i - T (i+1))*Q ≤ (N - T i)*B) :
    2*(Q*Q) ≤ B * (∑ i ∈ Finset.range m, T i) := by
  have initial := tailPhi_initial43 N Q (T 0) 4001 1001 3000 2 1
    (by norm_num) small large (by unfold tailPhi43; norm_num)
  have total := tailPhi_sum43 m N Q B T zero bound mono step
  rw [Nat.mul_assoc (12*N*N*N) B] at total
  simpa only [one_mul] using tailPhi_finish43 _ _ _ _ 2 1 pos initial total

theorem poly_majority43 (m N Q B : ℕ) (T : ℕ → ℕ) (zero : T m = 0)
    (pos : 0 < N) (small : 30001*Q ≤ 10001*N) (large : 20000*N ≤ 30001*T 0)
    (bound : T 0 ≤ N) (mono : ∀ i < m, T (i+1) ≤ T i)
    (step : ∀ i < m, (T i - T (i+1))*Q ≤ (N - T i)*B) :
    11*(Q*Q) ≤ 10*(B * (∑ i ∈ Finset.range m, T i)) := by
  have initial := tailPhi_initial43 N Q (T 0) 30001 10001 20000 11 10
    (by norm_num) small large (by unfold tailPhi43; norm_num)
  have total := tailPhi_sum43 m N Q B T zero bound mono step
  rw [Nat.mul_assoc (12*N*N*N) B] at total
  exact tailPhi_finish43 _ _ _ _ 11 10 pos initial total

end FiniteOrderCorrelation

namespace FiniteOrderCorrelation

noncomputable section

open scoped Classical

variable {P : Type} [PartialOrder P] [Fintype P]

private theorem zeroth43 (m : ℕ) (x y : P) :
    tail43 m x y 0 = (timeSet m [(x,y)]).card := by
  unfold tail43
  congr 1
  ext r
  simp only [Finset.mem_filter,mem_timeSet,Nat.add_zero]
  change (Monotone r ∧ Comparisons [] r) ∧ r x < r y ↔ _
  simp [Comparisons]

private theorem grid_balance43 (m : ℕ) (x y : P) :
    (timeSet m [(y,x)]).card + tail43 m x y 0 ≤ (timeSet m ([] : List (P × P))).card := by
  have le : (timeSet m [(y,x)]).card ≤ (timeSet m ([] : List (P × P))).card - tail43 m x y 0 := by
    rw [tail_compl43]
    apply Finset.card_le_card
    intro f hf
    obtain ⟨mf,lt⟩ := mem_timeSet.mp hf
    exact Finset.mem_filter.mpr ⟨mem_timeSet.mpr ⟨mf, by simp [Comparisons]⟩,
      (show (f y).val < (f x).val from lt (y,x) (by simp)).le⟩
  have ht : tail43 m x y 0 ≤ (timeSet m ([] : List (P × P))).card := Finset.card_filter_le _ _
  omega

theorem bias_transfer43 (m : ℕ) (x y : P) (hm : 0 < m) (a b : ℕ)
    (bias :
      (a = 2 ∧ b = 1 ∧ 3000 * (timeSet m ([] : List (P × P))).card ≤ 4001 * tail43 m x y 0) ∨
      (a = 11 ∧ b = 10 ∧ 20000 * (timeSet m ([] : List (P × P))).card ≤ 30001 * tail43 m x y 0)) :
    a * (((timeSet m ([] : List (P × P))) ×ˢ (Finset.univ : Finset (Fin m))).filter
      (fun p => p.1 y < p.2 ∧ p.2 < p.1 x)).card ≤
    b * (((timeSet m ([] : List (P × P))) ×ˢ (Finset.univ : Finset (Fin m))).filter
      (fun p => p.1 x < p.2 ∧ p.2 ≤ p.1 y)).card := by
  let S := timeSet m ([] : List (P × P))
  let N := S.card
  let T := tail43 m x y
  let Q := (timeSet m [(y,x)]).card
  let B := (S.filter (fun r => r y = r x)).card
  have bp : 0 < B := by
    let r : P → Fin m := fun _ => ⟨0,hm⟩
    exact Finset.card_pos.mpr ⟨r,Finset.mem_filter.mpr
      ⟨mem_timeSet.mpr ⟨fun _ _ _ => le_rfl, by simp [Comparisons]⟩,rfl⟩⟩
  have pos : 0 < N := bp.trans_le (Finset.card_filter_le _ _)
  have zero : T m = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro r hr
    have lt := (Finset.mem_filter.mp hr).2
    have := (r y).isLt
    omega
  have bound : T 0 ≤ N := Finset.card_filter_le _ _
  have mono : ∀ i < m, T (i+1) ≤ T i := by
    intro i _
    apply Finset.card_le_card
    intro r hr
    obtain ⟨h,e⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨h, by omega⟩
  have step : ∀ i < m, (T i - T (i+1))*Q ≤ (N - T i)*B := by
    intro i _
    unfold T N S
    rw [tail_diff43,tail_compl43]
    exact shift_step43 m x y hm i
  have both : Q + T 0 ≤ N := grid_balance43 m x y
  have hi : a * (Q*Q) ≤ b * (B * ∑ i ∈ Finset.range m, T i) := by
    change (a = 2 ∧ b = 1 ∧ 3000*N ≤ 4001*T 0) ∨
      (a = 11 ∧ b = 10 ∧ 20000*N ≤ 30001*T 0) at bias
    rcases bias with ⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩
    · rw [one_mul]
      exact poly_tails43 m N Q B T zero pos (by omega) h bound mono step
    · exact poly_majority43 m N Q B T zero pos (by omega) h bound mono step
  unfold T at hi
  rw [layer43] at hi
  have lo := Nat.mul_le_mul_left a (gap_grid43 m y x hm)
  have cut := lo.trans hi
  change a * (_ * B) ≤ b * (B * _) at cut
  rw [← mul_assoc a, mul_comm B _, ← mul_assoc b] at cut
  exact Nat.le_of_mul_le_mul_right cut bp

end

end FiniteOrderCorrelation

namespace FiniteOrderCorrelation

noncomputable section

open scoped Classical

private theorem tie_small43 (P : Type) [Fintype P] (W : ℕ) :
    ∃ M : ℕ, ∀ m ≥ M, W * (collisions m P).card ≤ m.choose (Fintype.card P) := by
  let n := Fintype.card P
  let C := n^2 * (n+1)^(n-1) * n.factorial
  refine ⟨n + (1+W*C), ?_⟩
  intro m hm
  let k := m - n
  have hk : 1+W*C ≤ k := by dsimp [k]; omega
  have he : m = n + k := by dsimp [k]; omega
  let R := (collisions m P).card
  let K := m.choose n
  have hR : k*R ≤ C*K := by
    by_cases hn : 0 < n
    · apply (Nat.mul_le_mul_left k (collision_bound m (P := P))).trans
      change k*(n^2*m^(n-1)) ≤ C*m.choose n
      rw [he]
      exact tie_error_growth n k hn (by omega)
    · have b : R ≤ n^2*m^(n-1) := collision_bound m (P := P)
      have z : n = 0 := by omega
      simp [z] at b
      simp [b]
  have small : W*R ≤ K := by
    by_contra! bad
    have g := Nat.mul_le_mul_left C bad.le
    have p := (Nat.mul_le_mul_right R hk).trans hR
    have a : 0 < R := by
      by_contra! e
      have z : R = 0 := by omega
      simp [z] at bad
    nlinarith only [g,p,a]
  exact small

private theorem grid_numerics43 (N T L R K a b : ℕ)
    (pos : 0 < L)
    (u : 30000*N ≤ (30000*L + 1)*K) (l : R*K ≤ T)
    (h : (a = 2 ∧ b = 1 ∧ 3*L ≤ 4*R) ∨ (a = 11 ∧ b = 10 ∧ 2*L ≤ 3*R)) :
    (a = 2 ∧ b = 1 ∧ 3000*N ≤ 4001*T) ∨ (a = 11 ∧ b = 10 ∧ 20000*N ≤ 30001*T) := by
  rw [add_mul,one_mul,mul_assoc] at u
  have kl : K ≤ L*K := Nat.le_mul_of_pos_left K pos
  rcases h with ⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩
  · have t := Nat.mul_le_mul_right K h
    rw [mul_assoc,mul_assoc] at t
    exact .inl ⟨rfl,rfl,by omega⟩
  · have t := Nat.mul_le_mul_right K h
    rw [mul_assoc,mul_assoc] at t
    exact .inr ⟨rfl,rfl,by omega⟩

private theorem cancel_grid43 (a b A B K R : ℕ) (pos : 0 < K)
    (error : (b+1)*R ≤ K) (h : a*(A*K) ≤ b*(B*K + R)) :
    a*A ≤ b*B := by
  have small : b*R < K := by
    rw [add_mul,one_mul] at error
    by_cases hr : R = 0
    · simpa [hr] using pos
    omega
  rw [← mul_assoc, mul_add, ← mul_assoc] at h
  by_contra! bad
  have big := Nat.mul_le_mul_right K (show b*B + 1 ≤ a*A from bad)
  rw [add_mul,one_mul] at big
  omega

variable {P : Type} [PartialOrder P] [Fintype P]

theorem bias_ranks43 (x y : P) (a b : ℕ) (F G : Finset (P →o ℕ))
    (hF : ∀ f, f ∈ F ↔ f ∈ oneBasedOrders [(x,y)])
    (hG : ∀ f, f ∈ G ↔ f ∈ oneBasedOrders [(y,x)])
    (pos : 0 < volumeRanks P)
    (h : (a = 2 ∧ b = 1 ∧ 3*volumeRanks P ≤ 4*F.card) ∨
         (a = 11 ∧ b = 10 ∧ 2*volumeRanks P ≤ 3*F.card)) :
    a * (∑ f ∈ G, (f x - f y)) ≤ b * (∑ f ∈ F, (f y - f x)) := by
  obtain ⟨M,hu⟩ := volume_approx P 30000
  obtain ⟨L,he⟩ := tie_small43 (Option P) (b+1)
  obtain ⟨J,hl⟩ := ordered_approx43 x y 1
  let m := J+M+L+Fintype.card P+1
  have hm : 0 < m := Nat.succ_pos _
  have u := (hu m (by unfold m; omega)).2
  have l := (hl m (by unfold m; omega)).1
  have e : (oneBasedOrders [(x,y)]).ncard = F.card := by
    have eq : oneBasedOrders [(x,y)] = (F : Set (P →o ℕ)) := Set.ext (fun f => (hF f).symm)
    rw [eq,Set.ncard_coe_finset]
  rw [e,← zeroth43] at l
  have bias := grid_numerics43 _ _ _ _ _ _ _ pos u l h
  have c := bias_transfer43 m x y hm a b bias
  have left := marked_lower43 m y x G (fun f hf => (hG f).mp hf)
  have right := marked_upper43 m x y F hF
  have err := he m (by unfold m; omega)
  rw [Fintype.card_option] at err
  exact cancel_grid43 a b _ _ _ _ (Nat.choose_pos (by unfold m; omega)) err
    (((Nat.mul_le_mul_left a left).trans c).trans (Nat.mul_le_mul_left b right))

end

end FiniteOrderCorrelation

namespace MinimumFrontier

open ExactOrderRank FiniteOrderCorrelation

noncomputable section

open scoped Classical

variable {P : Type} [PartialOrder P] [Finite P]

private theorem directed_ratio43 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (x y : P) (a b : ℕ)
    (h : (a = 2 ∧ b = 1 ∧ 3/4 ≤ prob F (fun f => f x < f y)) ∨
      (a = 11 ∧ b = 10 ∧ 2/3 ≤ prob F (fun f => f x < f y))) :
    (a : ℚ) * directedGap43 F full y x ≤ (b : ℚ) * directedGap43 F full x y := by
  let _ := Fintype.ofFinite P
  let S := (family_finite F full).toFinset
  let T (u v : P) := S.filter (fun f => f u < f v)
  have mt (u v : P) (f : P →o ℕ) : f ∈ T u v ↔ f ∈ F ∧ f u < f v := by simp [T,S]
  have ht (u v : P) (f : P →o ℕ) : f ∈ T u v ↔ f ∈ oneBasedOrders [(u,v)] := by
    rw [mt,full,Nat.card_eq_fintype_card]
    exact (Pad43.one u v f).symm
  have size : volumeRanks P = F.ncard := by
    have eq : oneBasedOrders ([] : List (P × P)) = F := by
      ext f
      rw [full,Nat.card_eq_fintype_card]
      simp [oneBasedOrders]
    unfold volumeRanks
    rw [← oneBasedOrders_ncard,eq]
  have pos : 0 < (F.ncard : ℚ) := by exact_mod_cast order_family_positive F full
  have win : prob F (fun f => f x < f y) = ((T x y).card : ℚ) / F.ncard := by
    have e : {f ∈ F | f x < f y} = (T x y : Set (P →o ℕ)) := Set.ext (fun f => (mt x y f).symm)
    rw [prob,e,Set.ncard_coe_finset]
  have bias : (a = 2 ∧ b = 1 ∧ 3*volumeRanks P ≤ 4*(T x y).card) ∨
      (a = 11 ∧ b = 10 ∧ 2*volumeRanks P ≤ 3*(T x y).card) := by
    rw [size]
    rcases h with ⟨ha,hb,v⟩|⟨ha,hb,v⟩
    · refine .inl ⟨ha,hb,?_⟩
      rw [win,le_div_iff₀ pos] at v
      have w : 3 * (F.ncard : ℚ) ≤ 4 * (T x y).card := by linarith only [v]
      exact_mod_cast w
    · refine .inr ⟨ha,hb,?_⟩
      rw [win,le_div_iff₀ pos] at v
      have w : 2 * (F.ncard : ℚ) ≤ 3 * (T x y).card := by linarith only [v]
      exact_mod_cast w
  have g := bias_ranks43 x y a b (T x y) (T y x) (ht x y) (ht y x)
    (by rw [size]; exact order_family_positive F full) bias
  have sums (u v : P) : (∑ f ∈ S, ((f v - f u : ℕ) : ℚ)) =
      (∑ f ∈ T u v, ((f v - f u : ℕ) : ℚ)) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro f fs ft
    have le : f v ≤ f u := le_of_not_gt (fun h => ft (Finset.mem_filter.mpr ⟨fs,h⟩))
    simp [Nat.sub_eq_zero_of_le le]
  unfold directedGap43
  rw [sums y x,sums x y,← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ pos.le
  exact_mod_cast g

theorem three_quarters43 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {x y : P} (win : 3/4 ≤ prob F (fun f => f x < f y)) :
    2 * directedGap43 F full y x ≤ directedGap43 F full x y := by
  simpa using directed_ratio43 F full x y 2 1 (.inl ⟨rfl,rfl,win⟩)

theorem two_thirds43 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {x y : P} (win : 2/3 ≤ prob F (fun f => f x < f y)) :
    11 * directedGap43 F full y x ≤ 10 * directedGap43 F full x y := by
  simpa using directed_ratio43 F full x y 11 10 (.inr ⟨rfl,rfl,win⟩)

private theorem pressure43 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {x y : P} (xy : ¬ x ≤ y) (yx : ¬ y ≤ x) :
    3 * prob F (fun f => f x < f y) ≤
      directedGap43 F full x y + 4 * prob F (fun f => f x = f y + 1) := by
  have p : 0 ≤ prob F (fun f => f x = f y+2) := by unfold prob; positivity
  linarith only [three_tails43 F full x y,gap_bound42 F full xy yx,adj_eq42 F full xy yx,p]

private theorem scalar_quarter43 (q a r s : ℚ) (q0 : 0 ≤ q) (q1 : q ≤ 1/4)
    (one : a ≤ q) (adj : r*a ≤ q*q) (ratio : 2*r ≤ s)
    (mass : 9/4 ≤ s + 4*a) : 1 ≤ s-r := by
  by_contra! short
  have low : 1/4 < r := by linarith only [mass,short,one,q1]
  have high : r < 1 := by linarith only [ratio,short]
  have tail := mul_nonneg (sub_nonneg.mpr low.le) (sub_nonneg.mpr high.le)
  have ub := mul_self_le_mul_self q0 q1
  have lb := mul_lt_mul_of_pos_right
    (show 5/4 < r + 4*a by linarith only [mass,short]) (show 0 < r by linarith only [low])
  linarith only [lb,adj,tail,ub]

private theorem scalar_majority43 (q a r s : ℚ) (q0 : 0 ≤ q) (q1 : q ≤ 1/3)
    (one : a ≤ q) (adj : r*a ≤ q*q) (ratio : 11*r ≤ 10*s)
    (mass : 2 ≤ s + 4*a) : 3/20 < s-r := by
  by_contra! short
  have low : 1/2 ≤ r := by linarith only [mass,short,one,q1]
  have high : r ≤ 3/2 := by linarith only [ratio,short]
  have tail := mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr high)
  have ub := mul_self_le_mul_self q0 q1
  have lb := mul_le_mul_of_nonneg_right
    (show 37/20 ≤ r + 4*a by linarith only [mass,short]) (show 0 ≤ r by linarith only [low])
  linarith only [lb,adj,tail,ub,high]

private theorem opposite43 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {x y : P} (ne : x ≠ y) :
    prob F (fun f => f x < f y) + prob F (fun f => f y < f x) = 1 := by
  rw [← prob_one F full]
  apply prob_add F full
  · intro f _ h k
    exact h.asymm k
  · intro f hf
    exact iff_of_true trivial (lt_or_gt_of_ne (fun eq =>
      ne (range_injective ((full f).mp hf) eq)))

theorem quarter_separation43 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {x y : P} (win : 3/4 ≤ prob F (fun f => f x < f y)) :
    rankMass42 F full x + F.ncard ≤ rankMass42 F full y := by
  let _ := Fintype.ofFinite P
  have pos : 0 < (F.ncard : ℚ) := by exact_mod_cast order_family_positive F full
  have yx : ¬ y ≤ x := by
    intro h
    have e : {f ∈ F | f x < f y} = ∅ :=
      Set.eq_empty_of_forall_notMem (fun f hf => hf.2.not_ge (f.monotone h))
    rw [prob,e,Set.ncard_empty,Nat.cast_zero,zero_div] at win
    norm_num at win
  by_cases xy : x ≤ y
  · exact comparable_rank42 F full (lt_of_le_of_ne xy (fun e => yx e.ge))
  have ne : x ≠ y := fun e => xy e.le
  have z := scalar_quarter43 (prob F (fun f => f y < f x)) (prob F (fun f => f x = f y+1))
    (directedGap43 F full y x) (directedGap43 F full x y)
    (by unfold prob; positivity) (by linarith only [opposite43 F full ne,win])
    (prob_mono F full (fun _ _ h => by omega)) (directed_moment43 F full ne.symm)
    (three_quarters43 F full win) (by linarith only [pressure43 F full xy yx,win])
  rw [signed_gap43 F full x y, le_div_iff₀ pos] at z
  linarith only [z]

theorem majority_separation43 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {x y : P} (win : 2/3 ≤ prob F (fun f => f x < f y)) :
    rankMass42 F full x + 3/20 * F.ncard < rankMass42 F full y := by
  let _ := Fintype.ofFinite P
  have pos : 0 < (F.ncard : ℚ) := by exact_mod_cast order_family_positive F full
  have yx : ¬ y ≤ x := by
    intro h
    have e : {f ∈ F | f x < f y} = ∅ :=
      Set.eq_empty_of_forall_notMem (fun f hf => hf.2.not_ge (f.monotone h))
    rw [prob,e,Set.ncard_empty,Nat.cast_zero,zero_div] at win
    norm_num at win
  by_cases xy : x ≤ y
  · have u := comparable_rank42 F full (lt_of_le_of_ne xy (fun e => yx e.ge))
    linarith only [u,pos]
  have ne : x ≠ y := fun e => xy e.le
  have z := scalar_majority43 (prob F (fun f => f y < f x)) (prob F (fun f => f x = f y+1))
    (directedGap43 F full y x) (directedGap43 F full x y)
    (by unfold prob; positivity) (by linarith only [opposite43 F full ne,win])
    (prob_mono F full (fun _ _ h => by omega)) (directed_moment43 F full ne.symm)
    (two_thirds43 F full win) (by linarith only [pressure43 F full xy yx,win])
  rw [signed_gap43 F full x y, lt_div_iff₀ pos] at z
  linarith only [z]

theorem short_quarter43 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {x y : P} (ne : x ≠ y)
    (short : rankMass42 F full y < rankMass42 F full x + F.ncard) :
    1/4 < prob F (fun f => f y < f x) := by
  by_contra! le
  exact short.not_ge (quarter_separation43 F full (x := x) (y := y)
    (by linarith only [opposite43 F full ne,le]))

theorem positive_displacement43 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (no : ¬HasBalance F) (nt : ¬Std.Total (α := P) (· ≤ ·)) :
    ∃ x : P, ((earlierCount42 F x : ℚ)+1)*F.ncard < rankMass42 F full x := by
  let _ := Fintype.ofFinite P
  let U := Finset.univ.filter (fun x : P => ∃ v, ¬ v ≤ x ∧ ¬ x ≤ v)
  have non : U.Nonempty := by
    by_contra bad
    apply nt
    refine ⟨fun i j => ?_⟩
    by_cases h : i ≤ j
    · exact .inl h
    right
    by_contra g
    exact bad ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, g, h⟩⟩
  obtain ⟨x,hx,small⟩ := Finset.exists_min_image U (earlierCount42 F) non
  obtain ⟨v,vx,xv⟩ := (Finset.mem_filter.mp hx).2
  have below (a : P) (ax : Ahead F a x) : a ≤ x := by
    by_contra bad
    have xa : ¬ x ≤ a := by
      intro le
      have ne : x ≠ a := fun e => bad e.ge
      exact (score_lt42 F full no ax).asymm (score_lt42 F full no
        (ahead_strict F full (lt_of_le_of_ne le ne)))
    exact (score_lt42 F full no ax).not_ge (small a
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,xa,bad⟩))
  let k := earlierCount42 F x + 1
  have low (f : P →o ℕ) (hf : f ∈ F) : k ≤ f x := by
    let A := insert x {a | Ahead F a x}
    have e : A.ncard = k := by
      unfold A
      rw [Set.ncard_insert_of_notMem (show x ∉ {a | Ahead F a x} from ahead_irrefl F x)]
      rfl
    have card : A.toFinite.toFinset.card ≤ (Finset.Icc 1 (f x)).card := by
      refine Finset.card_le_card_of_injOn f ?_ (range_injective ((full f).mp hf)).injOn
      intro a ha
      have le : a ≤ x := by
        rcases A.toFinite.mem_toFinset.mp ha with h|h
        · exact h.le
        · exact below a h
      have r : f a ∈ Set.range f := ⟨a,rfl⟩
      rw [(full f).mp hf] at r
      exact Finset.mem_Icc.mpr ⟨r.1,f.monotone le⟩
    rw [← Set.ncard_eq_toFinset_card A A.toFinite,e] at card
    simpa using card
  have larger : ∃ f ∈ F, k < f x := by
    by_contra! bad
    have fixed : {f ∈ F | f x = k} = F :=
      Set.ext (fun f => ⟨fun h => h.1, fun h => ⟨h, le_antisymm (bad f h) (low f h)⟩⟩)
    have pos := order_family_positive F full
    obtain ⟨f,hf⟩ := (Set.ncard_pos (family_finite F full)).mp pos
    have r : f x ∈ Set.range f := ⟨x,rfl⟩
    rw [(full f).mp hf] at r
    have hk : k ≤ Nat.card P := (low f hf).trans r.2
    have peak := rank_peak36 F full vx xv k (Nat.card P) (Nat.succ_pos _) hk
      (by omega) (by omega)
    have pn : (F.ncard : ℚ) ≠ 0 := (show 0 < (F.ncard : ℚ) by exact_mod_cast pos).ne'
    rw [prob,fixed,div_self pn] at peak
    linarith only [peak]
  obtain ⟨f,hf,gt⟩ := larger
  let S := (family_finite F full).toFinset
  have lt : (∑ _g ∈ S, (k : ℚ)) < ∑ g ∈ S, (g x : ℚ) := by
    apply Finset.sum_lt_sum
    · intro g hg
      exact_mod_cast low g ((family_finite F full).mem_toFinset.mp hg)
    · exact ⟨f,(family_finite F full).mem_toFinset.mpr hf,by exact_mod_cast gt⟩
  have size : S.card = F.ncard := (Set.ncard_eq_toFinset_card F (family_finite F full)).symm
  rw [Finset.sum_const,nsmul_eq_mul,size,mul_comm] at lt
  refine ⟨x,?_⟩
  simpa only [k,S,rankMass42,Nat.cast_add,Nat.cast_one] using lt

theorem crossing_step43 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (no : ¬HasBalance F) (nt : ¬Std.Total (α := P) (· ≤ ·)) :
    ∃ x y : P, Next41 F x y ∧
      ((earlierCount42 F x : ℚ)+1)*F.ncard < rankMass42 F full x ∧
      (∀ z, Ahead F x z → rankMass42 F full z ≤ ((earlierCount42 F z : ℚ)+1)*F.ncard) ∧
      rankMass42 F full y < rankMass42 F full x + F.ncard := by
  let _ := Fintype.ofFinite P
  let D := Finset.univ.filter (fun x : P =>
    ((earlierCount42 F x : ℚ)+1)*F.ncard < rankMass42 F full x)
  obtain ⟨a,ha⟩ := positive_displacement43 F full no nt
  obtain ⟨x,hx,big⟩ := Finset.exists_max_image D (earlierCount42 F)
    ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩
  have pos := (Finset.mem_filter.mp hx).2
  have later (z : P) (h : Ahead F x z) :
      rankMass42 F full z ≤ ((earlierCount42 F z : ℚ)+1)*F.ncard := by
    by_contra! b
    exact (score_lt42 F full no h).not_ge (big z (Finset.mem_filter.mpr ⟨Finset.mem_univ _,b⟩))
  have succ : ∃ b, Ahead F x b := by
    by_contra h
    have last : insert x {p | Ahead F p x} = Set.univ := by
      apply Set.eq_univ_of_forall
      intro p
      by_cases e : p = x
      · exact .inl e
      exact .inr ((ahead_total F full no e).resolve_right (fun g => h ⟨p,g⟩))
    have sc := congrArg Set.ncard last
    rw [Set.ncard_insert_of_notMem (show x ∉ {p | Ahead F p x} from ahead_irrefl F x),
      Set.ncard_univ] at sc
    have sz : (earlierCount42 F x : ℚ)+1 = Nat.card P := by
      exact_mod_cast (show earlierCount42 F x+1 = Nat.card P from sc)
    have le : ∀ f ∈ (family_finite F full).toFinset, (f x : ℚ) ≤ Nat.card P := by
      intro f hf
      have r : f x ∈ Set.range f := ⟨x,rfl⟩
      rw [(full f).mp ((family_finite F full).mem_toFinset.mp hf)] at r
      exact_mod_cast r.2
    have sum := Finset.sum_le_sum le
    rw [Finset.sum_const,nsmul_eq_mul,← Set.ncard_eq_toFinset_card F (family_finite F full),
      mul_comm] at sum
    rw [sz] at pos
    exact pos.not_ge sum
  obtain ⟨b,bx⟩ := succ
  let T := Finset.univ.filter (Ahead F x)
  obtain ⟨y,hy,mini⟩ := Finset.exists_min_image T (earlierCount42 F)
    ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,bx⟩⟩
  have next : Next41 F x y := by
    refine ⟨(Finset.mem_filter.mp hy).2,fun p xp => ?_⟩
    by_cases e : p = y
    · exact .inl e
    exact .inr ((ahead_total F full no e).resolve_left (fun py =>
      (score_lt42 F full no py).not_ge (mini p (Finset.mem_filter.mpr ⟨Finset.mem_univ _,xp⟩))))
  have neg := later y next.1
  rw [score_next42 F full no next,Nat.cast_add,Nat.cast_one] at neg
  exact ⟨x,y,next,pos,later,by linarith only [neg,pos]⟩

theorem short_pair43 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (no : ¬HasBalance F) (nt : ¬Std.Total (α := P) (· ≤ ·)) :
    ∃ x y : P, Next41 F x y ∧ ¬ x ≤ y ∧ ¬ y ≤ x ∧
      prob F (fun f => f y < f x) ∈ Set.Ioo (1/4) (1/3) ∧
      ((earlierCount42 F x : ℚ)+1)*F.ncard < rankMass42 F full x ∧
      (∀ z, Ahead F x z → rankMass42 F full z ≤ ((earlierCount42 F z : ℚ)+1)*F.ncard) ∧
      rankMass42 F full x + 3/20 * F.ncard < rankMass42 F full y ∧
      rankMass42 F full y < rankMass42 F full x + F.ncard := by
  obtain ⟨x,y,next,above,later,short⟩ := crossing_step43 F full no nt
  have ne : x ≠ y := by rintro rfl; exact ahead_irrefl F x next.1
  have xy : ¬ x ≤ y := fun le =>
    short.not_ge (comparable_rank42 F full (lt_of_le_of_ne le ne))
  have yx : ¬ y ≤ x := fun le =>
    (score_lt42 F full no next.1).asymm (score_lt42 F full no
      (ahead_strict F full (lt_of_le_of_ne le ne.symm)))
  exact ⟨x,y,next,xy,yx,⟨short_quarter43 F full ne short,prob_lost F full next.1⟩,
    above,later,majority_separation43 F full (prob_win F full next.1).le,short⟩

end

end MinimumFrontier

namespace MinimumFrontier

variable {P : Type} [PartialOrder P] [Finite P]

theorem preferred_cap44 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {x y : P} (pref : Preferred F x y) (j : ℕ) (hj : 1 ≤ j) :
    prob F (fun f => f y = f x + j) ≤ prob F (fun f => f y = f x + 1) := by
  let U := {f ∈ F | f y = f x + j}
  let V := {f ∈ F | f y = f x + 1}
  have after (u : U) : u.val x < u.val y := by
    have hy : u.val y = u.val x + j := u.property.2
    omega
  have build (u : U) : ∃ v : V, v.val x = u.val x ∧
      ∀ t, v.val t = pull38 (u.val y) (u.val x + 1) (u.val t) := by
    have low (p : P) (py : p < y) : u.val p ≤ u.val x :=
      u.val.monotone (pref.2.2.1 p py).le
    have hxy := after u
    obtain ⟨g,hg,move⟩ := earlier38 F full u.property.1 hxy low
    have gx : g x = u.val x := by
      rw [move]
      unfold pull38
      split_ifs <;> omega
    have gy : g y = g x + 1 := by
      rw [gx, move y]
      simp [pull38]
    exact ⟨⟨g,hg,gy⟩,gx,move⟩
  choose g hg using build
  have inj : Function.Injective g := by
    intro u v eq
    have ex : u.val x = v.val x := by rw [← (hg u).1, eq, (hg v).1]
    have ey : u.val y = v.val y := by rw [u.property.2, v.property.2, ex]
    apply Subtype.ext
    ext t
    apply unpull38 (j := u.val y) (k := u.val x + 1) (after u)
    rw [← (hg u).2 t, eq, (hg v).2 t, ey, ex]
  let _ : Finite V := ((ExactOrderRank.family_finite F full).subset
    (show V ⊆ F from fun _ h => h.1)).to_subtype
  have cmp := Nat.card_le_card_of_injective g inj
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at cmp
  unfold prob
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr cmp) (by positivity)

end MinimumFrontier

namespace MinimumFrontier

private theorem packing_prefix44 {A : Type} (S : Finset A) (d : A → ℕ) (a : ℕ)
    (pos : ∀ x ∈ S, 1 ≤ d x)
    (cap : ∀ j : ℕ, 1 ≤ j → (S.filter (fun x => d x = j)).card ≤ a) (k : ℕ) :
    (∑ x ∈ S, if d x ≤ k then (1 : ℕ) else 0) ≤ a*k := by
  induction k with
  | zero =>
    rw [Nat.mul_zero]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro x hx
    have hp := pos x hx
    split_ifs <;> omega
  | succ k ih =>
    have level : (∑ x ∈ S, if d x = k+1 then (1 : ℕ) else 0) ≤ a := by
      rw [← Finset.sum_filter]
      simpa using cap (k+1) (by omega)
    calc
      _ = ∑ x ∈ S, ((if d x ≤ k then (1 : ℕ) else 0) +
          (if d x = k+1 then (1 : ℕ) else 0)) := by
        apply Finset.sum_congr rfl
        intro x _
        split_ifs <;> omega
      _ ≤ a*k+a := by
        rw [Finset.sum_add_distrib]
        exact Nat.add_le_add ih level
      _ = a*(k+1) := by ring

theorem packing44 {A : Type} (S : Finset A) (d : A → ℕ) (a : ℕ)
    (pos : ∀ x ∈ S, 1 ≤ d x)
    (cap : ∀ j : ℕ, 1 ≤ j → (S.filter (fun x => d x = j)).card ≤ a) :
    S.card*S.card + S.card*a ≤ 2*a*(∑ x ∈ S, d x) := by
  let weak (x y : A) : ℕ := if d y ≤ d x then 1 else 0
  let strict (x y : A) : ℕ := if d y ≤ d x - 1 then 1 else 0
  have pair (x y : A) (hy : y ∈ S) : weak x y + strict y x = 1 := by
    have hp := pos y hy
    unfold weak strict
    split_ifs <;> omega
  have flip : (∑ x ∈ S, ∑ y ∈ S, strict y x) =
      ∑ x ∈ S, ∑ y ∈ S, strict x y := by
    conv_lhs => rw [Finset.sum_comm]
  have count : S.card*S.card =
      (∑ x ∈ S, ∑ y ∈ S, weak x y) + (∑ x ∈ S, ∑ y ∈ S, strict x y) := by
    calc
      _ = (∑ _x ∈ S, ∑ _y ∈ S, (1 : ℕ)) := by
        simp only [Finset.sum_const, smul_eq_mul, mul_one]
      _ = ∑ x ∈ S, ∑ y ∈ S, (weak x y + strict y x) := by
        apply Finset.sum_congr rfl
        intro x _
        exact Finset.sum_congr rfl (fun y hy => (pair x y hy).symm)
      _ = _ := by
        simp only [Finset.sum_add_distrib]
        rw [flip]
  calc
    _ = ∑ x ∈ S, ((∑ y ∈ S, weak x y) + (∑ y ∈ S, strict x y) + a) := by
      rw [count]
      simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ x ∈ S, 2*a*d x := by
      apply Finset.sum_le_sum
      intro x hx
      have h₁ : (∑ y ∈ S, weak x y) ≤ a*d x :=
        packing_prefix44 S d a pos cap (d x)
      have h₂ : (∑ y ∈ S, strict x y) ≤ a*(d x - 1) :=
        packing_prefix44 S d a pos cap (d x - 1)
      calc
        _ ≤ a*d x + a*(d x - 1) + a := Nat.add_le_add_right (Nat.add_le_add h₁ h₂) _
        _ = a*d x + a*((d x - 1)+1) := by ring
        _ = 2*a*d x := by rw [Nat.sub_add_cancel (pos x hx)]; ring
    _ = _ := by rw [Finset.mul_sum]

end MinimumFrontier

namespace MinimumFrontier

open ExactOrderRank

noncomputable section

open scoped Classical

variable {P : Type} [PartialOrder P] [Finite P]

theorem preferred_packing44 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {x y : P} (pref : Preferred F x y) :
    let p := prob F (fun f => f x < f y)
    let a := prob F (fun f => f y = f x + 1)
    p*p + p*a ≤ 2*a*directedGap43 F full x y := by
  let _ := Fintype.ofFinite P
  let S := (family_finite F full).toFinset
  let T := S.filter (fun f => f x < f y)
  let d (f : P →o ℕ) := f y - f x
  let A := {f ∈ F | f y = f x+1}.ncard
  have mt (f : P →o ℕ) : f ∈ T ↔ f ∈ F ∧ f x < f y := by simp [T,S]
  have pos : 0 < (F.ncard : ℚ) := by exact_mod_cast order_family_positive F full
  have cap (j : ℕ) (hj : 1 ≤ j) : (T.filter (fun f => d f = j)).card ≤ A := by
    have e : {f ∈ F | f y = f x+j} =
        ((T.filter (fun f => d f = j)) : Set (P →o ℕ)) := by
      ext f
      simp only [Set.mem_ofPred_eq,Finset.mem_coe,Finset.mem_filter,mt,d]
      constructor
      · rintro ⟨hf,h⟩
        exact ⟨⟨hf,by omega⟩,by omega⟩
      · rintro ⟨⟨hf,h⟩,b⟩
        exact ⟨hf,by omega⟩
    have u := preferred_cap44 F full pref j hj
    unfold prob at u
    rw [e,Set.ncard_coe_finset,div_le_div_iff_of_pos_right pos] at u
    exact_mod_cast u
  have lower (f : P →o ℕ) (hf : f ∈ T) : 1 ≤ d f := by
    have := ((mt f).mp hf).2
    unfold d
    omega
  have packed := packing44 T d A lower cap
  have sums : (∑ f ∈ S, ((f y - f x : ℕ) : ℚ)) =
      (∑ f ∈ T, (d f : ℚ)) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro f fs ft
    have le : f y ≤ f x := le_of_not_gt (fun h => ft (Finset.mem_filter.mpr ⟨fs,h⟩))
    simp [d,Nat.sub_eq_zero_of_le le]
  have e : {f ∈ F | f x < f y} = (T : Set (P →o ℕ)) := Set.ext (fun f => (mt f).symm)
  dsimp only
  unfold prob directedGap43
  rw [sums,e,Set.ncard_coe_finset,div_mul_div_comm,div_mul_div_comm,← add_div,
    ← mul_div_assoc (2 : ℚ),div_mul_div_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast packed

end

end MinimumFrontier

namespace MinimumFrontier

open ExactOrderRank

variable {P : Type} [PartialOrder P] [Finite P]

theorem preferred_displacement44 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {x y : P} (pref : Preferred F x y) :
    prob F (fun f => f x < f y) <
      (rankMass42 F full y - rankMass42 F full x) / F.ncard := by
  let p := prob F (fun f => f x < f y)
  let q := prob F (fun f => f y < f x)
  let a := prob F (fun f => f x = f y+1)
  have ne : x ≠ y := fun e => pref.1 e.le
  have ha : 0 ≤ a := by unfold a prob; positivity
  have hq : 0 ≤ q := by unfold q prob; positivity
  have lo : 2/3 < p := prob_win F full (show Ahead F x y from pref.2.2.2)
  have hi : q < 1/3 := prob_lost F full (show Ahead F x y from pref.2.2.2)
  have le : a ≤ q := by
    apply prob_mono F full
    intro f _ h
    omega
  have g : p*p+p*a ≤ 2*a*directedGap43 F full x y := by
    unfold a
    rw [← adj_eq42 F full pref.1 pref.2.1]
    exact preferred_packing44 F full pref
  have r : directedGap43 F full y x * a ≤ q*q := directed_moment43 F full ne.symm
  have h := mul_pos (show 0 < p-2*q by linarith only [lo,hi])
    (show 0 < p+q by linarith only [lo,hq])
  rw [← signed_gap43 F full x y]
  change p < _
  by_contra! b
  linarith only [h,g,r,mul_le_mul_of_nonneg_right b ha,
    mul_le_mul_of_nonneg_left le (show 0 ≤ p by linarith only [lo])]

theorem reversal_cost44 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {x y : P} (yx : ¬y ≤ x) :
    (((Set.Iio x).ncard : ℚ)+1)*F.ncard + ({f ∈ F | f y < f x}.ncard : ℚ)
      ≤ rankMass42 F full x := by
  classical
  let S := (family_finite F full).toFinset
  have size : S.card = F.ncard := (Set.ncard_eq_toFinset_card F (family_finite F full)).symm
  have each : ∀ f ∈ S, (Set.Iio x).ncard + 1 + (if f y < f x then 1 else 0) ≤ f x := by
    intro f hf
    have mem := (family_finite F full).mem_toFinset.mp hf
    have h := (full f).mp mem
    have low := lower_rank37 F full x f mem
    split
    · rename_i fy
      have bound : (insert y (Set.Iio x)).ncard ≤ (Finset.range (f x-1)).card := by
        rw [← Set.ncard_coe_finset]
        refine Set.ncard_le_ncard_of_injOn (fun t => f t - 1) ?_ ?_
        · intro t ht
          have lt : f t < f x := by
            rcases ht with rfl|lt
            · exact fy
            exact lt_of_le_of_ne (f.monotone (Set.mem_Iio.mp lt).le)
              (fun e => (Set.mem_Iio.mp lt).ne (range_injective h e))
          have pos := (in_bounds h t).1
          exact Finset.mem_range.mpr (by omega)
        · intro a _ b _ eq
          have aa := (in_bounds h a).1
          have bb := (in_bounds h b).1
          apply range_injective h
          change f a-1 = f b-1 at eq
          omega
      rw [Finset.card_range,Set.ncard_insert_of_notMem
        (show y ∉ Set.Iio x from fun hy => yx (Set.mem_Iio.mp hy).le)] at bound
      omega
    · omega
  have h := Finset.sum_le_sum each
  have eq : {f ∈ F | f y < f x} = ((S.filter (fun f => f y < f x)) : Set (P →o ℕ)) := by
    ext f
    simp [S]
  simp only [Finset.sum_add_distrib, Finset.sum_const,smul_eq_mul,size] at h
  rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one,
    Nat.mul_comm F.ncard] at h
  rw [eq,Set.ncard_coe_finset]
  unfold rankMass42
  rw [add_mul,one_mul]
  simp only [mul_one] at h
  exact_mod_cast h

theorem crossing_left44 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (no : ¬HasBalance F) {x y : P} (step : Next41 F x y) (xy : ¬x ≤ y) (yx : ¬y ≤ x)
    (down : rankMass42 F full y ≤ ((earlierCount42 F y : ℚ)+1)*F.ncard) :
    ∃ z, Ahead F z x ∧ ¬z ≤ x ∧ ¬x ≤ z := by
  let _ := Fintype.ofFinite P
  have pos : 0 < (F.ncard : ℚ) := by exact_mod_cast order_family_positive F full
  by_contra! fail
  have all : ∀ z, Ahead F z x → z < x := by
    intro z zx
    have nx : ¬x ≤ z := fun h => ahead_irrefl F x (local_prior39 F full no zx h)
    exact lt_of_le_not_ge (Classical.byContradiction (fun h => nx (fail z zx h))) nx
  have contain (z : P) (zy : z < y) : z < x := by
    have az := ahead_strict F full zy
    have zx : z ≠ x := fun e => xy (e ▸ zy.le)
    apply all
    apply (ahead_total F full no zx).resolve_right
    intro xz
    rcases step.2 z xz with rfl|yz
    · exact lt_irrefl _ zy
    exact (score_lt42 F full no az).not_ge (score_lt42 F full no yz).le
  have pref : Preferred F x y := ⟨xy,yx,contain,step.1⟩
  have eq : {z | Ahead F z x} = Set.Iio x :=
    Set.ext fun z => ⟨all z, fun h => ahead_strict F full (Set.mem_Iio.mp h)⟩
  have count : earlierCount42 F y = (Set.Iio x).ncard + 1 := by
    rw [score_next42 F full no step]
    unfold earlierCount42
    rw [eq]
  have diff := preferred_displacement44 F full pref
  have split := opposite43 F full (show x ≠ y from fun e => xy e.le)
  unfold prob at diff split
  rw [div_lt_div_iff_of_pos_right pos] at diff
  rw [← add_div,div_eq_iff pos.ne',one_mul] at split
  rw [count,Nat.cast_add,Nat.cast_one] at down
  linarith only [down,diff,split,reversal_cost44 F full yx]

end MinimumFrontier

namespace MinimumFrontier

open ExactOrderRank

variable {P : Type} [PartialOrder P]

theorem reverse_size44 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P)) :
    {g : Pᵒᵈ →o ℕ | Set.range g = Set.Icc 1 (Nat.card Pᵒᵈ)}.ncard = F.ncard := by
  have h := reverse_count F full (fun _ => True) (fun _ => True) (fun _ _ => Iff.rfl)
  simp only [and_true] at h
  exact h.symm

theorem reverse_ahead44 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P)) (x y : P) :
    Ahead {g : Pᵒᵈ →o ℕ | Set.range g = Set.Icc 1 (Nat.card Pᵒᵈ)}
      (OrderDual.toDual y) (OrderDual.toDual x) ↔ Ahead F x y := by
  have hc : {f ∈ F | f x < f y}.ncard =
      {g ∈ {g : Pᵒᵈ →o ℕ | Set.range g = Set.Icc 1 (Nat.card Pᵒᵈ)} |
        g (OrderDual.toDual y) < g (OrderDual.toDual x)}.ncard :=
    reverse_count F full (fun f => f x < f y)
      (fun g => g (OrderDual.toDual y) < g (OrderDual.toDual x))
      (fun f hf => (reverse_order ((full f).mp hf) y x).symm)
  unfold Ahead
  rw [reverse_size44 F full,hc]

variable [Finite P]

theorem reverse_mass44 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P)) (x : P) :
    rankMass42 F full x +
      rankMass42 {g : Pᵒᵈ →o ℕ | Set.range g = Set.Icc 1 (Nat.card Pᵒᵈ)}
        (fun _ => Iff.rfl) (OrderDual.toDual x) = ((Nat.card P : ℚ)+1)*F.ncard := by
  classical
  let G := {g : Pᵒᵈ →o ℕ | Set.range g = Set.Icc 1 (Nat.card Pᵒᵈ)}
  have gf : ∀ g, g ∈ G ↔ Set.range g = Set.Icc 1 (Nat.card Pᵒᵈ) := fun _ => Iff.rfl
  let S := (family_finite F full).toFinset
  let T := (family_finite G gf).toFinset
  have size : S.card = F.ncard := (Set.ncard_eq_toFinset_card F (family_finite F full)).symm
  have ok (f : P →o ℕ) (hf : f ∈ S) : Set.range f = Set.Icc 1 (Nat.card P) :=
    (full f).mp ((family_finite F full).mem_toFinset.mp hf)
  have exchange : (∑ f ∈ S, (reverseTimes f (OrderDual.toDual x) : ℚ)) =
      ∑ g ∈ T, (g (OrderDual.toDual x) : ℚ) := by
    refine Finset.sum_bij (fun f _ => reverseTimes f) ?_ ?_ ?_ ?_
    · intro f hf
      exact (family_finite G gf).mem_toFinset.mpr (reverse_full (ok f hf))
    · intro f hf g hg e
      exact (reverse_twice (ok f hf)).symm.trans
        ((congrArg reverseTimes e).trans (reverse_twice (ok g hg)))
    · intro g hg
      have rg : Set.range g = Set.Icc 1 (Nat.card Pᵒᵈ) :=
        (family_finite G gf).mem_toFinset.mp hg
      exact ⟨reverseTimes g, (family_finite F full).mem_toFinset.mpr
        ((full _).mpr (reverse_full rg)), reverse_twice rg⟩
    · intro f hf
      rfl
  change (∑ f ∈ S, (f x : ℚ)) + (∑ g ∈ T, (g (OrderDual.toDual x) : ℚ)) = _
  rw [← exchange, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _f ∈ S, ((Nat.card P : ℚ) + 1) := by
      apply Finset.sum_congr rfl
      intro f hf
      have e : f x + reverseTimes f (OrderDual.toDual x) = Nat.card P + 1 := by
        change f x + (Nat.card P + 1 - f x) = Nat.card P + 1
        have := (in_bounds (ok f hf) x).2
        omega
      exact_mod_cast e
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,size,mul_comm]

theorem reverse_earlier44 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (no : ¬HasBalance F) (x : P) :
    earlierCount42 F x +
      earlierCount42 {g : Pᵒᵈ →o ℕ | Set.range g = Set.Icc 1 (Nat.card Pᵒᵈ)}
        (OrderDual.toDual x) + 1 = Nat.card P := by
  classical
  let G := {g : Pᵒᵈ →o ℕ | Set.range g = Set.Icc 1 (Nat.card Pᵒᵈ)}
  let A := {a | Ahead F a x}
  let B := {a | Ahead F x a}
  have flip : earlierCount42 G (OrderDual.toDual x) = B.ncard := by
    unfold earlierCount42
    refine Set.ncard_congr (fun p _ => OrderDual.ofDual p) ?_ ?_ ?_
    · intro p hp
      exact (reverse_ahead44 F full x (OrderDual.ofDual p)).mp hp
    · intro p q hp hq e
      exact e
    · intro p hp
      exact ⟨OrderDual.toDual p, (reverse_ahead44 F full x p).mpr hp,rfl⟩
  have dis : Disjoint A B := Set.disjoint_left.mpr fun a ha hb =>
    (score_lt42 F full no ha).asymm (score_lt42 F full no hb)
  have out : x ∉ A ∪ B := fun h => h.elim (ahead_irrefl F x) (ahead_irrefl F x)
  have all : insert x (A ∪ B) = Set.univ := by
    ext a
    constructor
    · exact fun _ => Set.mem_univ _
    · intro _
      by_cases e : a = x
      · exact .inl e
      exact .inr (ahead_total F full no e)
  change A.ncard + earlierCount42 G (OrderDual.toDual x) + 1 = Nat.card P
  rw [flip, ← Set.ncard_union_eq dis A.toFinite B.toFinite,
    ← Set.ncard_insert_of_notMem out, all, Set.ncard_univ]

end MinimumFrontier

namespace FiniteOrderCorrelation

private def sharpPhi44 (N t : ℕ) : ℕ :=
  210*N^5*t^2 + 140*N^4*t^3 + 105*N^3*t^4 + 84*N^2*t^5 + 240*t^7

private def sharpSlope44 (N t : ℕ) : ℕ :=
  N^5 + N^4*t + N^3*t^2 + N^2*t^3 + 4*t^5

private theorem sharpMono44 (N s t : ℕ) (h : s ≤ t) :
    sharpPhi44 N s ≤ sharpPhi44 N t := by
  unfold sharpPhi44
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 3)))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 4)))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 5)))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 7))

set_option maxHeartbeats 1600000 in
private theorem sharpIncrement44 (N u d : ℕ) :
    sharpPhi44 N (u+d) ≤ sharpPhi44 N u +
      d * (420*(u+d)*sharpSlope44 N (u+d)) := by
  calc
    _ ≤ sharpPhi44 N (u+d) + d^2 * (
        210*N^5 + 140*N^4*(3*u+2*d) + 105*N^3*(6*u^2+8*u*d+3*d^2) +
        84*N^2*(10*u^3+20*u^2*d+15*u*d^2+4*d^3) +
        240*(21*u^5+70*u^4*d+105*u^3*d^2+84*u^2*d^3+35*u*d^4+6*d^5)) :=
      Nat.le_add_right _ _
    _ = _ := by unfold sharpPhi44 sharpSlope44; ring

private theorem sharpSlopeBound44 (N t : ℕ) (ht : t ≤ N) :
    (N-t)*sharpSlope44 N t ≤ N^6 := by
  have am : 4*N*t ≤ N^2 + 4*t^2 := by
    have h : 4*(N : ℤ)*t ≤ (N : ℤ)^2 + 4*(t : ℤ)^2 := by
      nlinarith only [sq_nonneg ((N : ℤ) - 2*t)]
    exact_mod_cast h
  have eq : (N-t)*sharpSlope44 N t + (N^2+4*t^2)*t^4 =
      N^6 + 4*N*t*t^4 := by
    have aux (k : ℕ) : k*sharpSlope44 (t+k) t + ((t+k)^2+4*t^2)*t^4 =
        (t+k)^6 + 4*(t+k)*t*t^4 := by unfold sharpSlope44; ring
    have e := aux (N-t)
    rwa [Nat.add_sub_of_le ht] at e
  exact Nat.le_of_add_le_add_right
    ((Nat.add_le_add_left (Nat.mul_le_mul_right (t^4) am)
      ((N-t)*sharpSlope44 N t)).trans eq.le)

private theorem sharpStep44 (N Q B t u : ℕ) (ht : t ≤ N) (hu : u ≤ t)
    (step : (t-u)*Q ≤ (N-t)*B) :
    Q * sharpPhi44 N t ≤ Q * sharpPhi44 N u + (420*N^6*B)*t := by
  have inc := sharpIncrement44 N u (t-u)
  rw [Nat.add_sub_of_le hu] at inc
  have charge : Q * ((t-u) * (420*t*sharpSlope44 N t)) ≤ (420*N^6*B)*t := by
    calc
      _ = ((t-u)*Q) * (420*t*sharpSlope44 N t) := by ring
      _ ≤ ((N-t)*B) * (420*t*sharpSlope44 N t) := Nat.mul_le_mul_right _ step
      _ = (420*t*B) * ((N-t)*sharpSlope44 N t) := by ring
      _ ≤ (420*t*B) * (N^6) := Nat.mul_le_mul_left _ (sharpSlopeBound44 N t ht)
      _ = _ := by ring
  have scaled := Nat.mul_le_mul_left Q inc
  rw [Nat.mul_add Q (sharpPhi44 N u)] at scaled
  exact scaled.trans (Nat.add_le_add_left charge _)

private theorem sharpSum44 (m N Q B : ℕ) (T : ℕ → ℕ) (zero : T m = 0)
    (bound : T 0 ≤ N) (mono : ∀ i < m, T (i+1) ≤ T i)
    (step : ∀ i < m, (T i - T (i+1))*Q ≤ (N - T i)*B) :
    Q * sharpPhi44 N (T 0) ≤ (420*N^6*B) * (∑ i ∈ Finset.range m, T i) := by
  have run : ∀ k ≤ m, T k ≤ N ∧
      Q * sharpPhi44 N (T 0) ≤ Q * sharpPhi44 N (T k) +
        (420*N^6*B) * (∑ i ∈ Finset.range k, T i) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨bound, by simp⟩
    | succ k ih =>
      intro hk
      have lt : k < m := hk
      obtain ⟨top, part⟩ := ih lt.le
      have down := mono k lt
      have localStep := sharpStep44 N Q B (T k) (T (k+1)) top down (step k lt)
      refine ⟨down.trans top, ?_⟩
      rw [Finset.sum_range_succ]
      calc
        _ ≤ Q * sharpPhi44 N (T k) + (420*N^6*B) * (∑ i ∈ Finset.range k, T i) :=
          part
        _ ≤ (Q * sharpPhi44 N (T (k+1)) + (420*N^6*B)*T k) +
            (420*N^6*B) * (∑ i ∈ Finset.range k, T i) :=
          Nat.add_le_add_right localStep _
        _ = _ := by ring
  have total := (run m (Nat.le_refl _)).2
  rw [zero] at total
  simpa [sharpPhi44] using total

private theorem sharpInitial44 (N Q t p q r a b : ℕ) (hp : 0 < p)
    (small : p*Q ≤ q*N) (large : r*N ≤ p*t)
    (coeff : 420*a*p^6*q ≤ b*sharpPhi44 p r) :
    (420*N^6)*(a*Q) ≤ b*sharpPhi44 N t := by
  have scale : 0 < p^7 := pow_pos hp _
  apply Nat.le_of_mul_le_mul_left _ scale
  calc
    _ = (420*a*p^6*N^6)*(p*Q) := by ring
    _ ≤ (420*a*p^6*N^6)*(q*N) := Nat.mul_le_mul_left _ small
    _ = (420*a*p^6*q)*N^7 := by ring
    _ ≤ (b*sharpPhi44 p r)*N^7 := Nat.mul_le_mul_right _ coeff
    _ = b*sharpPhi44 (p*N) (r*N) := by unfold sharpPhi44; ring
    _ ≤ b*sharpPhi44 (p*N) (p*t) := Nat.mul_le_mul_left _ (sharpMono44 _ _ _ large)
    _ = _ := by unfold sharpPhi44; ring

theorem poly_majority44 (m N Q B : ℕ) (T : ℕ → ℕ) (zero : T m = 0)
    (pos : 0 < N) (small : 30001*Q ≤ 10001*N) (large : 20000*N ≤ 30001*T 0)
    (bound : T 0 ≤ N) (mono : ∀ i < m, T (i+1) ≤ T i)
    (step : ∀ i < m, (T i - T (i+1))*Q ≤ (N - T i)*B) :
    129*(Q*Q) ≤ 100*(B * (∑ i ∈ Finset.range m, T i)) := by
  have initial := sharpInitial44 N Q (T 0) 30001 10001 20000 129 100
    (by norm_num) small large (by unfold sharpPhi44; norm_num)
  have total := sharpSum44 m N Q B T zero bound mono step
  rw [Nat.mul_assoc (420*N^6) B] at total
  have scale : 0 < 420*N^6 := Nat.mul_pos (by norm_num) (pow_pos pos _)
  apply Nat.le_of_mul_le_mul_left _ scale
  calc
    _ = ((420*N^6)*(129*Q))*Q := by ring
    _ ≤ (100*sharpPhi44 N (T 0))*Q := Nat.mul_le_mul_right _ initial
    _ = 100*(Q*sharpPhi44 N (T 0)) := by ring
    _ ≤ 100*((420*N^6)*(B * ∑ i ∈ Finset.range m, T i)) := Nat.mul_le_mul_left _ total
    _ = _ := by ring

noncomputable section

open scoped Classical

variable {P : Type} [PartialOrder P] [Fintype P]

theorem bias_transfer44 (m : ℕ) (x y : P) (hm : 0 < m) (a b : ℕ)
    (bias :
      (a = 2 ∧ b = 1 ∧ 3000 * (timeSet m ([] : List (P × P))).card ≤ 4001 * tail43 m x y 0) ∨
      (a = 129 ∧ b = 100 ∧ 20000 * (timeSet m ([] : List (P × P))).card ≤ 30001 * tail43 m x y 0)) :
    a * (((timeSet m ([] : List (P × P))) ×ˢ (Finset.univ : Finset (Fin m))).filter
      (fun p => p.1 y < p.2 ∧ p.2 < p.1 x)).card ≤
    b * (((timeSet m ([] : List (P × P))) ×ˢ (Finset.univ : Finset (Fin m))).filter
      (fun p => p.1 x < p.2 ∧ p.2 ≤ p.1 y)).card := by
  let S := timeSet m ([] : List (P × P))
  let N := S.card
  let T := tail43 m x y
  let Q := (timeSet m [(y,x)]).card
  let B := (S.filter (fun r => r y = r x)).card
  have bp : 0 < B := by
    let r : P → Fin m := fun _ => ⟨0,hm⟩
    exact Finset.card_pos.mpr ⟨r,Finset.mem_filter.mpr
      ⟨mem_timeSet.mpr ⟨fun _ _ _ => le_rfl, by simp [Comparisons]⟩,rfl⟩⟩
  have pos : 0 < N := bp.trans_le (Finset.card_filter_le _ _)
  have zero : T m = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro r hr
    have lt := (Finset.mem_filter.mp hr).2
    have := (r y).isLt
    omega
  have bound : T 0 ≤ N := Finset.card_filter_le _ _
  have mono : ∀ i < m, T (i+1) ≤ T i := by
    intro i _
    apply Finset.card_le_card
    intro r hr
    obtain ⟨h,e⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨h, by omega⟩
  have step : ∀ i < m, (T i - T (i+1))*Q ≤ (N - T i)*B := by
    intro i _
    unfold T N S
    rw [tail_diff43,tail_compl43]
    exact shift_step43 m x y hm i
  have both : Q + T 0 ≤ N := grid_balance43 m x y
  have hi : a * (Q*Q) ≤ b * (B * ∑ i ∈ Finset.range m, T i) := by
    change (a = 2 ∧ b = 1 ∧ 3000*N ≤ 4001*T 0) ∨
      (a = 129 ∧ b = 100 ∧ 20000*N ≤ 30001*T 0) at bias
    rcases bias with ⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩
    · rw [one_mul]
      exact poly_tails43 m N Q B T zero pos (by omega) h bound mono step
    · exact poly_majority44 m N Q B T zero pos (by omega) h bound mono step
  unfold T at hi
  rw [layer43] at hi
  have lo := Nat.mul_le_mul_left a (gap_grid43 m y x hm)
  have cut := lo.trans hi
  change a * (_ * B) ≤ b * (B * _) at cut
  rw [← mul_assoc a, mul_comm B _, ← mul_assoc b] at cut
  exact Nat.le_of_mul_le_mul_right cut bp

end

end FiniteOrderCorrelation

namespace FiniteOrderCorrelation

noncomputable section

open scoped Classical

private theorem grid_numerics44 (N T L R K a b : ℕ)
    (pos : 0 < L)
    (u : 30000*N ≤ (30000*L + 1)*K) (l : R*K ≤ T)
    (h : (a = 2 ∧ b = 1 ∧ 3*L ≤ 4*R) ∨ (a = 129 ∧ b = 100 ∧ 2*L ≤ 3*R)) :
    (a = 2 ∧ b = 1 ∧ 3000*N ≤ 4001*T) ∨ (a = 129 ∧ b = 100 ∧ 20000*N ≤ 30001*T) := by
  rw [add_mul,one_mul,mul_assoc] at u
  have kl : K ≤ L*K := Nat.le_mul_of_pos_left K pos
  rcases h with ⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩
  · have t := Nat.mul_le_mul_right K h
    rw [mul_assoc,mul_assoc] at t
    exact .inl ⟨rfl,rfl,by omega⟩
  · have t := Nat.mul_le_mul_right K h
    rw [mul_assoc,mul_assoc] at t
    exact .inr ⟨rfl,rfl,by omega⟩

variable {P : Type} [PartialOrder P] [Fintype P]

theorem bias_ranks44 (x y : P) (a b : ℕ) (F G : Finset (P →o ℕ))
    (hF : ∀ f, f ∈ F ↔ f ∈ oneBasedOrders [(x,y)])
    (hG : ∀ f, f ∈ G ↔ f ∈ oneBasedOrders [(y,x)])
    (pos : 0 < volumeRanks P)
    (h : (a = 2 ∧ b = 1 ∧ 3*volumeRanks P ≤ 4*F.card) ∨
         (a = 129 ∧ b = 100 ∧ 2*volumeRanks P ≤ 3*F.card)) :
    a * (∑ f ∈ G, (f x - f y)) ≤ b * (∑ f ∈ F, (f y - f x)) := by
  obtain ⟨M,hu⟩ := volume_approx P 30000
  obtain ⟨L,he⟩ := tie_small43 (Option P) (b+1)
  obtain ⟨J,hl⟩ := ordered_approx43 x y 1
  let m := J+M+L+Fintype.card P+1
  have hm : 0 < m := Nat.succ_pos _
  have u := (hu m (by unfold m; omega)).2
  have l := (hl m (by unfold m; omega)).1
  have e : (oneBasedOrders [(x,y)]).ncard = F.card := by
    have eq : oneBasedOrders [(x,y)] = (F : Set (P →o ℕ)) := Set.ext (fun f => (hF f).symm)
    rw [eq,Set.ncard_coe_finset]
  rw [e,← zeroth43] at l
  have bias := grid_numerics44 _ _ _ _ _ _ _ pos u l h
  have c := bias_transfer44 m x y hm a b bias
  have left := marked_lower43 m y x G (fun f hf => (hG f).mp hf)
  have right := marked_upper43 m x y F hF
  have err := he m (by unfold m; omega)
  rw [Fintype.card_option] at err
  exact cancel_grid43 a b _ _ _ _ (Nat.choose_pos (by unfold m; omega)) err
    (((Nat.mul_le_mul_left a left).trans c).trans (Nat.mul_le_mul_left b right))

end

end FiniteOrderCorrelation

namespace MinimumFrontier

open ExactOrderRank FiniteOrderCorrelation

noncomputable section

open scoped Classical

variable {P : Type} [PartialOrder P] [Finite P]

private theorem directed_ratio44 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (x y : P) (a b : ℕ)
    (h : (a = 2 ∧ b = 1 ∧ 3/4 ≤ prob F (fun f => f x < f y)) ∨
      (a = 129 ∧ b = 100 ∧ 2/3 ≤ prob F (fun f => f x < f y))) :
    (a : ℚ) * directedGap43 F full y x ≤ (b : ℚ) * directedGap43 F full x y := by
  let _ := Fintype.ofFinite P
  let S := (family_finite F full).toFinset
  let T (u v : P) := S.filter (fun f => f u < f v)
  have mt (u v : P) (f : P →o ℕ) : f ∈ T u v ↔ f ∈ F ∧ f u < f v := by simp [T,S]
  have ht (u v : P) (f : P →o ℕ) : f ∈ T u v ↔ f ∈ oneBasedOrders [(u,v)] := by
    rw [mt,full,Nat.card_eq_fintype_card]
    exact (Pad43.one u v f).symm
  have size : volumeRanks P = F.ncard := by
    have eq : oneBasedOrders ([] : List (P × P)) = F := by
      ext f
      rw [full,Nat.card_eq_fintype_card]
      simp [oneBasedOrders]
    unfold volumeRanks
    rw [← oneBasedOrders_ncard,eq]
  have pos : 0 < (F.ncard : ℚ) := by exact_mod_cast order_family_positive F full
  have win : prob F (fun f => f x < f y) = ((T x y).card : ℚ) / F.ncard := by
    have e : {f ∈ F | f x < f y} = (T x y : Set (P →o ℕ)) := Set.ext (fun f => (mt x y f).symm)
    rw [prob,e,Set.ncard_coe_finset]
  have bias : (a = 2 ∧ b = 1 ∧ 3*volumeRanks P ≤ 4*(T x y).card) ∨
      (a = 129 ∧ b = 100 ∧ 2*volumeRanks P ≤ 3*(T x y).card) := by
    rw [size]
    rcases h with ⟨ha,hb,v⟩|⟨ha,hb,v⟩
    · refine .inl ⟨ha,hb,?_⟩
      rw [win,le_div_iff₀ pos] at v
      have w : 3 * (F.ncard : ℚ) ≤ 4 * (T x y).card := by linarith only [v]
      exact_mod_cast w
    · refine .inr ⟨ha,hb,?_⟩
      rw [win,le_div_iff₀ pos] at v
      have w : 2 * (F.ncard : ℚ) ≤ 3 * (T x y).card := by linarith only [v]
      exact_mod_cast w
  have g := bias_ranks44 x y a b (T x y) (T y x) (ht x y) (ht y x)
    (by rw [size]; exact order_family_positive F full) bias
  have sums (u v : P) : (∑ f ∈ S, ((f v - f u : ℕ) : ℚ)) =
      (∑ f ∈ T u v, ((f v - f u : ℕ) : ℚ)) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro f fs ft
    have le : f v ≤ f u := le_of_not_gt (fun h => ft (Finset.mem_filter.mpr ⟨fs,h⟩))
    simp [Nat.sub_eq_zero_of_le le]
  unfold directedGap43
  rw [sums y x,sums x y,← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ pos.le
  exact_mod_cast g

theorem two_thirds44 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {x y : P} (win : 2/3 ≤ prob F (fun f => f x < f y)) :
    129 * directedGap43 F full y x ≤ 100 * directedGap43 F full x y := by
  simpa using directed_ratio44 F full x y 129 100 (.inr ⟨rfl,rfl,win⟩)

end

end MinimumFrontier

namespace MinimumFrontier

open ExactOrderRank

variable {P : Type} [PartialOrder P] [Finite P]

theorem reverse_next44 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (no : ¬HasBalance F) {x y : P} (step : Next41 F x y) :
    Next41 {g : Pᵒᵈ →o ℕ | Set.range g = Set.Icc 1 (Nat.card Pᵒᵈ)}
      (OrderDual.toDual y) (OrderDual.toDual x) := by
  refine ⟨(reverse_ahead44 F full x y).mpr step.1, ?_⟩
  intro z hz
  let t := OrderDual.ofDual z
  have ty := (reverse_ahead44 F full t y).mp hz
  by_cases e : t = x
  · exact .inl e
  right
  apply (reverse_ahead44 F full t x).mpr
  apply (ahead_total F full no e).resolve_right
  intro xt
  rcases step.2 t xt with eq|yt
  · exact ahead_irrefl F y (eq ▸ ty)
  exact (score_lt42 F full no ty).asymm (score_lt42 F full no yt)

theorem crossing_right44 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (no : ¬HasBalance F) {x y : P} (step : Next41 F x y) (xy : ¬x ≤ y) (yx : ¬y ≤ x)
    (up : ((earlierCount42 F x : ℚ)+1)*F.ncard ≤ rankMass42 F full x) :
    ∃ t, Ahead F y t ∧ ¬t ≤ y ∧ ¬y ≤ t := by
  let G := {g : Pᵒᵈ →o ℕ | Set.range g = Set.Icc 1 (Nat.card Pᵒᵈ)}
  have gf : ∀ g, g ∈ G ↔ Set.range g = Set.Icc 1 (Nat.card Pᵒᵈ) := fun _ => Iff.rfl
  let X := OrderDual.toDual x
  have cnt : (earlierCount42 F x : ℚ) + earlierCount42 G X + 1 = Nat.card P := by
    exact_mod_cast reverse_earlier44 F full no x
  have size : G.ncard = F.ncard := reverse_size44 F full
  have down : rankMass42 G gf X ≤ ((earlierCount42 G X : ℚ)+1)*G.ncard := by
    rw [size]
    have mass : rankMass42 F full x + rankMass42 G gf X =
        ((Nat.card P : ℚ)+1)*F.ncard := reverse_mass44 F full x
    rw [← cnt] at mass
    linarith only [up,mass]
  obtain ⟨v,hv,vy,yv⟩ := crossing_left44 G gf (fun h => no (dual_balance F full h))
    (reverse_next44 F full no step) xy yx down
  exact ⟨OrderDual.ofDual v,(reverse_ahead44 F full y _).mp hv,yv,vy⟩

end MinimumFrontier

namespace MinimumFrontier

open ExactOrderRank

variable {P : Type} [PartialOrder P] [Finite P]

private theorem shiftEvent44 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (U V : (P →o ℕ) → Prop) (i j : (P →o ℕ) → ℕ)
    (ready : ∀ f ∈ F, U f → ∃ a b, f a = i f ∧ f b = i f + 1 ∧ ¬ a ≤ b)
    (finish : ∀ f ∈ F, U f → ∀ g ∈ F,
      (∀ p, g p = slide36 (i f) (i f + 1) (f p)) → j g = i f ∧ V g) :
    prob F U ≤ prob F V := by
  let A := {f ∈ F | U f}
  let B := {f ∈ F | V f}
  have build (u : A) : ∃ v : B, j v.val = i u.val ∧
      ∀ p, v.val p = slide36 (i u.val) (i u.val + 1) (u.val p) := by
    let f := u.val
    have hf : f ∈ F := u.property.1
    have hu : U f := u.property.2
    obtain ⟨a,b,ha,hb,off⟩ := ready f hf hu
    have top := (in_bounds ((full f).mp hf) b).2
    have safe (p : P) (ap : a < p) : i f + 1 < f p := by
      have ne : f b ≠ f p := fun e => off (ap.le.trans (range_injective ((full f).mp hf) e).ge)
      have lt := lt_of_le_of_ne (f.monotone ap.le)
        (fun e => ap.ne (range_injective ((full f).mp hf) e))
      omega
    obtain ⟨g,hg,move⟩ := push37 F full f hf a (i f + 1) (by omega) (by omega) safe
    rw [ha] at move
    obtain ⟨key,ok⟩ := finish f hf hu g hg move
    exact ⟨⟨g,hg,ok⟩,key,move⟩
  choose g hg using build
  have inj : Function.Injective g := by
    intro u v eq
    have e : i u.val = i v.val := by rw [← (hg u).1, eq, (hg v).1]
    apply Subtype.ext
    ext t
    apply unslide36 (Nat.lt_succ_self (i u.val))
    rw [← (hg u).2 t, eq, (hg v).2 t, e]
  let _ : Finite B := ((family_finite F full).subset
    (show B ⊆ F from fun _ h => h.1)).to_subtype
  have cmp := Nat.card_le_card_of_injective g inj
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at cmp
  unfold prob
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr cmp) (by positivity)

set_option maxHeartbeats 1500000 in
theorem gap_three44 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {x y : P} (xy : ¬ x ≤ y) :
    prob F (fun f => f y = f x + 3) ≤ 2 * prob F (fun f => f y = f x + 2) := by
  classical
  let G := fun f : P →o ℕ => f y = f x + 3
  let H := fun f : P →o ℕ => f y = f x + 2
  let L := fun f : P →o ℕ => ∃ p, f p = f x + 1 ∧ x ≤ p
  let R := fun f : P →o ℕ => ∃ p, f p = f x + 2 ∧ p ≤ y
  let A := fun f => G f ∧ ¬ L f
  let B := fun f => G f ∧ ¬ R f
  let hard := fun f => G f ∧ L f ∧ R f
  let easy := fun f => G f ∧ ¬ L f ∧ ¬ R f
  let onlyRight := fun f => G f ∧ L f ∧ ¬ R f
  have a : prob F A ≤ prob F H := by
    apply shiftEvent44 F full A H (fun f => f x) (fun g => g x - 1)
    · intro f hf h
      have e : f y = f x + 3 := h.1
      have r := (full f).mp hf
      have top := (in_bounds r y).2
      have mem : f x + 1 ∈ Set.range f := by rw [r]; exact ⟨by omega, by omega⟩
      obtain ⟨p,hp⟩ := mem
      exact ⟨x,p,rfl,hp,fun xp => h.2 ⟨p,hp,xp⟩⟩
    intro f _ h g _ move
    have e : f y = f x + 3 := h.1
    change g x - 1 = f x ∧ g y = g x + 2
    rw [move x,move y]
    unfold slide36
    split_ifs <;> omega
  have b : prob F B ≤ prob F H := by
    apply shiftEvent44 F full B H (fun f => f x + 2) (fun g => g x + 2)
    · intro f hf h
      have e : f y = f x + 3 := h.1
      have r := (full f).mp hf
      have top := (in_bounds r y).2
      have mem : f x + 2 ∈ Set.range f := by rw [r]; exact ⟨by omega, by omega⟩
      obtain ⟨p,hp⟩ := mem
      exact ⟨p,y,hp,e,fun py => h.2 ⟨p,hp,py⟩⟩
    intro f _ h g _ move
    have e : f y = f x + 3 := h.1
    change g x + 2 = f x + 2 ∧ g y = g x + 2
    rw [move x,move y]
    unfold slide36
    split_ifs <;> omega
  have c : prob F hard ≤ prob F easy := by
    apply shiftEvent44 F full hard easy (fun f => f x + 1) (fun g => g x + 1)
    · rintro f _ ⟨_,⟨p,hp,xp⟩,⟨q,hq,qy⟩⟩
      exact ⟨p,q,hp,hq,fun pq => xy (xp.trans (pq.trans qy))⟩
    rintro f _ ⟨e,⟨p,hp,xp⟩,⟨q,hq,qy⟩⟩ g hg move
    change f y = f x + 3 at e
    have gx : g x = f x := by rw [move]; unfold slide36; split_ifs <;> omega
    have gy : g y = f y := by rw [move]; unfold slide36; split_ifs <;> omega
    have gp : g p = f x + 2 := by rw [move]; unfold slide36; split_ifs; omega
    have gq : g q = f x + 1 := by rw [move]; unfold slide36; split_ifs <;> omega
    have inj := range_injective ((full g).mp hg)
    change g x + 1 = f x + 1 ∧ (g y = g x + 3 ∧ ¬ L g ∧ ¬ R g)
    refine ⟨by omega, by omega, ?_, ?_⟩
    · rintro ⟨s,hs,xs⟩
      have sq : s = q := inj (by omega)
      exact xy (xs.trans (sq.le.trans qy))
    · rintro ⟨s,hs,sy⟩
      have ps : p = s := inj (by omega)
      exact xy (xp.trans (ps.le.trans sy))
  have splitR : prob F easy + prob F onlyRight = prob F B := by
    apply prob_add F full
    · intro f _ h k
      exact h.2.1 k.2.1
    intro f _
    by_cases h : L f <;> simp [easy, onlyRight, B, h]
  have splitL : prob F hard + prob F onlyRight = prob F (fun f => G f ∧ L f) := by
    apply prob_add F full
    · intro f _ h k
      exact k.2.2 h.2.2
    intro f _
    by_cases h : R f <;> simp [hard, onlyRight, h]
  have total : prob F A + prob F (fun f => G f ∧ L f) = prob F G := by
    apply prob_add F full
    · intro f _ h k
      exact h.2 k.2
    intro f _
    by_cases h : L f <;> simp [A,h]
  change prob F G ≤ 2 * prob F H
  linarith only [a,b,c,splitR,splitL,total]

private theorem fourTails44 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P)) (x y : P) :
    4 * prob F (fun f => f x < f y) ≤ directedGap43 F full x y +
      3 * prob F (fun f => f y = f x+1) + 2 * prob F (fun f => f y = f x+2) +
      prob F (fun f => f y = f x+3) := by
  let S := (family_finite F full).toFinset
  have le : ∀ f ∈ S, 4 * (if f x < f y then (1 : ℚ) else 0) ≤
      ((f y - f x : ℕ) : ℚ) + 3 * (if f y = f x+1 then (1 : ℚ) else 0) +
      2 * (if f y = f x+2 then (1 : ℚ) else 0) +
      (if f y = f x+3 then (1 : ℚ) else 0) := by
    intro f _
    by_cases h : f x < f y
    · rw [if_pos h]
      by_cases a : f y = f x+1
      · rw [if_pos a,if_neg (show f y ≠ f x+2 by omega),
          if_neg (show f y ≠ f x+3 by omega),show f y - f x = 1 by omega]
        norm_num
      rw [if_neg a]
      by_cases b : f y = f x+2
      · rw [if_pos b,if_neg (show f y ≠ f x+3 by omega),show f y - f x = 2 by omega]
        norm_num
      rw [if_neg b]
      by_cases c : f y = f x+3
      · rw [if_pos c,show f y - f x = 3 by omega]
        norm_num
      rw [if_neg c]
      have p : (4 : ℚ) ≤ ((f y - f x : ℕ) : ℚ) := by
        exact_mod_cast (show 4 ≤ f y - f x by omega)
      linarith only [p]
    rw [if_neg h,if_neg (show f y ≠ f x+1 by omega),if_neg (show f y ≠ f x+2 by omega),
      if_neg (show f y ≠ f x+3 by omega)]
    simp
  have total := Finset.sum_le_sum le
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at total
  rw [← hit_eq43 F full (fun f => f x < f y),← hit_eq43 F full (fun f => f y = f x+1),
    ← hit_eq43 F full (fun f => f y = f x+2),← hit_eq43 F full (fun f => f y = f x+3),
    directedGap43,← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,
    ← add_div,← add_div,← add_div]
  exact div_le_div_of_nonneg_right total (by positivity)

private theorem pressure44 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {x y : P} (xy : ¬ x ≤ y) (yx : ¬ y ≤ x) :
    4 * prob F (fun f => f x < f y) ≤ directedGap43 F full x y +
      11 * prob F (fun f => f x = f y+1) := by
  have p : 0 ≤ prob F (fun f => f x = f y+2) := by unfold prob; positivity
  linarith only [fourTails44 F full x y,gap_three44 F full xy,
    gap_bound42 F full xy yx,adj_eq42 F full xy yx,p]

end MinimumFrontier

namespace MinimumFrontier

open ExactOrderRank

variable {P : Type} [PartialOrder P] [Finite P]

set_option maxHeartbeats 1600000 in
theorem bounds_swaps44 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {x y : P} (xy : ¬ x ≤ y) :
    prob F (fun f => f y = f x+2) ≤ prob F (fun f => f y = f x+1) +
      prob F (fun f => f y = f x+3) := by
  classical
  let G := fun f : P →o ℕ => f y = f x + 2
  let H := fun f : P →o ℕ => f y = f x + 1
  let J := fun f : P →o ℕ => f y = f x + 3
  let L := fun f : P →o ℕ => ∃ p, f p = f x + 1 ∧ ¬ x ≤ p
  let M := fun f : P →o ℕ => ∃ p, f p + 1 = f x ∧ ¬ p ≤ x
  let A := fun f => G f ∧ L f
  let B := fun f => G f ∧ ¬ L f ∧ ¬ M f
  let C := fun f => G f ∧ ¬ L f ∧ M f
  let U := fun f => H f ∧ M f
  let V := fun f => H f ∧ ¬ M f
  have a : prob F A ≤ prob F U := by
    apply shiftEvent44 F full A U (fun f => f x) (fun g => g x - 1)
    · rintro f _ ⟨_,p,hp,np⟩
      exact ⟨x,p,rfl,hp,np⟩
    rintro f _ ⟨e,p,hp,_⟩ g _ move
    change f y = f x + 2 at e
    have gx : g x = f x + 1 := by rw [move]; unfold slide36; split_ifs <;> omega
    have gy : g y = f y := by rw [move]; unfold slide36; split_ifs <;> omega
    have gp : g p = f x := by rw [move]; unfold slide36; split_ifs <;> omega
    change g x - 1 = f x ∧ (g y = g x + 1 ∧ M g)
    refine ⟨by omega, by omega, p, by omega, ?_⟩
    intro px
    have := f.monotone px
    omega
  have b : prob F B ≤ prob F V := by
    apply shiftEvent44 F full B V (fun f => f x + 1) (fun g => g x + 1)
    · rintro f hf ⟨e,nl,_⟩
      change f y = f x + 2 at e
      have r := (full f).mp hf
      have top := (in_bounds r y).2
      have mem : f x + 1 ∈ Set.range f := by rw [r]; exact ⟨by omega, by omega⟩
      obtain ⟨p,hp⟩ := mem
      have xp : x ≤ p := by
        by_contra h
        exact nl ⟨p,hp,h⟩
      exact ⟨p,y,hp,e,fun py => xy (xp.trans py)⟩
    rintro f _ ⟨e,_,nm⟩ g _ move
    change f y = f x + 2 at e
    have gx : g x = f x := by rw [move]; unfold slide36; split_ifs <;> omega
    have gy : g y = f x + 1 := by rw [move]; unfold slide36; split_ifs <;> omega
    change g x + 1 = f x + 1 ∧ (g y = g x + 1 ∧ ¬ M g)
    refine ⟨by omega, by omega, ?_⟩
    rintro ⟨p,hp,np⟩
    apply nm
    refine ⟨p,?_,np⟩
    rw [move] at hp
    unfold slide36 at hp
    split_ifs at hp <;> omega
  have c : prob F C ≤ prob F J := by
    apply shiftEvent44 F full C J (fun f => f x - 1) (fun g => g x)
    · rintro f _ ⟨_,_,p,hp,np⟩
      exact ⟨p,x,by omega,by omega,np⟩
    rintro f _ ⟨e,_,p,hp,_⟩ g _ move
    change f y = f x + 2 at e
    change g x = f x - 1 ∧ g y = g x + 3
    rw [move x,move y]
    unfold slide36
    split_ifs <;> omega
  have bc : prob F B + prob F C = prob F (fun f => G f ∧ ¬ L f) := by
    apply prob_add F full
    · intro f _ h k
      exact h.2.2 k.2.2
    intro f _
    by_cases h : M f <;> simp [B,C,h]
  have abc : prob F A + prob F (fun f => G f ∧ ¬ L f) = prob F G := by
    apply prob_add F full
    · intro f _ h k
      exact k.2 h.2
    intro f _
    by_cases h : L f <;> simp [A,h]
  have uv : prob F U + prob F V = prob F H := by
    apply prob_add F full
    · intro f _ h k
      exact k.2 h.2
    intro f _
    by_cases h : M f <;> simp [U,V,h]
  change prob F G ≤ prob F H + prob F J
  linarith only [a,b,c,bc,abc,uv]

end MinimumFrontier

namespace MinimumFrontier

variable {P : Type} [PartialOrder P] [Finite P]

theorem new_pressure44 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {x y : P} (xy : ¬ x ≤ y) (yx : ¬ y ≤ x)
    (swaps : prob F (fun f => f y = f x+2) ≤
      prob F (fun f => f y = f x+1) + prob F (fun f => f y = f x+3)) :
    5 * prob F (fun f => f x < f y) ≤
      2 * directedGap43 F full x y + 4 * prob F (fun f => f x = f y+1) := by
  have odd : prob F (fun f => f y = f x+1) + prob F (fun f => f y = f x+3) =
      prob F (fun f => f y = f x+1 ∨ f y = f x+3) := by
    apply prob_add F full
    · intro f _ h k
      omega
    exact fun _ _ => Iff.rfl
  have cap : prob F (fun f => f y = f x+1 ∨ f y = f x+3) +
      prob F (fun f => f y = f x+2) ≤ prob F (fun f => f x < f y) := by
    apply prob_join F full
    · intro f _ h k
      rcases h with h|h <;> omega
    · intro f _ h
      rcases h with (h|h)|h <;> omega
  have half : 2 * prob F (fun f => f y = f x+2) ≤ prob F (fun f => f x < f y) := by
    linarith only [swaps,odd,cap]
  linarith only [half,three_tails43 F full x y,adj_eq42 F full xy yx]

end MinimumFrontier

namespace MinimumFrontier

open ExactOrderRank

variable {P : Type} [PartialOrder P] [Finite P]

theorem rank_by_priority45 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (w : P → ℕ) (hw : Monotone w) :
    ∃ f ∈ F, ∀ a b : P, w a < w b → f a < f b := by
  classical
  let _ := Fintype.ofFinite P
  obtain ⟨g,hg⟩ := (Set.ncard_pos (family_finite F full)).mp (order_family_positive F full)
  have m := (full g).mp hg
  let N := Nat.card P
  let v (t : P) := w t * N + g t
  have lt {a b : P} (h : w a < w b) : v a < v b := by
    have h1 : (w a+1)*N ≤ w b*N := Nat.mul_le_mul_right N h
    rw [Nat.add_mul,one_mul] at h1
    have h2 : g a ≤ N := (in_bounds m a).2
    have h3 := (in_bounds m b).1
    unfold v
    omega
  have inj : Function.Injective v := by
    intro a b e
    rcases lt_trichotomy (w a) (w b) with h|h|h
    · exact ((lt h).ne e).elim
    · unfold v at e
      rw [h] at e
      exact range_injective m (Nat.add_left_cancel e)
    · exact ((lt h).ne e.symm).elim
  let D (t : P) := {s : P | v s ≤ v t}
  have sub {a b : P} (h : v a < v b) : D a ⊂ D b :=
    ⟨fun _ hs => le_trans hs h.le, fun k => h.not_ge (k (show v b ≤ v b from le_rfl))⟩
  let f : P →o ℕ := ⟨fun t => (D t).ncard, by
    intro a b h
    have h' : v a ≤ v b := Nat.add_le_add (Nat.mul_le_mul_right _ (hw h)) (g.monotone h)
    exact Set.ncard_le_ncard (show D a ⊆ D b from fun _ hs => le_trans hs h')⟩
  have strict {a b : P} (h : v a < v b) : f a < f b := Set.ncard_lt_ncard (sub h)
  have fi : Function.Injective f := by
    intro a b e
    apply inj
    rcases lt_trichotomy (v a) (v b) with h|h|h
    · exact ((strict h).ne e).elim
    · exact h
    · exact ((strict h).ne e.symm).elim
  refine ⟨f,(full f).mpr ?_,fun _ _ h => strict (lt h)⟩
  refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.finite_Icc _ _)
  · rintro _ ⟨t,rfl⟩
    exact ⟨(Set.ncard_pos (D t).toFinite).mpr ⟨t,show v t ≤ v t from le_rfl⟩,Set.ncard_le_card (D t)⟩
  rw [Set.ncard_range_of_injective fi,← m,Set.ncard_range_of_injective (range_injective m)]

end MinimumFrontier

namespace MinimumFrontier

open ExactOrderRank

variable {P : Type} [PartialOrder P] [Finite P]

theorem first_step46 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (no : ¬HasBalance F) (nt : ¬Std.Total (α := P) (· ≤ ·)) :
    ∃ x y, Next41 F x y ∧ Preferred F x y ∧
      (∀ z, Ahead F z x → z < x) ∧
      (∀ a b, Next41 F a b → ¬a ≤ b → earlierCount42 F x ≤ earlierCount42 F a) := by
  classical
  let _ := Fintype.ofFinite P
  obtain ⟨a,b,step,_,_,short⟩ := crossing_step43 F full no nt
  have ab : ¬a ≤ b := by
    intro le
    have ne : a ≠ b := by rintro rfl; exact ahead_irrefl F a step.1
    exact short.not_ge (comparable_rank42 F full (lt_of_le_of_ne le ne))
  let S := Finset.univ.filter (fun t : P => ∃ u, Ahead F u t ∧ ¬u ≤ t)
  obtain ⟨y,hy,first⟩ := Finset.exists_min_image S (earlierCount42 F)
    ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,step.1,ab⟩⟩
  obtain ⟨w,wy,avoid⟩ := (Finset.mem_filter.mp hy).2
  let T := Finset.univ.filter (fun t : P => Ahead F t y)
  obtain ⟨x,hx,last⟩ := Finset.exists_max_image T (earlierCount42 F)
    ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,wy⟩⟩
  have xy : Ahead F x y := (Finset.mem_filter.mp hx).2
  have prior (z : P) (zy : Ahead F z y) (zx : z ≠ x) : Ahead F z x :=
    (ahead_total F full no zx).resolve_right (fun xz =>
      (score_lt42 F full no xz).not_ge (last z (Finset.mem_filter.mpr ⟨Finset.mem_univ _,zy⟩)))
  have next : Next41 F x y := by
    refine ⟨xy,fun z xz => ?_⟩
    by_cases e : z = y
    · exact .inl e
    exact .inr ((ahead_total F full no e).resolve_left fun zy =>
      (score_lt42 F full no xz).not_ge (last z (Finset.mem_filter.mpr ⟨Finset.mem_univ _,zy⟩)))
  have below (z : P) (zx : Ahead F z x) : z < x := by
    have ne : z ≠ x := fun e => ahead_irrefl F x (e ▸ zx)
    refine lt_of_le_of_ne ?_ ne
    by_contra bad
    exact (score_lt42 F full no xy).not_ge
      (first x (Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,zx,bad⟩))
  have nxy : ¬x ≤ y := by
    intro le
    by_cases e : w = x
    · exact avoid (e.le.trans le)
    exact avoid ((below w (prior w wy e)).le.trans le)
  have nyx : ¬y ≤ x := fun le => ahead_irrefl F y (local_prior39 F full no xy le)
  have pref : Preferred F x y := by
    refine ⟨nxy,nyx,?_,xy⟩
    intro z zy
    exact below z (prior z (ahead_strict F full zy) (fun e => nxy (e.ge.trans zy.le)))
  refine ⟨x,y,next,pref,below,?_⟩
  intro u v uv inc
  have bound := first v (Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,uv.1,inc⟩)
  rw [score_next42 F full no next,score_next42 F full no uv] at bound
  exact Nat.le_of_succ_le_succ bound

end MinimumFrontier

namespace MinimumFrontier

open ExactOrderRank

variable {P : Type} [PartialOrder P] [Finite P]

private theorem before_of_score46 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (no : ¬HasBalance F) {x y : P}
    (h : earlierCount42 F x < earlierCount42 F y) : Ahead F x y :=
  (ahead_total F full no (show x ≠ y from fun e => h.ne (congrArg _ e))).resolve_right
    (fun g => h.asymm (score_lt42 F full no g))

private theorem eq_of_score46 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (no : ¬HasBalance F) {x y : P}
    (h : earlierCount42 F x = earlierCount42 F y) : x = y := by
  by_contra ne
  rcases ahead_total F full no ne with g|g
  · exact (score_lt42 F full no g).ne h
  · exact (score_lt42 F full no g).ne h.symm

end MinimumFrontier

namespace MinimumFrontier

open ExactOrderRank

variable {P : Type} [PartialOrder P] [Finite P]

private theorem dual_cap46 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (no : ¬HasBalance F)
    {m : ℚ} (cap : ∀ a b, Next41 F a b → prob F (fun f => f b < f a) ≤ m) :
    let G := {g : Pᵒᵈ →o ℕ | Set.range g = Set.Icc 1 (Nat.card Pᵒᵈ)}
    ∀ a b, Next41 G a b → prob G (fun f => f b < f a) ≤ m := by
  intro G a b ab
  let x := OrderDual.ofDual b
  let y := OrderDual.ofDual a
  have next : Next41 F x y := by
    refine ⟨(reverse_ahead44 F full x y).mp ab.1,?_⟩
    intro z xz
    by_cases e : z = y
    · exact .inl e
    right
    apply (ahead_total F full no e).resolve_left
    intro zy
    rcases ab.2 (OrderDual.toDual z) ((reverse_ahead44 F full z y).mpr zy) with h|h
    · have eq : z = x := h
      exact ahead_irrefl F x (eq ▸ xz)
    exact (score_lt42 F full no xz).asymm (score_lt42 F full no
      ((reverse_ahead44 F full z x).mp h))
  have bound := cap x y next
  have hc : {f ∈ F | f y < f x}.ncard = {g ∈ G | g b < g a}.ncard :=
    reverse_count F full (fun f => f y < f x) (fun g => g b < g a)
      (fun f hf => (reverse_order ((full f).mp hf) x y).symm)
  have size : G.ncard = F.ncard := reverse_size44 F full
  unfold prob at bound ⊢
  rw [size,← hc]
  exact bound

end MinimumFrontier

namespace MinimumFrontier

variable {P : Type} [PartialOrder P]

def order47 (F : Set (P →o ℕ)) (w : ℕ → P) (n : ℕ) : Prop :=
  ∀ i j : ℕ, i < j → j ≤ n → Ahead F (w i) (w j)

noncomputable def q47 (F : Set (P →o ℕ)) (x y : P) :=
  prob F (fun f => f y < f x)

noncomputable def b47 (F : Set (P →o ℕ)) (x y : P) :=
  prob F (fun f => f x = f y+1)

variable [Finite P]

noncomputable def d47 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P)) (x y : P) :=
  (rankMass42 F full y - rankMass42 F full x) / F.ncard

end MinimumFrontier

namespace MinimumFrontier

private theorem route_interval47 (q a r L U : ℚ) (rp : 0 < r)
    (moment : r*a ≤ q*q) (nn : 0 ≤ L*U) (lo : L*q ≤ r) (hi : r ≤ U*q) :
    r+L*U*a ≤ (L+U)*q := by
  have sides := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)
  apply le_of_mul_le_mul_left _ rp
  linarith only [sides,mul_le_mul_of_nonneg_left moment nn]

theorem far_scalar47 (q a r s c D : ℚ) (q0 : 0 ≤ q) (cap : q ≤ c)
    (aq : a ≤ q) (a0 : 0 ≤ a) (moment : r*a ≤ q*q) (rate : 14*r ≤ s)
    (p4 : 4*(1-q) ≤ s+11*a) (bound : D ≤ 143*c) (small : D < 4-16*c) :
    D < s-r := by
  by_contra! close
  have high : r ≤ 11*c := by linarith only [close,rate,bound]
  have sum : r+11*a ≤ 12*c := by
    by_cases low : r ≤ c
    · linarith only [low,aq,cap]
    have rp : 0 < r := by linarith only [low,a0,aq,cap]
    have ub := moment.trans (mul_self_le_mul_self q0 cap)
    have iv := route_interval47 c a r 1 11 rp ub (by norm_num)
      (by linarith only [low]) high
    linarith only [iv]
  linarith only [sum,p4,cap,small,close]

end MinimumFrontier

namespace MinimumFrontier

open ExactOrderRank

variable {P : Type} [PartialOrder P] [Finite P]

private theorem reversal_gap47 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (x y : P) :
    q47 F x y - b47 F x y = prob F (fun f => f y + 1 < f x) := by
  unfold q47 b47
  apply sub_eq_iff_eq_add.mpr
  symm
  apply prob_add F full
  · intro f _ h k
    omega
  intro f _
  omega

private theorem reversal_union47 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {A B C : (P →o ℕ) → Prop} (sub : ∀ f ∈ F, A f → B f ∨ C f) :
    prob F A ≤ prob F B + prob F C := by
  classical
  have splitA : prob F (fun f => A f ∧ B f) + prob F (fun f => A f ∧ ¬ B f) =
      prob F A := by
    apply prob_add F full
    · exact fun _ _ h k => k.2 h.2
    intro f _
    by_cases b : B f <;> simp [b]
  rw [← splitA]
  exact add_le_add (prob_mono F full (fun _ _ h => h.2))
    (prob_mono F full (fun f hf h => (sub f hf h.1).resolve_left h.2))

end MinimumFrontier

namespace MinimumFrontier

open ExactOrderRank

variable {P : Type} [PartialOrder P]

theorem qrefl47 (F : Set (P →o ℕ)) (x : P) : q47 F x x = 0 := by
  simp [q47,prob]

variable [Finite P]

theorem between47 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {a b x y : P} (xy : x < y)
    (ax : a = x ∨ (a ≠ x ∧ a ≠ y ∧ a < y))
    (by' : b = y ∨ (b ≠ x ∧ b ≠ y ∧ x < b)) (diff : a ≠ b) :
    1 + q47 F a x + q47 F y b ≤ d47 F full x y := by
  let _ := Fintype.ofFinite P
  have pos : 0 < (F.ncard : ℚ) := by exact_mod_cast order_family_positive F full
  have ay : a < y := ax.elim (fun e => e.le.trans_lt xy) (fun h => h.2.2)
  have xb : x < b := by'.elim (fun e => xy.trans_le e.ge) (fun h => h.2.2)
  have each : ∀ f ∈ (family_finite F full).toFinset,
      (f x : ℚ) + 1 + (if f x < f a then (1 : ℚ) else 0) +
        (if f b < f y then (1 : ℚ) else 0) ≤ (f y : ℚ) := by
    intro f hf
    have inj := range_injective ((full f).mp ((family_finite F full).mem_toFinset.mp hf))
    have inc : ∀ {i j : P}, i < j → f i < f j := by
      intro i j h
      exact lt_of_le_of_ne (f.monotone h.le) (fun e => h.ne (inj e))
    have hxy := inc xy
    have hay := inc ay
    have hxb := inc xb
    have hab : f a ≠ f b := fun e => diff (inj e)
    have h : f x + 1 + (if f x < f a then 1 else 0) +
        (if f b < f y then 1 else 0) ≤ f y := by
      split_ifs <;> omega
    split_ifs at h ⊢ <;> exact_mod_cast h
  have total := Finset.sum_le_sum each
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_const,nsmul_eq_mul,mul_one,
    ← Set.ncard_eq_toFinset_card F (family_finite F full)] at total
  have scaled := div_le_div_of_nonneg_right total pos.le
  rw [add_div,add_div,add_div,div_self pos.ne'] at scaled
  unfold d47 q47 rankMass42
  rw [← hit_eq43 F full (fun f => f x < f a),
    ← hit_eq43 F full (fun f => f b < f y), sub_div]
  linarith only [scaled]

end MinimumFrontier

namespace MinimumFrontier

theorem run_telescope47 (n : ℕ) (w : ℕ → ℚ) (near : ℕ → Prop)
    (far : ∀ i, i < n → ¬near i → w i ≤ w (i+1))
    (runs : ∀ l r : ℕ, l < r → r ≤ n → (∀ i, l ≤ i → i < r → near i) →
      (0 < l → ¬near (l-1)) → (r < n → ¬near r) → w l ≤ w r) :
    w 0 ≤ w n := by
  classical
  have endpoint : ∀ r : ℕ, r ≤ n → (r < n → ¬near r) → w 0 ≤ w r := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro rn stop
      by_cases zero : r = 0
      · rw [zero]
      by_cases last : near (r-1)
      · have ex : ∃ l : ℕ, ∀ i, l ≤ i → i < r → near i := by
          refine ⟨r-1,?_⟩
          intro i lo hi
          exact (show r-1 = i by omega) ▸ last
        let l := Nat.find ex
        have allNear : ∀ i, l ≤ i → i < r → near i := Nat.find_spec ex
        have lower : l ≤ r-1 := by
          apply Nat.find_min' ex
          intro i lo hi
          exact (show r-1 = i by omega) ▸ last
        have lt : l < r := by omega
        have start : 0 < l → ¬near (l-1) := by
          intro pos prev
          apply Nat.find_min ex (show l-1 < l by omega)
          intro i lo hi
          by_cases e : i = l-1
          · exact e.symm ▸ prev
          exact allNear i (by omega) hi
        have le : w 0 ≤ w l := by
          by_cases z : l = 0
          · rw [z]
          have prev := start (by omega)
          have left := ih (l-1) (by omega) (by omega) (fun _ => prev)
          have right := far (l-1) (by omega) prev
          rw [show l-1+1 = l by omega] at right
          exact left.trans right
        exact le.trans (runs l r lt rn allNear start stop)
      · have left := ih (r-1) (by omega) (by omega) (fun _ => last)
        have right := far (r-1) (by omega) last
        rw [show r-1+1 = r by omega] at right
        exact left.trans right
  exact endpoint n le_rfl (fun h => (lt_irrefl _ h).elim)

theorem steps_sum47 (w : ℕ → ℚ) (v : ℚ) (l r : ℕ) (hl : l ≤ r)
    (small : ∀ i, l ≤ i → i < r → v ≤ w (i+1)-w i) :
    ((r:ℚ)-l)*v ≤ w r - w l := by
  induction r,hl using Nat.le_induction with
  | base => simp
  | succ r hr ih =>
    have left := ih (fun i li ir => small i li (Nat.lt_succ_of_lt ir))
    have right := small r hr (Nat.lt_succ_self r)
    rw [Nat.cast_succ]
    linarith only [left,right]

end MinimumFrontier

namespace MinimumFrontier

variable {P : Type} [PartialOrder P] [Finite P]

theorem list_segment47 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (no : ¬HasBalance F) {u v : P} (uv : earlierCount42 F u < earlierCount42 F v) :
    ∃ (w : ℕ → P) (n : ℕ), 0 < n ∧ w 0 = u ∧ w n = v ∧
      earlierCount42 F v = earlierCount42 F u + n ∧ order47 F w n ∧
      ∀ i, i < n → Next41 F (w i) (w (i+1)) := by
  classical
  let _ := Fintype.ofFinite P
  let n := earlierCount42 F v - earlierCount42 F u
  have stop : earlierCount42 F v = earlierCount42 F u + n := by unfold n; omega
  have hit (i : ℕ) : ∃ z : P, i ≤ n → earlierCount42 F z = earlierCount42 F u + i := by
    induction i with
    | zero => exact ⟨u, fun _ => rfl⟩
    | succ i ih =>
      by_cases hi : i+1 ≤ n
      · obtain ⟨x,hx⟩ := ih
        have ix := hx (by omega)
        let S := Finset.univ.filter (fun y : P => earlierCount42 F x < earlierCount42 F y)
        obtain ⟨y,hy,small⟩ := Finset.exists_min_image S (earlierCount42 F)
          ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩⟩
        have step : Next41 F x y := by
          refine ⟨before_of_score46 F full no (Finset.mem_filter.mp hy).2,fun z xz => ?_⟩
          have yz := small z (Finset.mem_filter.mpr ⟨Finset.mem_univ _,score_lt42 F full no xz⟩)
          rcases yz.eq_or_lt with e|h
          · exact .inl (eq_of_score46 F full no e.symm)
          · exact .inr (before_of_score46 F full no h)
        exact ⟨y,fun _ => (score_next42 F full no step).trans
          (congrArg (fun k : ℕ => k+1) ix)⟩
      · exact ⟨v,fun he => False.elim (hi he)⟩
  choose w hw using hit
  have ord : order47 F w n := by
    intro i j ij jn
    apply before_of_score46 F full no
    rw [hw i (by omega),hw j jn]
    omega
  refine ⟨w,n,by omega,eq_of_score46 F full no (hw 0 (Nat.zero_le n)),
    eq_of_score46 F full no ((hw n le_rfl).trans stop.symm),stop,ord,?_⟩
  intro i hi
  refine ⟨ord i (i+1) (by omega) hi,fun z iz => ?_⟩
  have lt := score_lt42 F full no iz
  have le : earlierCount42 F (w (i+1)) ≤ earlierCount42 F z := by
    rw [hw (i+1) hi]
    rw [hw i (by omega)] at lt
    omega
  rcases le.eq_or_lt with e|h
  · exact .inl (eq_of_score46 F full no e.symm)
  · exact .inr (before_of_score46 F full no h)

end MinimumFrontier

namespace MinimumFrontier

variable {P : Type} [PartialOrder P] [Finite P]

private theorem gap_add47 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P)) (x y z : P) :
    d47 F full x z = d47 F full x y + d47 F full y z := by
  unfold d47
  rw [← add_div]
  congr 1
  ring

private theorem not_back47 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {x y : P} (h : Ahead F x y) : ¬y ≤ x := by
  intro le
  have bad : {f ∈ F | f x < f y} = ∅ :=
    Set.eq_empty_of_forall_notMem (fun f hf => hf.2.not_ge (f.monotone le))
  have win := prob_win F full h
  rw [prob,bad,Set.ncard_empty,Nat.cast_zero,zero_div] at win
  norm_num at win

private theorem b_le_q47 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P)) (x y : P) :
    b47 F x y ≤ q47 F x y := by
  apply prob_mono F full
  intro f _ h
  omega

end MinimumFrontier

namespace FiniteOrderCorrelation

private theorem ratio_poly48 (t a b : ℕ)
    (coeff : 420*a*100001^6*(100001-t) ≤ b*sharpPhi44 100001 t)
    (m N Q B : ℕ) (T : ℕ → ℕ) (zero : T m = 0)
    (pos : 0 < N) (small : 100001*Q ≤ (100001-t)*N) (large : t*N ≤ 100001*T 0)
    (bound : T 0 ≤ N) (mono : ∀ i < m, T (i+1) ≤ T i)
    (step : ∀ i < m, (T i - T (i+1))*Q ≤ (N - T i)*B) :
    a*(Q*Q) ≤ b*(B * (∑ i ∈ Finset.range m, T i)) := by
  have initial := sharpInitial44 N Q (T 0) 100001 (100001-t) t a b
    (by norm_num) small large coeff
  have total := sharpSum44 m N Q B T zero bound mono step
  rw [Nat.mul_assoc (420*N^6) B] at total
  have scale : 0 < 420*N^6 := Nat.mul_pos (by norm_num) (pow_pos pos _)
  apply Nat.le_of_mul_le_mul_left _ scale
  calc
    _ = ((420*N^6)*(a*Q))*Q := by ring
    _ ≤ (b*sharpPhi44 N (T 0))*Q := Nat.mul_le_mul_right _ initial
    _ = b*(Q*sharpPhi44 N (T 0)) := by ring
    _ ≤ b*((420*N^6)*(B * ∑ i ∈ Finset.range m, T i)) := Nat.mul_le_mul_left _ total
    _ = _ := by ring

noncomputable section

open scoped Classical

variable {P : Type} [PartialOrder P] [Fintype P]

private theorem ratio_transfer48 (t a b : ℕ)
    (coeff : 420*a*100001^6*(100001-t) ≤ b*sharpPhi44 100001 t)
    (m : ℕ) (x y : P) (hm : 0 < m)
    (bias : t * (timeSet m ([] : List (P × P))).card ≤ 100001 * tail43 m x y 0) :
    a * (((timeSet m ([] : List (P × P))) ×ˢ (Finset.univ : Finset (Fin m))).filter
      (fun p => p.1 y < p.2 ∧ p.2 < p.1 x)).card ≤
    b * (((timeSet m ([] : List (P × P))) ×ˢ (Finset.univ : Finset (Fin m))).filter
      (fun p => p.1 x < p.2 ∧ p.2 ≤ p.1 y)).card := by
  let S := timeSet m ([] : List (P × P))
  let N := S.card
  let T := tail43 m x y
  let Q := (timeSet m [(y,x)]).card
  let B := (S.filter (fun r => r y = r x)).card
  have bp : 0 < B := by
    let r : P → Fin m := fun _ => ⟨0,hm⟩
    exact Finset.card_pos.mpr ⟨r,Finset.mem_filter.mpr
      ⟨mem_timeSet.mpr ⟨fun _ _ _ => le_rfl, by simp [Comparisons]⟩,rfl⟩⟩
  have pos : 0 < N := bp.trans_le (Finset.card_filter_le _ _)
  have zero : T m = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro r hr
    have lt := (Finset.mem_filter.mp hr).2
    have := (r y).isLt
    omega
  have bound : T 0 ≤ N := Finset.card_filter_le _ _
  have mono : ∀ i < m, T (i+1) ≤ T i := by
    intro i _
    apply Finset.card_le_card
    intro r hr
    obtain ⟨h,e⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨h, by omega⟩
  have step : ∀ i < m, (T i - T (i+1))*Q ≤ (N - T i)*B := by
    intro i _
    unfold T N S
    rw [tail_diff43,tail_compl43]
    exact shift_step43 m x y hm i
  have both : Q + T 0 ≤ N := grid_balance43 m x y
  change t*N ≤ 100001*T 0 at bias
  have small : 100001*Q ≤ (100001-t)*N := by
    rw [Nat.sub_mul]
    omega
  have hi := ratio_poly48 t a b coeff m N Q B T zero pos small bias bound mono step
  unfold T at hi
  rw [layer43] at hi
  have lo := Nat.mul_le_mul_left a (gap_grid43 m y x hm)
  have cut := lo.trans hi
  change a * (_ * B) ≤ b * (B * _) at cut
  rw [← mul_assoc a, mul_comm B _, ← mul_assoc b] at cut
  exact Nat.le_of_mul_le_mul_right cut bp

private theorem ratio_numerics48 (t N T L R K : ℕ)
    (pos : 0 < L)
    (u : 100000*N ≤ (100000*L + 1)*K) (l : R*K ≤ T)
    (h : t*L ≤ 100000*R) : t*N ≤ 100001*T := by
  rw [add_mul,one_mul,mul_assoc] at u
  have kl : K ≤ L*K := Nat.le_mul_of_pos_left K pos
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 100000 by decide)
  calc
    100000*(t*N) = t*(100000*N) := by ring
    _ ≤ t*(100001*(L*K)) := Nat.mul_le_mul_left _ (by omega)
    _ = 100001*((t*L)*K) := by ring
    _ ≤ 100001*((100000*R)*K) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)
    _ = 100000*(100001*(R*K)) := by ring
    _ ≤ 100000*(100001*T) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ l)

private theorem ratio_ranks48 (t a b : ℕ)
    (coeff : 420*a*100001^6*(100001-t) ≤ b*sharpPhi44 100001 t)
    (x y : P) (F G : Finset (P →o ℕ))
    (hF : ∀ f, f ∈ F ↔ f ∈ oneBasedOrders [(x,y)])
    (hG : ∀ f, f ∈ G ↔ f ∈ oneBasedOrders [(y,x)])
    (pos : 0 < volumeRanks P)
    (h : t*volumeRanks P ≤ 100000*F.card) :
    a * (∑ f ∈ G, (f x - f y)) ≤ b * (∑ f ∈ F, (f y - f x)) := by
  obtain ⟨M,hu⟩ := volume_approx P 100000
  obtain ⟨L,he⟩ := tie_small43 (Option P) (b+1)
  obtain ⟨J,hl⟩ := ordered_approx43 x y 1
  let m := J+M+L+Fintype.card P+1
  have hm : 0 < m := Nat.succ_pos _
  have u := (hu m (by unfold m; omega)).2
  have l := (hl m (by unfold m; omega)).1
  have e : (oneBasedOrders [(x,y)]).ncard = F.card := by
    have eq : oneBasedOrders [(x,y)] = (F : Set (P →o ℕ)) := Set.ext (fun f => (hF f).symm)
    rw [eq,Set.ncard_coe_finset]
  rw [e,← zeroth43] at l
  have bias := ratio_numerics48 t _ _ _ _ _ pos u l h
  have c := ratio_transfer48 t a b coeff m x y hm bias
  have left := marked_lower43 m y x G (fun f hf => (hG f).mp hf)
  have right := marked_upper43 m x y F hF
  have err := he m (by unfold m; omega)
  rw [Fintype.card_option] at err
  exact cancel_grid43 a b _ _ _ _ (Nat.choose_pos (by unfold m; omega)) err
    (((Nat.mul_le_mul_left a left).trans c).trans (Nat.mul_le_mul_left b right))

end

end FiniteOrderCorrelation

namespace MinimumFrontier

open ExactOrderRank FiniteOrderCorrelation

noncomputable section

open scoped Classical

variable {P : Type} [PartialOrder P] [Finite P]

private theorem ratio_gap48 (t a b : ℕ)
    (coeff : 420*a*100001^6*(100001-t) ≤ b*sharpPhi44 100001 t)
    (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {x y : P} (win : (t : ℚ)/100000 ≤ prob F (fun f => f x < f y)) :
    (a : ℚ) * directedGap43 F full y x ≤ (b : ℚ) * directedGap43 F full x y := by
  let _ := Fintype.ofFinite P
  let S := (family_finite F full).toFinset
  let T (u v : P) := S.filter (fun f => f u < f v)
  have mt (u v : P) (f : P →o ℕ) : f ∈ T u v ↔ f ∈ F ∧ f u < f v := by simp [T,S]
  have ht (u v : P) (f : P →o ℕ) : f ∈ T u v ↔ f ∈ oneBasedOrders [(u,v)] := by
    rw [mt,full,Nat.card_eq_fintype_card]
    exact (Pad43.one u v f).symm
  have size : volumeRanks P = F.ncard := by
    have eq : oneBasedOrders ([] : List (P × P)) = F := by
      ext f
      rw [full,Nat.card_eq_fintype_card]
      simp [oneBasedOrders]
    unfold volumeRanks
    rw [← oneBasedOrders_ncard,eq]
  have pos : 0 < (F.ncard : ℚ) := by exact_mod_cast order_family_positive F full
  have winEq : prob F (fun f => f x < f y) = ((T x y).card : ℚ) / F.ncard := by
    have e : {f ∈ F | f x < f y} = (T x y : Set (P →o ℕ)) := Set.ext (fun f => (mt x y f).symm)
    rw [prob,e,Set.ncard_coe_finset]
  have bias : t*volumeRanks P ≤ 100000*(T x y).card := by
    rw [size]
    rw [winEq, le_div_iff₀ pos] at win
    have w : (t : ℚ) * (F.ncard : ℚ) ≤ 100000 * (T x y).card := by linarith only [win]
    exact_mod_cast w
  have g := ratio_ranks48 t a b coeff x y (T x y) (T y x) (ht x y) (ht y x)
    (by rw [size]; exact order_family_positive F full) bias
  have sums (u v : P) : (∑ f ∈ S, ((f v - f u : ℕ) : ℚ)) =
      (∑ f ∈ T u v, ((f v - f u : ℕ) : ℚ)) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro f fs ft
    have le : f v ≤ f u := le_of_not_gt (fun h => ft (Finset.mem_filter.mpr ⟨fs,h⟩))
    simp [Nat.sub_eq_zero_of_le le]
  unfold directedGap43
  rw [sums y x,sums x y,← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ pos.le
  exact_mod_cast g

theorem fourteen_ratio_fine48 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {x y : P} (win : 91018/100000 ≤ prob F (fun f => f x < f y)) :
    14 * directedGap43 F full y x ≤ directedGap43 F full x y := by
  have h := ratio_gap48 91018 14 1 (by unfold sharpPhi44; norm_num)
    F full (x := x) (y := y) (by simpa only [Nat.cast_ofNat] using win)
  norm_num at h
  exact h

theorem fourteen_ratio48 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {x y : P} (win : 912/1000 ≤ prob F (fun f => f x < f y)) :
    14 * directedGap43 F full y x ≤ directedGap43 F full x y := by
  apply fourteen_ratio_fine48 F full
  linarith only [win]

end

end MinimumFrontier

namespace MinimumFrontier

open ExactOrderRank

variable {P : Type} [PartialOrder P] [Finite P]

noncomputable def neutral48 (F : Set (P →o ℕ)) (x y : P) : ℚ :=
  prob F (fun f => f y = f x + 2 ∧ ∃ h : P, f h = f x + 1 ∧ ¬ x ≤ h ∧ ¬ h ≤ y)

noncomputable def joint48 (F : Set (P →o ℕ)) (x y : P) : ℚ :=
  prob F (fun f => f y = f x + 3 ∧ ∃ h : P, f h + 1 = f y ∧ ¬ h ≤ y)

set_option maxHeartbeats 1800000 in
theorem neutral_swaps48 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {x y : P} (xy : ¬ x ≤ y) (_yx : ¬ y ≤ x) :
    prob F (fun f => f y = f x + 2) + neutral48 F x y ≤
      prob F (fun f => f y = f x + 1) + joint48 F x y := by
  classical
  let G := fun f : P →o ℕ => f y = f x + 2
  let H := fun f : P →o ℕ => f y = f x + 1
  let J := fun f : P →o ℕ => f y = f x + 3 ∧ ∃ h : P, f h + 1 = f y ∧ ¬ h ≤ y
  let L := fun f : P →o ℕ => ∃ p, f p = f x + 1 ∧ ¬ x ≤ p
  let R := fun f : P →o ℕ => ∃ p, f p = f x + 1 ∧ ¬ p ≤ y
  let M := fun f : P →o ℕ => ∃ p, f p + 1 = f x ∧ ¬ p ≤ x
  let A := fun f => G f ∧ L f
  let B := fun f => G f ∧ R f ∧ ¬ M f
  let C := fun f => G f ∧ R f ∧ M f
  let U := fun f => H f ∧ M f
  let V := fun f => H f ∧ ¬ M f
  have a : prob F A ≤ prob F U := by
    apply shiftEvent44 F full A U (fun f => f x) (fun g => g x - 1)
    · rintro f _ ⟨_,p,hp,np⟩
      exact ⟨x,p,rfl,hp,np⟩
    rintro f _ ⟨e,p,hp,_⟩ g _ move
    change f y = f x + 2 at e
    have gx : g x = f x + 1 := by rw [move]; unfold slide36; split_ifs <;> omega
    have gy : g y = f y := by rw [move]; unfold slide36; split_ifs <;> omega
    have gp : g p = f x := by rw [move]; unfold slide36; split_ifs <;> omega
    change g x - 1 = f x ∧ (g y = g x + 1 ∧ M g)
    refine ⟨by omega, by omega, p, by omega, ?_⟩
    intro px
    have := f.monotone px
    omega
  have b : prob F B ≤ prob F V := by
    apply shiftEvent44 F full B V (fun f => f x + 1) (fun g => g x + 1)
    · rintro f _ ⟨e,⟨p,hp,py⟩,_⟩
      exact ⟨p,y,hp,e,py⟩
    rintro f _ ⟨e,_,nm⟩ g _ move
    change f y = f x + 2 at e
    have gx : g x = f x := by rw [move]; unfold slide36; split_ifs <;> omega
    have gy : g y = f x + 1 := by rw [move]; unfold slide36; split_ifs <;> omega
    change g x + 1 = f x + 1 ∧ (g y = g x + 1 ∧ ¬ M g)
    refine ⟨by omega, by omega, ?_⟩
    rintro ⟨p,hp,np⟩
    apply nm
    refine ⟨p,?_,np⟩
    rw [move] at hp
    unfold slide36 at hp
    split_ifs at hp <;> omega
  have c : prob F C ≤ prob F J := by
    apply shiftEvent44 F full C J (fun f => f x - 1) (fun g => g x)
    · rintro f _ ⟨_,_,p,hp,np⟩
      exact ⟨p,x,by omega,by omega,np⟩
    rintro f _ ⟨e,⟨q,hq,nq⟩,p,hp,_⟩ g _ move
    change f y = f x + 2 at e
    have gx : g x = f x - 1 := by rw [move]; unfold slide36; split_ifs <;> omega
    have gy : g y = f y := by rw [move]; unfold slide36; split_ifs <;> omega
    have gq : g q = f q := by rw [move]; unfold slide36; split_ifs <;> omega
    change g x = f x - 1 ∧ (g y = g x + 3 ∧ ∃ h : P, g h + 1 = g y ∧ ¬ h ≤ y)
    exact ⟨gx,by omega,q,by omega,nq⟩
  have extra : prob F (fun f => G f ∧ ¬ L f) + neutral48 F x y ≤
      prob F (fun f => G f ∧ R f) := by
    unfold neutral48
    apply prob_join F full
    · rintro f _ ⟨_,nl⟩ ⟨_,p,hp,np,_⟩
      exact nl ⟨p,hp,np⟩
    intro f hf h
    rcases h with ⟨e,nl⟩ | ⟨e,p,hp,_,ny⟩
    · change f y = f x + 2 at e
      have r := (full f).mp hf
      have top := (in_bounds r y).2
      have mem : f x + 1 ∈ Set.range f := by rw [r]; exact ⟨by omega, by omega⟩
      obtain ⟨p,hp⟩ := mem
      have xp : x ≤ p := by
        by_contra no
        exact nl ⟨p,hp,no⟩
      exact ⟨e,p,hp,fun py => xy (xp.trans py)⟩
    · exact ⟨e,p,hp,ny⟩
  have bc : prob F B + prob F C = prob F (fun f => G f ∧ R f) := by
    apply prob_add F full
    · intro f _ h k
      exact h.2.2 k.2.2
    intro f _
    by_cases h : M f <;> simp [B,C,h]
  have abc : prob F A + prob F (fun f => G f ∧ ¬ L f) = prob F G := by
    apply prob_add F full
    · intro f _ h k
      exact k.2 h.2
    intro f _
    by_cases h : L f <;> simp [A,h]
  have uv : prob F U + prob F V = prob F H := by
    apply prob_add F full
    · intro f _ h k
      exact k.2 h.2
    intro f _
    by_cases h : M f <;> simp [U,V,h]
  change prob F G + neutral48 F x y ≤ prob F H + prob F J
  linarith only [a,b,c,extra,bc,abc,uv]

end MinimumFrontier

namespace MinimumFrontier

open ExactOrderRank

variable {P : Type} [PartialOrder P] [Finite P]

set_option maxHeartbeats 800000 in
private theorem neutral_count48 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {x y z : P} (xy : ¬ x ≤ y) (xz : ¬ x ≤ z) (yz : ¬ y ≤ z) :
    b47 F z x ≤ q47 F x y - b47 F x y + 2 * triple42 F x z y +
      prob F (fun f => f y = f x + 3) - joint48 F x y +
      prob F (fun f => f x + 4 ≤ f y) := by
  classical
  let A := fun f : P →o ℕ => f z = f x + 1
  let B := fun f : P →o ℕ => A f ∧ f y < f x
  let E := fun f : P →o ℕ => f z = f x + 1 ∧ f y = f z + 1
  let G := fun f : P →o ℕ => f y = f x + 3
  let J := fun f : P →o ℕ => f y = f x + 3 ∧ ∃ h : P, f h + 1 = f y ∧ ¬ h ≤ y
  let H := fun f : P →o ℕ => A f ∧ J f
  let C := fun f : P →o ℕ => G f ∧ ¬ J f
  let D := fun f : P →o ℕ => f x + 4 ≤ f y
  have nxy : x ≠ y := fun e => xy e.le
  have nyz : y ≠ z := fun e => yz e.le
  have earlier : prob F B ≤ q47 F x y - b47 F x y := by
    rw [reversal_gap47 F full]
    apply change_adj F full x z xz _ _ (fun _ _ h => h.1)
    rintro f _ ⟨axz,prior⟩ g _ gx _ keep
    change f z = f x + 1 at axz
    rw [keep y nxy.symm nyz,gx]
    omega
  have moved : prob F H ≤ prob F E := by
    apply shiftEvent44 F full H E (fun f => f x + 2) (fun g => g y)
    · rintro f _ ⟨_,gap,h,hh,hy⟩
      exact ⟨h,y,by omega,by omega,hy⟩
    rintro f _ ⟨axz,gap,_⟩ g _ move
    change f z = f x + 1 at axz
    have gx : g x = f x := by rw [move]; unfold slide36; split_ifs <;> omega
    have gz : g z = f z := by rw [move]; unfold slide36; split_ifs <;> omega
    have gy : g y = f x + 2 := by rw [move]; unfold slide36; split_ifs <;> omega
    exact ⟨gy,by omega,by omega⟩
  have rest : prob F C + prob F J = prob F G := by
    apply prob_add F full
    · exact fun _ _ h j => h.2 j
    intro f _
    constructor
    · intro g
      by_cases j : J f
      · exact .inr j
      exact .inl ⟨g,j⟩
    exact fun h => h.elim (fun e => e.1) (fun e => e.1)
  have cover : prob F A ≤ prob F (fun f => (B f ∨ E f) ∨ (H f ∨ C f)) + prob F D := by
    apply reversal_union47 F full
    intro f hf axz
    have inj := range_injective ((full f).mp hf)
    have ex : f x ≠ f y := fun e => nxy (inj e)
    have ez : f y ≠ f z := fun e => nyz (inj e)
    change f z = f x + 1 at axz
    by_cases prior : f y < f x
    · exact .inl (.inl (.inl ⟨axz,prior⟩))
    by_cases two : f y = f z + 1
    · exact .inl (.inl (.inr ⟨axz,two⟩))
    by_cases late : f x + 4 ≤ f y
    · exact .inr late
    by_cases j : J f
    · exact .inl (.inr (.inl ⟨axz,j⟩))
    exact .inl (.inr (.inr ⟨show f y = f x + 3 by omega,j⟩))
  have split : prob F (fun f => (B f ∨ E f) ∨ (H f ∨ C f)) ≤
      prob F (fun f => B f ∨ E f) + prob F (fun f => H f ∨ C f) :=
    reversal_union47 F full (fun _ _ h => h)
  have be : prob F (fun f => B f ∨ E f) ≤ prob F B + prob F E :=
    reversal_union47 F full (fun _ _ h => h)
  have hc : prob F (fun f => H f ∨ C f) ≤ prob F H + prob F C :=
    reversal_union47 F full (fun _ _ h => h)
  change prob F A ≤ q47 F x y - b47 F x y + 2 * prob F E + prob F G - prob F J + prob F D
  linarith only [earlier,moved,rest,cover,split,be,hc]

theorem neutral_adjacency48 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {x y z : P} (xy : ¬ x ≤ y) (yx : ¬ y ≤ x) (xz : ¬ x ≤ z)
    (zx : ¬ z ≤ x) (yz : ¬ y ≤ z) (zy : ¬ z ≤ y) :
    b47 F z x ≤ q47 F x y - b47 F x y + 2 * triple42 F x z y +
      prob F (fun f => f y = f x + 3) - joint48 F x y +
      prob F (fun f => f x + 4 ≤ f y) ∧
    triple42 F x z y ≤ neutral48 F x y ∧
    triple42 F x z y ≤ q47 F x y - b47 F x y := by
  refine ⟨neutral_count48 F full xy xz yz,?_,?_⟩
  · unfold triple42 neutral48
    apply prob_mono F full
    rintro f _ ⟨a,b⟩
    exact ⟨by omega,z,a,xz,zy⟩
  have nxy : x ≠ y := fun e => xy e.le
  have nxz : x ≠ z := fun e => xz e.le
  have nyz : y ≠ z := fun e => yz e.le
  rw [swap_left42 F full xz zx nxy.symm nyz,
    swap_right42 F full xy yx nxz.symm nyz.symm,
    swap_left42 F full zy yz nxz nxy,reversal_gap47 F full]
  unfold triple42
  apply prob_mono F full
  rintro f _ ⟨a,b⟩
  omega

end MinimumFrontier

namespace MinimumFrontier

open ExactOrderRank

variable {P : Type} [PartialOrder P] [Finite P]

set_option maxHeartbeats 1000000 in
private theorem long_point48 (a : ℕ → ℕ) {n l r : ℕ}
    (wide : l+2 ≤ r) (rn : r ≤ n)
    (inj : ∀ i j : ℕ, i < j → j ≤ n → a i ≠ a j)
    (left : ∀ i, l+2 ≤ i → i ≤ r → a l < a i)
    (right : ∀ i, l ≤ i → i+2 ≤ r → a i < a r)
    (pre : 0 < l → a (l-1) < a r) (post : r < n → a l < a (r+1)) :
    (r : ℚ) + a l +
        (if 0 < l ∧ a l < a (l-1) then (1 : ℚ) else 0) +
        (if r < n ∧ a (r+1) < a r then (1 : ℚ) else 0) ≤
      (l : ℚ) + a r + (if a (l+1) < a l then (1 : ℚ) else 0) +
        (if a r < a (r-1) then (1 : ℚ) else 0) := by
  let ok (i : ℕ) := i ≤ n ∧ a l < a i ∧ a i < a r
  have lr := left r wide le_rfl
  have count (S : Finset ℕ) : (S.filter ok).card + a l + 1 ≤ a r := by
    have bound : (S.filter ok).card ≤ (Finset.Ico (a l+1) (a r)).card := by
      refine Finset.card_le_card_of_injOn a ?_ ?_
      · intro i hi
        have h : ok i := (Finset.mem_filter.mp hi).2
        exact Finset.mem_Ico.mpr ⟨h.2.1,h.2.2⟩
      · intro i hi j hj e
        have bi : ok i := (Finset.mem_filter.mp hi).2
        have bj : ok j := (Finset.mem_filter.mp hj).2
        rcases lt_trichotomy i j with h|h|h
        · exact (inj i j h bj.1 e).elim
        · exact h
        exact (inj j i h bi.1 e.symm).elim
    rw [Nat.card_Ico] at bound
    omega
  let M := Finset.Ico (l+2) (r-1)
  have mid : (M.filter ok).card = r-l-3 := by
    have same : M.filter ok = M := by
      ext i
      rw [Finset.mem_filter]
      refine ⟨fun h => h.1,fun hi => ⟨hi,?_⟩⟩
      obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hi
      exact ⟨by omega,left i lo (by omega),right i (by omega) (by omega)⟩
    rw [same]
    unfold M
    rw [Nat.card_Ico]
    omega
  have more (i : ℕ) (S : Finset ℕ) (fresh : i ∉ S) :
      ((insert i S).filter ok).card = (S.filter ok).card + if ok i then 1 else 0 := by
    have h : i ∉ S.filter ok := fun mem => fresh (Finset.mem_filter.mp mem).1
    by_cases yes : ok i <;> simp [Finset.filter_insert,yes,h]
  let A := insert (l+1) M
  let B := insert (r-1) A
  let C := insert (l-1) B
  have addA := more (l+1) M (by simp [M])
  have addC := more (l-1) B (by simp [B,A,M]; omega)
  have addD := more (r+1) C (by simp [C,B,A,M]; omega)
  have total := count (insert (r+1) C)
  change (A.filter ok).card = _ at addA
  change (C.filter ok).card = _ at addC
  rw [addD,addC] at total
  have inside : r = l + (B.filter ok).card + 1 +
      (if a (l+1) < a l then 1 else 0) + (if a r < a (r-1) then 1 else 0) := by
    have nl := inj l (l+1) (by omega) (by omega)
    have nr := inj (r-1) r (by omega) rn
    by_cases eq : l+2 = r
    · have same : r-1 = l+1 := by omega
      have ba : B = A := by simp [B,same,A]
      rw [ba,addA,mid,same]
      rw [same] at nr
      unfold ok
      split_ifs <;> omega
    have addB := more (r-1) A (by simp [A,M]; omega)
    change (B.filter ok).card = _ at addB
    rw [addB,addA,mid]
    have insideL : (if ok (l+1) then 1 else 0) + (if a (l+1) < a l then 1 else 0) = 1 := by
      have lt := right (l+1) (by omega) (by omega)
      unfold ok
      split_ifs <;> omega
    have insideR : (if ok (r-1) then 1 else 0) + (if a r < a (r-1) then 1 else 0) = 1 := by
      have lt := left (r-1) (by omega) (by omega)
      unfold ok
      split_ifs <;> omega
    omega
  have outsideL :
      (if 0 < l ∧ a l < a (l-1) then 1 else 0) ≤
        (if ok (l-1) then 1 else 0) := by
    by_cases h : 0 < l
    · have lt := pre h
      unfold ok
      split_ifs <;> omega
    simp [h]
  have outsideR :
      (if r < n ∧ a (r+1) < a r then 1 else 0) ≤
        (if ok (r+1) then 1 else 0) := by
    by_cases h : r < n
    · have lt := post h
      unfold ok
      split_ifs <;> omega
    simp [h]
  have natBound : r + a l +
        (if 0 < l ∧ a l < a (l-1) then 1 else 0) +
        (if r < n ∧ a (r+1) < a r then 1 else 0) ≤
      l + a r + (if a (l+1) < a l then 1 else 0) +
        (if a r < a (r-1) then 1 else 0) := by
    omega
  have cv (p : Prop) [Decidable p] :
      (if p then (1 : ℚ) else 0) = ((if p then 1 else 0 : ℕ) : ℚ) := by
    split <;> simp
  rw [cv,cv,cv,cv]
  exact_mod_cast natBound

omit [Finite P] in
private theorem long_extra48 (F : Set (P →o ℕ)) (B : Prop) [Decidable B] (x y : P) :
    (if B then q47 F x y else 0) = prob F (fun f => B ∧ f y < f x) := by
  by_cases h : B <;> simp [h,q47,prob]

theorem long48 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {w : ℕ → P} {n l r : ℕ} (ord : order47 F w n) (wide : l+2 ≤ r) (rn : r ≤ n)
    (left : ∀ i, l+2 ≤ i → i ≤ r → w l < w i)
    (right : ∀ i, l ≤ i → i+2 ≤ r → w i < w r)
    (pre : 0 < l → w (l-1) < w r) (post : r < n → w l < w (r+1)) :
    (r : ℚ) - l - q47 F (w l) (w (l+1)) - q47 F (w (r-1)) (w r) +
      (if 0 < l then q47 F (w (l-1)) (w l) else 0) +
      (if r < n then q47 F (w r) (w (r+1)) else 0) ≤
      d47 F full (w l) (w r) := by
  classical
  let _ := Fintype.ofFinite P
  let S := (family_finite F full).toFinset
  have pos : 0 < (F.ncard : ℚ) := by exact_mod_cast order_family_positive F full
  have hits (A : (P →o ℕ) → Prop) [DecidablePred A] :
      (∑ f ∈ S, if A f then (1 : ℚ) else 0) = prob F A * F.ncard := by
    rw [← hit_eq43 F full A,div_mul_cancel₀ _ pos.ne']
  have each : ∀ f ∈ S, (r : ℚ) + f (w l) +
        (if 0 < l ∧ f (w l) < f (w (l-1)) then (1 : ℚ) else 0) +
        (if r < n ∧ f (w (r+1)) < f (w r) then (1 : ℚ) else 0) ≤
      (l : ℚ) + f (w r) + (if f (w (l+1)) < f (w l) then (1 : ℚ) else 0) +
        (if f (w r) < f (w (r-1)) then (1 : ℚ) else 0) := by
    intro f hf
    have inj := range_injective ((full f).mp ((family_finite F full).mem_toFinset.mp hf))
    have strict {x y : P} (lt : x < y) : f x < f y :=
      lt_of_le_of_ne (f.monotone lt.le) (fun e => lt.ne (inj e))
    refine long_point48 (fun i => f (w i)) wide rn ?_
      (fun i lo hi => strict (left i lo hi)) (fun i lo hi => strict (right i lo hi))
      (fun h => strict (pre h)) (fun h => strict (post h))
    intro i j ij jn e
    have h := ord i j ij jn
    exact ahead_irrefl F (w j) (inj e ▸ h)
  have total := Finset.sum_le_sum each
  have size : S.card = F.ncard := (Set.ncard_eq_toFinset_card F (family_finite F full)).symm
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,size] at total
  rw [hits (fun f => 0 < l ∧ f (w l) < f (w (l-1))),
      hits (fun f => r < n ∧ f (w (r+1)) < f (w r)),
      hits (fun f => f (w (l+1)) < f (w l)),hits (fun f => f (w r) < f (w (r-1)))] at total
  rw [long_extra48 F (0 < l),long_extra48 F (r < n),q47,q47,d47,le_div_iff₀ pos]
  unfold rankMass42
  unfold S at total
  linarith only [total]

end MinimumFrontier

namespace MinimumFrontier

private theorem scalar_slope48 (q a r u : ℚ) (ap : 0 < a) (aq : a ≤ q)
    (moment : r*a ≤ q*q) (bound : q ≤ u*a) : r-q ≤ u*(q-a) := by
  apply le_of_mul_le_mul_left _ ap
  linarith only [moment,mul_le_mul_of_nonneg_right bound (sub_nonneg.mpr aq)]

end MinimumFrontier

namespace MinimumFrontier

open scoped Classical

set_option maxHeartbeats 2000000 in
private theorem segment48 (n l r : ℕ) (lr : l < r) (rn : r ≤ n)
    (m θ δ D L R : ℚ) (dpos : 0 < δ) (dθ : δ ≤ θ) (dD : 3*δ ≤ D)
    (budget : 2*δ+θ ≤ D) (e g q : ℕ → ℚ) (near cmp : ℕ → Prop)
    (inside : ∀ i, l ≤ i → i < r → near i)
    (diff : ∀ i, i < n → e (i+1) - e i = g i)
    (loss : ∀ i, i < n → -δ ≤ g i)
    (caps : ∀ i, i < n → 0 ≤ q i ∧ q i ≤ m)
    (low : ∀ i, i < n → near i → g i ≤ D)
    (up : ∀ i, i < n → near i → 0 ≤ g i → m ≤ g i + q i + θ/2)
    (down : ∀ i, i < n → near i → g i < 0 → m ≤ g i + q i + δ)
    (long : ∀ a b, a+2 ≤ b → b ≤ n → (∀ i, a ≤ i → i < b → near i) →
      g a < 0 → g (b-1) < 0 →
      (0 < a → ¬cmp (a-1) → g (a-1) ≤ D) → (b < n → ¬cmp b → g b ≤ D) →
      -q a - q (b-1) + (if 0<a then q (a-1) else 0) +
        (if b<n then q b else 0) ≤ e b - e a)
    (left : θ/2 ≤ L ∧
      ((0 < l → ¬cmp (l-1) → g (l-1) ≤ D) →
        q l ≤ L + (if 0 < l then q (l-1) else 0)) ∧
      (¬(0 < l → ¬cmp (l-1) → g (l-1) ≤ D) → D/2 ≤ L))
    (right : θ/2 ≤ R ∧
      ((r < n → ¬cmp r → g r ≤ D) → q (r-1) ≤ R + (if r < n then q r else 0)) ∧
      (¬(r < n → ¬cmp r → g r ≤ D) → D/2 ≤ R)) :
    0 ≤ e r - e l + L + R := by
  have ln := lr.trans_le rn
  have sr : r-1+1 = r := by omega
  have rr : r-1 < n := by omega
  have lastDiff : e r - e (r-1) = g (r-1) := by
    have eq := diff (r-1) rr
    rw [sr] at eq
    exact eq
  have nonneg (a b : ℕ) (ab : a ≤ b) (bn : b ≤ n)
      (h : ∀ k, a ≤ k → k < b → 0 ≤ g k) : e a ≤ e b := by
    have z := steps_sum47 e 0 a b ab (fun k ak kb => by
      rw [diff k (kb.trans_le bn)]
      exact h k ak kb)
    linarith only [z]
  let leftGapAdmissible (i : ℕ) := 0 < i → ¬cmp (i-1) → g (i-1) ≤ D
  let rightGapAdmissible (i : ℕ) := i < n → ¬cmp i → g i ≤ D
  let S := (Finset.range r).filter (fun i => l ≤ i ∧ g i < 0 ∧ leftGapAdmissible i ∧ rightGapAdmissible (i+1))
  have mem (i : ℕ) : i ∈ S ↔ i < r ∧ l ≤ i ∧ g i < 0 ∧ leftGapAdmissible i ∧ rightGapAdmissible (i+1) := by
    simp only [S,Finset.mem_filter,Finset.mem_range]
  have badL (k : ℕ) (lk : l ≤ k) (kr : k+1 < r) (miss : k ∉ S) (neg : g k < 0) :
      k = l ∧ D/2 ≤ L := by
    have bad : ¬leftGapAdmissible k := by
      intro valid
      exact miss ((mem k).mpr ⟨by omega,lk,neg,valid,
        fun _ _ => low (k+1) (by omega) (inside (k+1) (by omega) kr)⟩)
    have eq : k = l := by
      by_contra ne
      exact bad (fun _ _ => low (k-1) (by omega) (inside (k-1) (by omega) (by omega)))
    subst k
    exact ⟨rfl,left.2.2 bad⟩
  have badR (k : ℕ) (lk : l < k) (kr : k < r) (miss : k ∉ S) (neg : g k < 0) :
      k+1 = r ∧ D/2 ≤ R := by
    have bad : ¬rightGapAdmissible (k+1) := by
      intro valid
      exact miss ((mem k).mpr ⟨kr,lk.le,neg,
        fun _ _ => low (k-1) (by omega) (inside (k-1) (by omega) (by omega)),valid⟩)
    have eq : k+1 = r := by
      by_contra ne
      exact bad (fun _ _ => low (k+1) (by omega) (inside (k+1) (by omega) (by omega)))
    rw [eq] at bad
    exact ⟨eq,right.2.2 bad⟩
  have prefixCredit (i : ℕ) (li : l ≤ i) (ir : i < r)
      (none : ∀ k, l ≤ k → k < i → k ∉ S) : θ/2 ≤ e i - e l + L := by
    by_cases z : i = l
    · rw [z]
      linarith only [left.1]
    have order := nonneg (l+1) i (by omega) (by omega) (by
      intro k lk ki
      by_contra! neg
      have eq := (badL k (by omega) (by omega) (none k (by omega) ki) neg).1
      omega)
    by_cases neg : g l < 0
    · have credit := (badL l le_rfl (by omega) (none l le_rfl (by omega)) neg).2
      linarith only [budget,loss l ln,diff l ln,order,credit]
    linarith only [not_lt.mp neg,diff l ln,order,left.1]
  have suffixCredit (j : ℕ) (lj : l < j) (jr : j ≤ r)
      (none : ∀ k, j ≤ k → k < r → k ∉ S) : θ/2 ≤ e r - e j + R := by
    by_cases z : j = r
    · rw [z]
      linarith only [right.1]
    have order := nonneg j (r-1) (by omega) (by omega) (by
      intro k jk kr
      by_contra! neg
      have eq := (badR k (by omega) (by omega) (none k jk (by omega)) neg).1
      omega)
    by_cases neg : g (r-1) < 0
    · have credit := (badR (r-1) (by omega) (by omega)
        (none (r-1) (by omega) (by omega)) neg).2
      linarith only [budget,loss (r-1) rr,lastDiff,order,credit]
    linarith only [not_lt.mp neg,lastDiff,order,right.1]
  by_cases short : r = l+1
  · rw [short]
    linarith only [left.1,right.1,dθ,loss l ln,diff l ln]
  by_cases any : S.Nonempty
  · obtain ⟨a,ha,first⟩ := Finset.exists_min_image S (fun i => i) any
    obtain ⟨b,hb,last⟩ := Finset.exists_max_image S (fun i => i) any
    obtain ⟨ar,la,ga,validL,_⟩ := (mem a).mp ha
    obtain ⟨br,lb,gb,_,validR⟩ := (mem b).mp hb
    have ab : a ≤ b := first b hb
    have prev (k : ℕ) (_ : l ≤ k) (ka : k < a) : k ∉ S := fun hk => ka.not_ge (first k hk)
    have next (k : ℕ) (bk : b+1 ≤ k) (_ : k < r) : k ∉ S :=
      fun hk => (show b < k by omega).not_ge (last k hk)
    have an := ar.trans_le rn
    have bn := br.trans_le rn
    by_cases eq : a = b
    · subst b
      have pre := prefixCredit a la ar prev
      have post := suffixCredit (a+1) (by omega) (by omega) next
      linarith only [pre,post,dθ,loss a an,diff a an]
    have wl : q a ≤ e a - e l + L + (if 0<a then q (a-1) else 0) := by
      by_cases al : a = l
      · subst a
        simpa only [sub_self,zero_add] using left.2.1 validL
      rw [if_pos (show 0 < a by omega)]
      have nearPrev := inside (a-1) (by omega) (by omega)
      have pn : a-1 < n := by omega
      have de := diff (a-1) pn
      rw [show a-1+1 = a by omega] at de
      by_cases neg : g (a-1) < 0
      · obtain ⟨atL,cost⟩ := badL (a-1) (by omega) (by omega)
          (prev (a-1) (by omega) (by omega)) neg
        have el := congrArg e atL
        linarith only [(caps a an).2,down (a-1) pn nearPrev neg,dD,dpos,cost,de,el]
      have pre := prefixCredit (a-1) (by omega) (by omega)
        (fun k lk ka => prev k lk (by omega))
      linarith only [(caps a an).2,up (a-1) pn nearPrev (not_lt.mp neg),pre,de]
    have wr : q b ≤ e r - e (b+1) + R + (if b+1<n then q (b+1) else 0) := by
      by_cases z : b+1 = r
      · have rev := right.2.1 (show rightGapAdmissible r by rw [← z]; exact validR)
        rw [show r-1 = b by omega] at rev
        rw [z,sub_self,zero_add]
        exact rev
      have sn : b+1 < n := by omega
      rw [if_pos sn]
      have nearNext := inside (b+1) (by omega) (by omega)
      have de := diff (b+1) sn
      by_cases neg : g (b+1) < 0
      · obtain ⟨atR,cost⟩ := badR (b+1) (by omega) (by omega)
          (next (b+1) le_rfl (by omega)) neg
        have er := congrArg e atR
        linarith only [(caps b bn).2,down (b+1) sn nearNext neg,dD,dpos,cost,de,er]
      have post := suffixCredit (b+1+1) (by omega) (by omega)
        (fun k bk kr => next k (by omega) kr)
      linarith only [(caps b bn).2,up (b+1) sn nearNext (not_lt.mp neg),post,de]
    have core := long a (b+1) (by omega) (by omega)
      (fun i ai ib => inside i (by omega) (by omega)) ga
      (by rw [show b+1-1 = b by omega]; exact gb) validL validR
    rw [show b+1-1 = b by omega] at core
    linarith only [wl,wr,core]
  have miss (k : ℕ) : k ∉ S := fun hk => any ⟨k,hk⟩
  have pre := prefixCredit (l+1) (by omega) (by omega) (fun k _ _ => miss k)
  have post := suffixCredit (l+1) (by omega) (by omega) (fun k _ _ => miss k)
  linarith only [pre,post,dpos,dθ]

end MinimumFrontier

namespace MinimumFrontier

open ExactOrderRank

private theorem preferred_scalar48 (q a r s : ℚ)
    (q1 : q ≤ 1/3) (a0 : 0 ≤ a) (aq : a ≤ q)
    (moment : r*a ≤ q*q)
    (tails : 3*(1-q) ≤ s+3*a)
    (packing : (1-q)*(1-q)+(1-q)*a ≤ 2*a*s) :
    3-7*q ≤ s-r := by
  have ap : 0 < a := by
    by_contra! h
    have eq : a = 0 := le_antisymm h a0
    rw [eq] at packing
    have pos : 0 < 1-q := by linarith only [q1]
    linarith only [packing,mul_pos pos pos]
  by_cases near : q ≤ 3*a
  · have rev : r ≤ q+3*(q-a) := by
      apply le_of_mul_le_mul_right _ ap
      linarith only [moment,mul_nonneg (sub_nonneg.mpr aq) (sub_nonneg.mpr near)]
    linarith only [tails,rev]
  have first := mul_nonneg (show 0 ≤ 3-5*q by linarith only [q1])
    (show 0 ≤ 1-2*q by linarith only [q1])
  have second := mul_nonneg (show 0 ≤ q-3*a by linarith only [near])
    (show 0 ≤ 5-13*q by linarith only [q1])
  apply le_of_mul_le_mul_right _ ap
  linarith only [first,second,packing,moment]

variable {P : Type} [PartialOrder P] [Finite P]

theorem preferred_boundary48 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {x y : P} (pref : Preferred F x y) {m : ℚ}
    (qm : prob F (fun f => f y < f x) ≤ m) (hm : m ≤ 1/3) :
    (3-6*m)*F.ncard ≤ rankMass42 F full y - rankMass42 F full x +
      prob F (fun f => f y < f x)*F.ncard := by
  let _ := Fintype.ofFinite P
  have pos : 0 < (F.ncard : ℚ) := by exact_mod_cast order_family_positive F full
  have ne : x ≠ y := fun e => pref.1 e.le
  let q := prob F (fun f => f y < f x)
  let a := prob F (fun f => f x = f y+1)
  have pq : 1-q = prob F (fun f => f x < f y) := by
    unfold q
    linarith only [opposite43 F full ne]
  have aq : a ≤ q := by
    apply prob_mono F full
    intro f _ h
    omega
  have tails : 3*(1-q) ≤ directedGap43 F full x y + 3*a := by
    rw [pq]
    unfold a
    linarith only [three_tails43 F full x y,preferred_cap44 F full pref 2 (by decide),
      adj_eq42 F full pref.1 pref.2.1]
  have packing : (1-q)*(1-q)+(1-q)*a ≤ 2*a*directedGap43 F full x y := by
    rw [pq]
    unfold a
    rw [← adj_eq42 F full pref.1 pref.2.1]
    exact preferred_packing44 F full pref
  have gap := preferred_scalar48 q a (directedGap43 F full y x)
    (directedGap43 F full x y) (qm.trans hm) (by unfold a prob; positivity)
    aq (directed_moment43 F full ne.symm) tails packing
  rw [signed_gap43 F full x y,le_div_iff₀ pos] at gap
  unfold q at gap
  linarith only [gap,mul_le_mul_of_nonneg_right qm pos.le]

theorem gain48 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (no : ¬HasBalance F) (nt : ¬Std.Total (α := P) (· ≤ ·))
    {m : ℚ} (hi : m ≤ 1/3)
    (cap : ∀ a b, Next41 F a b → prob F (fun f => f b < f a) ≤ m)
    {x y : P} (step : Next41 F x y) (xy : ¬ x ≤ y)
    (prior : ∃ z, Ahead F z x ∧ ¬ z ≤ x ∧ ¬ x ≤ z) :
    ∃ u, 1 ≤ earlierCount42 F u ∧ earlierCount42 F u ≤ earlierCount42 F x ∧
      ((earlierCount42 F u : ℚ)+1+(2-6*m))*F.ncard ≤ rankMass42 F full u := by
  let _ := Fintype.ofFinite P
  obtain ⟨a,b,ab,pref,below,first⟩ := first_step46 F full no nt
  have ax := first x y step xy
  have ne : a ≠ x := by
    rintro rfl
    obtain ⟨z,za,ng,_⟩ := prior
    exact ng (below z za).le
  have ax' := lt_of_le_of_ne ax (fun e => ne (eq_of_score46 F full no e))
  have cnt := score_next42 F full no ab
  refine ⟨b,by omega,by omega,?_⟩
  have eq : {z | Ahead F z a} = Set.Iio a :=
    Set.ext fun z => ⟨below z,fun h => ahead_strict F full (Set.mem_Iio.mp h)⟩
  have boundary := preferred_boundary48 F full pref (cap a b ab) hi
  have pos : 0 < (F.ncard : ℚ) := by exact_mod_cast order_family_positive F full
  rw [prob,div_mul_cancel₀ _ pos.ne'] at boundary
  rw [cnt,Nat.cast_add,Nat.cast_one]
  unfold earlierCount42
  rw [eq]
  linarith only [boundary,reversal_cost44 F full pref.2.1]

theorem gain_right48 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (no : ¬HasBalance F) (nt : ¬Std.Total (α := P) (· ≤ ·))
    {m : ℚ} (hi : m ≤ 1/3)
    (cap : ∀ a b, Next41 F a b → prob F (fun f => f b < f a) ≤ m)
    {x y : P} (step : Next41 F x y) (xy : ¬ x ≤ y)
    (later : ∃ z, Ahead F y z ∧ ¬ z ≤ y ∧ ¬ y ≤ z) :
    ∃ v, earlierCount42 F y ≤ earlierCount42 F v ∧ earlierCount42 F v + 2 ≤ Nat.card P ∧
      rankMass42 F full v ≤ ((earlierCount42 F v : ℚ)+1-(2-6*m))*F.ncard := by
  let G := {g : Pᵒᵈ →o ℕ | Set.range g = Set.Icc 1 (Nat.card Pᵒᵈ)}
  have gf : ∀ g, g ∈ G ↔ Set.range g = Set.Icc 1 (Nat.card Pᵒᵈ) := fun _ => Iff.rfl
  have ng : ¬HasBalance G := fun bal => no (dual_balance F full bal)
  have ntg : ¬Std.Total (α := Pᵒᵈ) (· ≤ ·) := by
    intro t
    apply nt
    exact ⟨fun a b => t.total (OrderDual.toDual b) (OrderDual.toDual a)⟩
  obtain ⟨z,yz,zy,nyz⟩ := later
  obtain ⟨w,one,wx,up⟩ := gain48 G gf ng ntg hi (dual_cap46 F full no cap)
    (reverse_next44 F full no step) xy
    ⟨OrderDual.toDual z,(reverse_ahead44 F full y z).mpr yz,nyz,zy⟩
  let v := OrderDual.ofDual w
  have cv : earlierCount42 F v + earlierCount42 G w + 1 = Nat.card P :=
    reverse_earlier44 F full no v
  have cy : earlierCount42 F y + earlierCount42 G (OrderDual.toDual y) + 1 = Nat.card P :=
    reverse_earlier44 F full no y
  refine ⟨v,by omega,by omega,?_⟩
  have mass : rankMass42 F full v + rankMass42 G gf w = ((Nat.card P : ℚ)+1)*F.ncard :=
    reverse_mass44 F full v
  have size : G.ncard = F.ncard := reverse_size44 F full
  have c : (earlierCount42 F v : ℚ) + earlierCount42 G w + 1 = Nat.card P := by
    exact_mod_cast cv
  rw [size] at up
  rw [← c] at mass
  linarith only [mass,up]

end MinimumFrontier

namespace MinimumFrontier

open ExactOrderRank

variable {P : Type} [PartialOrder P] [Finite P]

noncomputable def xi48 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P)) (x y : P) :=
  directedGap43 F full x y - 5/2*(1-q47 F x y) + 2*b47 F x y

end MinimumFrontier

namespace MinimumFrontier

open ExactOrderRank

open scoped Classical

variable {P : Type} [PartialOrder P] [Finite P]

set_option maxHeartbeats 700000 in
theorem neutral_bounds48 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {x y z : P} (xy : ¬ x ≤ y) (yx : ¬ y ≤ x) (xz : ¬ x ≤ z) (zx : ¬ z ≤ x)
    (yz : ¬ y ≤ z) (zy : ¬ z ≤ y) :
    b47 F z x ≤ 2*(q47 F x y-b47 F x y)+2*xi48 F full x y ∧
    b47 F z x ≤ q47 F x y-b47 F x y+4*xi48 F full x y := by
  have one : prob F (fun f => f y = f x+1) + prob F (fun f => f y = f x+2) =
      prob F (fun f => f y = f x+1 ∨ f y = f x+2) := by
    apply prob_add F full
    · intro f _ h k
      omega
    exact fun _ _ => Iff.rfl
  have two : prob F (fun f => f y = f x+3) + prob F (fun f => f x+4 ≤ f y) =
      prob F (fun f => f x+3 ≤ f y) := by
    apply prob_add F full
    · intro f _ h k
      omega
    intro f _
    omega
  have all : prob F (fun f => f y = f x+1 ∨ f y = f x+2) +
      prob F (fun f => f x+3 ≤ f y) = prob F (fun f => f x < f y) := by
    apply prob_add F full
    · intro f _ h k
      omega
    intro f _
    omega
  have tail : 0 ≤ prob F (fun f => f x+4 ≤ f y) := by unfold prob; positivity
  have c : joint48 F x y ≤ prob F (fun f => f y = f x+3) :=
    prob_mono F full (fun _ _ h => h.1)
  have bound : neutral48 F x y + prob F (fun f => f y = f x+3) - joint48 F x y +
      3*prob F (fun f => f x+4 ≤ f y) ≤ 2*xi48 F full x y := by
    unfold xi48 q47 b47
    linarith only [one,two,all,neutral_swaps48 F full xy yx,
      opposite43 F full (show x ≠ y from fun h => xy h.le),
      adj_eq42 F full xy yx,fourTails44 F full x y]
  obtain ⟨count,leN,leT⟩ := neutral_adjacency48 F full xy yx xz zx yz zy
  constructor <;> linarith only [count,leN,leT,c,tail,bound]

end MinimumFrontier

namespace MinimumFrontier

open ExactOrderRank

open scoped Classical

variable {P : Type} [PartialOrder P] [Finite P]

theorem left_reversal48 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {u x y : P} {c : ℚ} (ux : u < x) (h : q47 F x y - b47 F x y < c) :
    q47 F u y < c := by
  rw [reversal_gap47 F full] at h
  apply lt_of_le_of_lt _ h
  unfold q47
  apply prob_mono F full
  intro f hf rev
  have hu : f u < f x := lt_of_le_of_ne (f.monotone ux.le)
    (fun e => ux.ne (range_injective ((full f).mp hf) e))
  omega

theorem right_reversal48 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {x y v : P} {c : ℚ} (yv : y < v) (h : q47 F x y - b47 F x y < c) :
    q47 F x v < c := by
  rw [reversal_gap47 F full] at h
  apply lt_of_le_of_lt _ h
  unfold q47
  apply prob_mono F full
  intro f hf rev
  have hv : f y < f v := lt_of_le_of_ne (f.monotone yv.le)
    (fun e => yv.ne (range_injective ((full f).mp hf) e))
  omega

private theorem force_comparison48 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {x y : P} (forward : Ahead F x y) {c D : ℚ} (cap : q47 F x y < c)
    (limit : c ≤ 88/1000) (close : d47 F full x y ≤ D)
    (range : D ≤ 143*c) (tight : D < 4-16*c) : x < y := by
  let _ := Fintype.ofFinite P
  have yx := not_back47 F full forward
  apply lt_of_le_not_ge _ yx
  by_contra xy
  have ne : x ≠ y := fun h => xy h.le
  have pq : 1 - q47 F x y = prob F (fun f => f x < f y) := by
    unfold q47
    linarith only [opposite43 F full ne]
  have win : 912/1000 ≤ prob F (fun f => f x < f y) := by linarith only [pq,cap,limit]
  have large := far_scalar47 (q47 F x y) (b47 F x y)
    (directedGap43 F full y x) (directedGap43 F full x y) c D
    (by unfold q47 prob; positivity) cap.le (b_le_q47 F full x y)
    (by unfold b47 prob; positivity) (directed_moment43 F full ne.symm)
    (fourteen_ratio48 F full win) (by rw [pq]; exact pressure44 F full xy yx)
    range tight
  rw [signed_gap43] at large
  exact large.not_ge close

end MinimumFrontier

namespace MinimumFrontier

open ExactOrderRank

open scoped Classical

variable {P : Type} [PartialOrder P] [Finite P]

omit [Finite P] in
theorem ends48 (w : ℕ → P) (l r : ℕ)
    (two : ∀ i, l ≤ i → i+2 ≤ r → w i < w (i+2))
    (a : l+3 ≤ r → w l < w (l+3))
    (b : l+3 ≤ r → w (r-3) < w r) :
    (∀ i, l+2 ≤ i → i ≤ r → w l < w i) ∧
    (∀ i, l ≤ i → i+2 ≤ r → w i < w r) := by
  constructor
  · intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro li ir
      by_cases z : i = l+2
      · rw [z]
        exact two l le_rfl (by omega)
      by_cases v : i = l+3
      · rw [v]
        exact a (by omega)
      have h := two (i-2) (by omega) (by omega)
      rw [show i-2+2 = i by omega] at h
      exact (ih (i-2) (by omega) (by omega) (by omega)).trans h
  have aux : ∀ k i : ℕ, i+k = r → l ≤ i → i+2 ≤ r → w i < w r := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro i eq li ir
      by_cases z : k = 2
      · have h := two i li ir
        rw [show i+2 = r by omega] at h
        exact h
      by_cases v : k = 3
      · have h := b (by omega)
        rw [show r-3 = i by omega] at h
        exact h
      exact (two i li ir).trans (ih (k-2) (by omega) (i+2) (by omega) (by omega) (by omega))
  exact fun i li ir => aux (r-i) i (by omega) li ir

end MinimumFrontier

namespace FiniteOrderCorrelation

noncomputable section

open scoped Classical

variable {P : Type} [PartialOrder P] [Fintype P]

def tie49 (m : ℕ) (x y : P) :=
  ((timeSet m ([] : List (P × P))).filter (fun r => r x = r y)).card

def gapTwo49 (x y : P) :=
  {f ∈ oneBasedOrders ([(x,y)] : List (P × P)) | f x + 2 = f y}

private theorem mono_choose49 (j k : ℕ) : j.choose k ≤ (j+1).choose k := by
  cases k with
  | zero => simp
  | succ n => rw [Nat.choose_succ_succ]; exact Nat.le_add_left _ _

private theorem time_lower49 (m : ℕ) (x y : P) :
    (oneBasedOrders [(y,x)]).ncard * m.choose (Fintype.card P) ≤ (timeSet (m+1) [(y,x)]).card := by
  rw [oneBasedOrders_ncard]
  have h := (timeSet_between (m+1) [(y,x)]).1
  rw [injectiveTimes_factor] at h
  exact (Nat.mul_le_mul_left _ (mono_choose49 m _)).trans h

private theorem shift_zero49 (m : ℕ) (x y : P) :
    ((timeSet (m+1) ([] : List (P × P))).filter
      (fun r => (r x).val + (0+1) = (r y).val)).card *
      (timeSet (m+1) [(y,x)]).card ≤
    ((timeSet (m+1) [(y,x)]).card + tie49 (m+1) x y) * tie49 (m+1) x y := by
  let S := timeSet (m+1) ([] : List (P × P))
  have e : S.filter (fun r => (r y).val ≤ (r x).val + 0) =
      timeSet (m+1) [(y,x)] ∪ S.filter (fun r => r x = r y) := by
    ext f
    simp only [S,Finset.mem_filter,Finset.mem_union,mem_timeSet,Comparisons,Fin.lt_def,Fin.ext_iff]
    simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq,IsEmpty.forall_iff]
    grind
  have t : S.filter (fun r => r y = r x) = S.filter (fun r => r x = r y) := by
    ext f
    simp only [Finset.mem_filter]
    exact and_congr_right (fun _ => eq_comm)
  have h := shift_step43 (m+1) x y (by omega) 0
  unfold S at e t
  rw [e,t] at h
  exact h.trans (Nat.mul_le_mul_right _ (Finset.card_union_le _ _))

private theorem grid_cancel49 (L B V U A Q C : ℕ)
    (low : L+B ≤ V) (up : U ≤ L+A) (step : V*Q ≤ (Q+U)*U) (le : C ≤ Q) :
    B*C ≤ A*C + U*U := by
  have h := (Nat.mul_le_mul_right Q low).trans step
  have k := Nat.mul_le_mul_left Q up
  by_cases d : B ≤ A
  · exact (Nat.mul_le_mul_right C d).trans (Nat.le_add_right _ _)
  have g := Nat.mul_le_mul_left (B-A) le
  rw [Nat.sub_mul,Nat.sub_mul] at g
  rw [add_mul,add_mul] at h
  rw [mul_add] at k
  rw [mul_comm Q L,mul_comm Q A] at k
  have r : B*Q ≤ A*Q+U*U := by omega
  omega

end

end FiniteOrderCorrelation

namespace MinimumFrontier

open ExactOrderRank FiniteOrderCorrelation

noncomputable section

open scoped Classical

variable {P : Type} [PartialOrder P] [Finite P]

theorem two_ratio49 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {x y : P} (win : 720/1000 ≤ prob F (fun f => f x < f y)) :
    195 * directedGap43 F full y x ≤ 100 * directedGap43 F full x y := by
  have h := ratio_gap48 72000 195 100 (by unfold sharpPhi44; norm_num)
    F full (x := x) (y := y) (by rw [Nat.cast_ofNat]; linarith only [win])
  norm_num at h
  exact h

end

end MinimumFrontier

namespace FiniteOrderCorrelation

private theorem choose_shift49 (d s W : ℕ) :
    ∃ M : ℕ, ∀ m ≥ M, W * (m+s).choose d ≤ (W+1) * m.choose d := by
  induction d generalizing W with
  | zero =>
    exact ⟨0, fun m _ => by simp⟩
  | succ d ih =>
    obtain ⟨M,hM⟩ := ih (2*W+1)
    refine ⟨M+d+2*W*s,?_⟩
    intro m hm
    have step : 2*W*(m+s-d) ≤ (m-d)*(2*W+1) := by
      rw [show m+s-d = m-d+s by omega]
      calc
        _ = (m-d)*(2*W)+2*W*s := by ring
        _ ≤ (m-d)*(2*W)+(m-d) := Nat.add_le_add_left (by omega) _
        _ = _ := by ring
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*(d+1) by omega)
    calc
      _ = 2*W*((d+1)*(m+s).choose (d+1)) := by ring
      _ = (2*W*(m+s-d)) * (m+s).choose d := by rw [consecutive_choose]; ring
      _ ≤ ((m-d)*(2*W+1)) * (m+s).choose d := Nat.mul_le_mul_right _ step
      _ = (m-d)*((2*W+1)*(m+s).choose d) := by ring
      _ ≤ (m-d)*((2*W+1+1)*m.choose d) := Nat.mul_le_mul_left _ (hM m (by omega))
      _ = 2*(W+1)*((m-d)*m.choose d) := by ring
      _ = _ := by rw [← consecutive_choose m d]; ring

private theorem scale_grid49 (A B C L R T L' T' W U : ℕ)
    (hL : W*L' ≤ U*L) (hT : W*T' ≤ U*T) (wu : W ≤ U)
    (h : (B*L)*(C*R) ≤ (A*L')*(C*R) + (A*T')*(A*T')) :
    (B*C)*(R*L)*(W*W) ≤ (A*C)*(R*L)*(U*U) + (A*A)*(T*T)*(U*U) := by
  calc
    _ = ((B*L)*(C*R))*(W*W) := by ring
    _ ≤ ((A*L')*(C*R) + (A*T')*(A*T'))*(W*W) := Nat.mul_le_mul_right _ h
    _ = (A*C)*((W*L')*(W*R)) + (A*A)*((W*T')*(W*T')) := by ring
    _ ≤ (A*C)*((U*L)*(U*R)) + (A*A)*((U*T)*(U*T)) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul hL (Nat.mul_le_mul_right R wu)))
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul hT hT))
    _ = _ := by ring

private theorem cancel_grid49 (n d R L T X Y Z W U : ℕ)
    (pos : 0 < T) (cross : n*(d+1)*(R*L) = (n-1)*d*(T*T))
    (h : X*(R*L)*(W*W) ≤ Y*(R*L)*(U*U) + Z*(T*T)*(U*U)) :
    (n-1)*X*(W*W)*d ≤ ((n-1)*Y + n*Z)*(U*U)*(d+1) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos pos pos)
  calc
    _ = X*(W*W)*((n-1)*d*(T*T)) := by ring
    _ = X*(W*W)*(n*(d+1)*(R*L)) := by rw [cross]
    _ = n*(d+1)*(X*(R*L)*(W*W)) := by ring
    _ ≤ n*(d+1)*(Y*(R*L)*(U*U) + Z*(T*T)*(U*U)) := Nat.mul_le_mul_left _ h
    _ = Y*(U*U)*(n*(d+1)*(R*L)) + n*Z*(U*U)*(d+1)*(T*T) := by ring
    _ = Y*(U*U)*((n-1)*d*(T*T)) + n*Z*(U*U)*(d+1)*(T*T) := by rw [cross]
    _ = (n-1)*Y*(U*U)*(T*T)*d + n*Z*(U*U)*(d+1)*(T*T) := by ring
    _ ≤ (n-1)*Y*(U*U)*(T*T)*(d+1) + n*Z*(U*U)*(d+1)*(T*T) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_succ d)) _
    _ = _ := by ring

theorem transfer49 (n A B C : ℕ) (hn : 2 ≤ n)
    (h : ∀ m : ℕ, n ≤ m →
      (B * m.choose (n-2)) * (C * m.choose n) ≤
      (A * (m+n-1).choose (n-2)) * (C * m.choose n) +
      (A * (m+n-1).choose (n-1)) * (A * (m+n-1).choose (n-1))) :
    (n-1)*(B*C) ≤ (n-1)*(A*C)+n*(A*A) := by
  let X := (n-1)*(B*C)
  let Y := (n-1)*(A*C)+n*(A*A)
  let W := Y*(1+1+1)+1
  let U := W+1
  obtain ⟨M,hM⟩ := choose_shift49 (n-2) (n-1) W
  obtain ⟨N,hN⟩ := choose_shift49 (n-1) (n-1) W
  let m := M+N+n+Y*(U*U)+1
  have hm : n ≤ m := by unfold m; omega
  have first := hM m (by unfold m; omega)
  have second := hN m (by unfold m; omega)
  rw [show m+(n-1) = m+n-1 by omega] at first second
  have scaled := scale_grid49 A B C _ _ _ _ _ W U first second (Nat.le_succ W) (h m hm)
  have cross := choose_neighbors43 m (n-1) (by omega) (by omega)
  rw [show n-1+1 = n by omega,show n-1-1 = n-2 by omega] at cross
  have pos : 0 < m.choose (n-1) := Nat.choose_pos (by omega)
  have key : X*(W*W)*(m-(n-1)) ≤ Y*(U*U)*(m-(n-1)+1) :=
    cancel_grid49 n (m-(n-1)) _ _ _ (B*C) (A*C) (A*A) W U pos cross scaled
  have cut := remove_offset43 _ (Y*(U*U)) (m-(n-1)) (by unfold m; omega) key
  have result := remove_square43 X Y 1 W (Nat.lt_succ_self _) (by simpa [U] using cut)
  simpa [X,Y] using result

end FiniteOrderCorrelation

namespace FiniteOrderCorrelation

noncomputable section

open scoped Classical

variable {P : Type} [PartialOrder P] [Fintype P]

private def splitMap49 {m : ℕ} (x : P) (U : P → Prop) (r : P → Fin m) (a : P) :
    Fin (m+1) :=
  ⟨if (r x).val < (r a).val ∨ ((r x).val ≤ (r a).val ∧ U a)
    then (r a).val+1 else (r a).val, by
      have := (r a).isLt
      split <;> omega⟩

omit [Fintype P] in
private theorem splitMono49 {m : ℕ} (x : P) (U : P → Prop) (r : P → Fin m)
    (up : ∀ a b, a ≤ b → U a → U b) (mono : Monotone r) :
    Monotone (splitMap49 x U r) := by
  intro a b ab
  have h : (r a).val ≤ (r b).val := mono ab
  have step : ((r x).val < (r a).val ∨ ((r x).val ≤ (r a).val ∧ U a)) →
      ((r x).val < (r b).val ∨ ((r x).val ≤ (r b).val ∧ U b)) :=
    fun e => e.imp (fun t => lt_of_lt_of_le t h) (fun t => ⟨t.1.trans h,up a b ab t.2⟩)
  change (splitMap49 x U r a).val ≤ (splitMap49 x U r b).val
  simp only [splitMap49]
  split_ifs with ha hb
  · omega
  · exact (hb (step ha)).elim
  · omega
  · omega

omit [PartialOrder P] [Fintype P] in
private theorem splitLow49 {m : ℕ} (x : P) (U : P → Prop) (r : P → Fin m)
    (lo : ¬U x) : (splitMap49 x U r x).val = (r x).val := by
  simp [splitMap49,lo]

omit [PartialOrder P] [Fintype P] in
private theorem splitHigh49 {m : ℕ} (x : P) (U : P → Prop) (r : P → Fin m)
    (a : P) (tie : r x = r a) (ha : U a) :
    (splitMap49 x U r a).val = (r x).val+1 := by
  simp [splitMap49,← tie,ha]

omit [PartialOrder P] [Fintype P] in
private theorem splitRecover49 {m : ℕ} {x : P} {U V : P → Prop} {r s : P → Fin m}
    (lo : ¬U x) (lo' : ¬V x) (e : splitMap49 x U r = splitMap49 x V s) : r = s := by
  have ex : (r x).val = (s x).val := by
    rw [← splitLow49 x U r lo,e,splitLow49 x V s lo']
  funext a
  apply Fin.ext
  have h := congrArg Fin.val (congrFun e a)
  simp only [splitMap49] at h
  split_ifs at h <;> omega

private def plusLevel49 (m : ℕ) (x y : P) : Finset (P → Fin (m+1)) :=
  (timeSet (m+1) ([] : List (P × P))).filter
    (fun r => (r x).val + (0+1) = (r y).val)

private def cleanSplit49 {m : ℕ} (y : P) (s : P → Fin m) : Prop :=
  ∀ a : P, s a = s y → y ≤ a

private theorem canonical_lower49 (m : ℕ) {x y : P} (yx : ¬ y ≤ x) :
    tie49 m x y ≤ ((plusLevel49 m x y).filter (cleanSplit49 y)).card := by
  let U := fun a : P => y ≤ a
  have lo : ¬U x := yx
  unfold tie49
  refine Finset.card_le_card_of_injOn (splitMap49 x U) ?_ ?_
  · intro r hr
    obtain ⟨mem,tie⟩ := Finset.mem_filter.mp hr
    have hi := splitHigh49 x U r y tie le_rfl
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨mem_timeSet.mpr ⟨?_,?_⟩,?_⟩,?_⟩
    · exact splitMono49 x U r (fun _ _ h ha => le_trans ha h) (mem_timeSet.mp mem).1
    · simp [Comparisons]
    · rw [splitLow49 x U r lo,hi]
    · intro a ha
      have h := congrArg Fin.val ha
      rw [hi] at h
      by_contra bad
      have out : ¬U a := bad
      simp only [splitMap49,out,and_false,or_false] at h
      split at h <;> omega
  · intro r _ s _ e
    exact splitRecover49 lo lo e

private theorem gapFinite49 (x y : P) : (gapTwo49 x y).Finite := by
  apply Set.Finite.of_finite_image (f := fun f : P →o ℕ => (f : P → ℕ))
  · apply Set.Finite.subset (Set.Finite.pi (fun _ : P => Set.finite_Icc 1 (Fintype.card P)))
    rintro _ ⟨f,hf,rfl⟩ a _
    exact Pad43.bounds hf.1.1 a
  · intro a _ b _ h
    exact DFunLike.coe_injective h

private def tripleRank49 {x y : P} {f : P →o ℕ} (hf : f ∈ gapTwo49 x y)
    (a : P) : Fin (Fintype.card P - 2) :=
  ⟨if f a < f x then f a - 1 else if f a ≤ f y then f x - 1 else f a - 3, by
    have ha := Pad43.bounds hf.1.1 a
    have hx := Pad43.bounds hf.1.1 x
    have hy := Pad43.bounds hf.1.1 y
    have gap : f x + 2 = f y := hf.2
    split_ifs <;> omega⟩

private theorem tripleMono49 {x y : P} {f : P →o ℕ} (hf : f ∈ gapTwo49 x y) :
    Monotone (tripleRank49 hf) := by
  intro a b ab
  have h := f.monotone ab
  have gap : f x + 2 = f y := hf.2
  change (tripleRank49 hf a).val ≤ (tripleRank49 hf b).val
  simp only [tripleRank49]
  split_ifs <;> omega

private theorem tripleTie49 {x y : P} {f : P →o ℕ} (hf : f ∈ gapTwo49 x y)
    (a : P) (lo : f x ≤ f a) (hi : f a ≤ f y) :
    tripleRank49 hf x = tripleRank49 hf a := by
  apply Fin.ext
  simp only [tripleRank49]
  split_ifs <;> omega

private theorem tripleSurj49 {x y : P} {f : P →o ℕ} (hf : f ∈ gapTwo49 x y) :
    Function.Surjective (tripleRank49 hf) := by
  intro j
  have hj : j.val < Fintype.card P - 2 := j.isLt
  have hr : Set.range f = Set.Icc 1 (Fintype.card P) := hf.1.1
  have gap : f x + 2 = f y := hf.2
  by_cases hx : j.val < f x
  · have hm : j.val + 1 ∈ Set.range f := by
      rw [hr]
      exact Set.mem_Icc.mpr ⟨by omega,by omega⟩
    obtain ⟨a,ha⟩ := hm
    refine ⟨a,Fin.ext ?_⟩
    simp only [tripleRank49]
    split_ifs <;> omega
  · have hm : j.val + 3 ∈ Set.range f := by
      rw [hr]
      exact Set.mem_Icc.mpr ⟨by omega,by omega⟩
    obtain ⟨a,ha⟩ := hm
    refine ⟨a,Fin.ext ?_⟩
    simp only [tripleRank49]
    split_ifs <;> omega

private theorem tripleRecover49 {x y : P} {f g : P →o ℕ}
    (hf : f ∈ gapTwo49 x y) (hg : g ∈ gapTwo49 x y)
    (e : tripleRank49 hf = tripleRank49 hg) : f = g := by
  have eq (a : P) : (if f a < f x then f a - 1 else if f a ≤ f y then f x - 1 else f a - 3) =
      (if g a < g x then g a - 1 else if g a ≤ g y then g x - 1 else g a - 3) :=
    congrArg Fin.val (congrFun e a)
  have fx := Pad43.bounds hf.1.1 x
  have gx := Pad43.bounds hg.1.1 x
  have fy : f x + 2 = f y := hf.2
  have gy : g x + 2 = g y := hg.2
  have ex : f x = g x := by
    have h := eq x
    split_ifs at h <;> omega
  ext a
  by_cases ax : a = x
  · subst a
    exact ex
  by_cases ay : a = y
  · subst a
    omega
  have nfx : f a ≠ f x := fun h => ax (Pad43.rank_inj hf.1.1 h)
  have ngx : g a ≠ g x := fun h => ax (Pad43.rank_inj hg.1.1 h)
  have nfy : f a ≠ f y := fun h => ay (Pad43.rank_inj hf.1.1 h)
  have ngy : g a ≠ g y := fun h => ay (Pad43.rank_inj hg.1.1 h)
  have fa := Pad43.bounds hf.1.1 a
  have ga := Pad43.bounds hg.1.1 a
  have h := eq a
  split_ifs at h <;> omega

private theorem extra_mem49 {m : ℕ} {x y : P} {f : P →o ℕ} (hf : f ∈ gapTwo49 x y)
    (r : P → Fin m) (mono : Monotone r)
    (tie : ∀ a : P, f x ≤ f a → f a ≤ f y → r x = r a) :
    splitMap49 x (fun a => f x < f a) r ∈
      (plusLevel49 m x y).filter (fun s => ¬cleanSplit49 y s) := by
  let U := fun a => f x < f a
  have gap : f x + 2 = f y := hf.2
  have lo : ¬U x := lt_irrefl _
  have hi := splitHigh49 x U r y (tie y (by omega) le_rfl) (show f x < f y by omega)
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨mem_timeSet.mpr ⟨?_,?_⟩,?_⟩,?_⟩
  · exact splitMono49 x U r (fun _ _ h ha => lt_of_lt_of_le ha (f.monotone h)) mono
  · simp [Comparisons]
  · rw [splitLow49 x U r lo,hi]
  · intro clean
    have hy := Pad43.bounds hf.1.1 y
    have hr : Set.range f = Set.Icc 1 (Fintype.card P) := hf.1.1
    have hm : f x + 1 ∈ Set.range f := by
      rw [hr]
      exact Set.mem_Icc.mpr ⟨by omega,by omega⟩
    obtain ⟨a,ha⟩ := hm
    have mid := splitHigh49 x U r a (tie a (by omega) (by omega)) (show f x < f a by omega)
    have le := f.monotone (clean a (Fin.ext (mid.trans hi.symm)))
    omega

private theorem extra_lower49 (m : ℕ) (x y : P) :
    (gapTwo49 x y).ncard * m.choose (Fintype.card P - 2) ≤
      ((plusLevel49 m x y).filter (fun s => ¬cleanSplit49 y s)).card := by
  let fin := gapFinite49 x y
  let ranks := fin.toFinset
  let choices := (Finset.univ : Finset (Fin m)).powersetCard (Fintype.card P - 2)
  let pairs := ranks ×ˢ choices
  have hr (p : ↥pairs) : p.val.1 ∈ gapTwo49 x y :=
    fin.mem_toFinset.mp (Finset.mem_product.mp p.property).1
  have hs (p : ↥pairs) : p.val.2.card = Fintype.card P - 2 :=
    (Finset.mem_powersetCard.mp (Finset.mem_product.mp p.property).2).2
  let times (p : ↥pairs) : P → Fin m :=
    p.val.2.orderEmbOfFin (hs p) ∘ tripleRank49 (hr p)
  let encode (p : ↥pairs) : P → Fin (m+1) :=
    splitMap49 x (fun a => p.val.1 x < p.val.1 a) (times p)
  have hle : pairs.attach.card ≤
      ((plusLevel49 m x y).filter (fun s => ¬cleanSplit49 y s)).card := by
    refine Finset.card_le_card_of_injOn encode ?_ ?_
    · intro p _
      refine extra_mem49 (hr p) (times p) ?_ ?_
      · exact (p.val.2.orderEmbOfFin (hs p)).monotone.comp (tripleMono49 (hr p))
      · intro a lo hi
        exact congrArg (p.val.2.orderEmbOfFin (hs p)) (tripleTie49 (hr p) a lo hi)
    · intro p _ q _ e
      have eq : times p = times q := splitRecover49
        (x := x) (U := fun a => p.val.1 x < p.val.1 a) (V := fun a => q.val.1 x < q.val.1 a)
        (lt_irrefl _) (lt_irrefl _) e
      have h := collapsePlace43 (tripleSurj49 (hr p)) (tripleSurj49 (hr q)) (hs p) (hs q) eq
      exact Subtype.ext (Prod.ext (tripleRecover49 (hr p) (hr q) h.1) h.2)
  have hchoices : choices.card = m.choose (Fintype.card P - 2) := by
    simp [choices,Finset.card_powersetCard]
  rw [Set.ncard_eq_toFinset_card _ fin,← hchoices,← Finset.card_product]
  rw [Finset.card_attach] at hle
  exact hle

theorem split_lower49 (m : ℕ) {x y : P} (_xy : ¬x ≤ y) (yx : ¬y ≤ x) :
    tie49 m x y + (gapTwo49 x y).ncard * m.choose (Fintype.card P-2) ≤
      ((timeSet (m+1) ([] : List (P × P))).filter
        (fun r => (r x).val + (0+1) = (r y).val)).card := by
  have part : ((plusLevel49 m x y).filter (cleanSplit49 y)).card +
      ((plusLevel49 m x y).filter (fun s => ¬cleanSplit49 y s)).card =
      (plusLevel49 m x y).card :=
    @Finset.card_filter_add_card_filter_not _ (plusLevel49 m x y) (cleanSplit49 y)
      (inferInstance) (inferInstance)
  exact (Nat.add_le_add (canonical_lower49 m yx) (extra_lower49 m x y)).trans_eq part

end

end FiniteOrderCorrelation

namespace MinimumFrontier

open scoped Classical

set_option maxHeartbeats 1500000 in
theorem account49 (n : ℕ) (hn : 0 < n) (m θ δ D : ℚ)
    (dpos : 0 < δ) (dθ : δ ≤ θ) (dD : 3*δ ≤ D) (Dm : D ≤ m)
    (budget : 2*δ+θ ≤ D)
    (e g q : ℕ → ℚ) (near cmp : ℕ → Prop)
    (diff : ∀ i, i < n → e (i+1) - e i = g i)
    (loss : ∀ i, i < n → -δ ≤ g i)
    (caps : ∀ i, i < n → 0 ≤ q i ∧ q i ≤ m)
    (high : ∀ i, i < n → near i → θ ≤ q i)
    (low : ∀ i, i < n → near i → g i ≤ D)
    (far : ∀ i, i < n → ¬near i → ¬cmp i → θ ≤ g i ∧ (g i ≤ D → m ≤ g i/2 + q i))
    (pay : ∀ i, i < n → cmp i →
      (if 0 < i ∧ near (i-1) then q (i-1) else 0) +
      (if i+1 < n ∧ near (i+1) then q (i+1) else 0) ≤ g i)
    (up : ∀ i, i < n → near i → 0 ≤ g i → m ≤ g i + q i + θ/2)
    (down : ∀ i, i < n → near i → g i < 0 → m ≤ g i + q i + δ)
    (trim : ∀ i, i < n → near i → θ/2 < g i → m ≤ g i + q i)
    (long : ∀ l r, l+2 ≤ r → r ≤ n → (∀ i, l ≤ i → i < r → near i) →
      (∀ i, l ≤ i → i+2 ≤ r → g i ≤ θ/2 ∨ g (i+1) ≤ θ/2) →
      g l < 0 → g (r-1) < 0 →
      (0 < l → ¬cmp (l-1) → g (l-1) ≤ D) → (r < n → ¬cmp r → g r ≤ D) →
      -q l - q (r-1) + (if 0<l then q (l-1) else 0) +
        (if r<n then q r else 0) ≤ e r - e l) :
    e 0 - e n ≤ 2*m := by
  let keep (i : ℕ) : Prop := near i ∧ ∀ k, k < n → near k →
    k+1 = i ∨ i+1 = k → g i ≤ θ/2 ∨ g k ≤ θ/2
  have large (i : ℕ) (ni : near i) (cut : ¬keep i) : θ/2 < g i :=
    lt_of_not_ge (fun small => cut ⟨ni,fun _ _ _ _ => Or.inl small⟩)
  have alone (i : ℕ) (hi : i < n) (ni : near i) (cut : ¬keep i)
      (left : 0 < i ∧ keep (i-1)) (right : i+1 < n ∧ keep (i+1)) : False := by
    apply cut
    refine ⟨ni,?_⟩
    intro k _ _ adj
    rcases adj with a|a
    · have eq : k = i-1 := by omega
      subst k
      exact (left.2.2 i hi ni (Or.inr (by omega))).elim Or.inr Or.inl
    · subst k
      exact (right.2.2 i hi ni (Or.inl rfl)).elim Or.inr Or.inl
  let C (i j : ℕ) : ℚ := if near i then g i else if cmp i then q j else g i/2
  let h (i : ℕ) : ℚ := if i = 0 then -m else if i = n then m
    else if keep (i-1) then C i (i-1) else if keep i then -C (i-1) i else 0
  have credit (i j : ℕ) (hi : i < n) (hj : j < n) (ni : ¬keep i) (nj : keep j) :
      θ/2 ≤ C i j ∧ ((¬cmp i → g i ≤ D) → q j ≤ C i j + q i) ∧
        (¬(¬cmp i → g i ≤ D) → D/2 ≤ C i j) := by
    by_cases off : near i
    · rw [show C i j = g i by simp [C,off]]
      have big := large i off ni
      exact ⟨big.le,fun _ => (caps j hj).2.trans (trim i hi off big),
        fun bad => (bad (fun _ => low i hi off)).elim⟩
    by_cases ci : cmp i
    · rw [show C i j = q j by simp [C,off,ci]]
      refine ⟨by linarith only [high j hj nj.1,dθ,dpos],fun _ => ?_,fun bad => ?_⟩
      · linarith only [(caps i hi).1]
      · exact (bad (fun nc => (nc ci).elim)).elim
    rw [show C i j = g i/2 by simp [C,off,ci]]
    obtain ⟨a,b⟩ := far i hi off ci
    refine ⟨by linarith only [a],fun valid => (caps j hj).2.trans (b (valid ci)),?_⟩
    intro bad
    have big : D < g i := lt_of_not_ge (fun le => bad (fun _ => le))
    linarith only [big]
  have single (i : ℕ) (hi : i < n) (ni : ¬keep i) :
      e i + h i ≤ e (i+1) + h (i+1) := by
    have left : h i ≤ (if 0 < i ∧ keep (i-1) then C i (i-1) else 0) := by
      by_cases z : i = 0
      · simp [h,z]; linarith only [dpos,dD,Dm]
      have p : 0 < i := by omega
      simp [h,z,hi.ne,ni,p]
    have right : -h (i+1) ≤ (if i+1 < n ∧ keep (i+1) then C i (i+1) else 0) := by
      by_cases z : i+1 = n
      · have nz : n ≠ 0 := by omega
        simp [h,z,nz]; linarith only [dpos,dD,Dm]
      have p : i+1 < n := by omega
      by_cases a : keep (i+1) <;> simp [h,z,ni,p,a]
    have budget : (if 0 < i ∧ keep (i-1) then C i (i-1) else 0) +
        (if i+1 < n ∧ keep (i+1) then C i (i+1) else 0) ≤ g i := by
      by_cases ni' : near i
      · have pos := large i ni' ni
        have one := alone i hi ni' ni
        simp only [C,if_pos ni']
        by_cases a : 0 < i ∧ keep (i-1)
        · rw [if_pos a,if_neg (show ¬ (i+1 < n ∧ keep (i+1)) from one a),add_zero]
        rw [if_neg a,zero_add]
        split_ifs <;> linarith only [pos,dpos,dθ]
      by_cases ci : cmp i
      · simp only [C,if_neg ni',if_pos ci]
        refine le_trans (add_le_add ?_ ?_) (pay i hi ci)
        · by_cases a : 0 < i ∧ keep (i-1)
          · rw [if_pos a,if_pos (show 0 < i ∧ near (i-1) from ⟨a.1,a.2.1⟩)]
          rw [if_neg a]
          by_cases b : 0 < i ∧ near (i-1)
          · rw [if_pos b]
            exact (caps (i-1) (by omega)).1
          rw [if_neg b]
        · by_cases a : i+1 < n ∧ keep (i+1)
          · rw [if_pos a,if_pos (show i+1 < n ∧ near (i+1) from ⟨a.1,a.2.1⟩)]
          rw [if_neg a]
          by_cases b : i+1 < n ∧ near (i+1)
          · rw [if_pos b]
            exact (caps (i+1) b.1).1
          rw [if_neg b]
      have pos := (far i hi ni' ci).1
      simp only [C,if_neg ni',if_neg ci]
      split_ifs <;> linarith only [pos,dpos,dθ]
    have bound := (add_le_add left right).trans budget
    linarith only [diff i hi,bound]
  have run (l r : ℕ) (lr : l < r) (rn : r ≤ n)
      (inside : ∀ i, l ≤ i → i < r → keep i)
      (start : 0 < l → ¬keep (l-1)) (stop : r < n → ¬keep r) :
      e l + h l ≤ e r + h r := by
    have ln := lr.trans_le rn
    have pr : 0 < r := by omega
    have rr : r-1 < n := by omega
    have nl := inside l le_rfl lr
    have nr := inside (r-1) (by omega) (by omega)
    have bound := segment48 n l r lr rn m θ δ D (-h l) (h r) dpos dθ dD budget
      e g q keep cmp inside diff loss caps
      (fun i hi k => low i hi k.1)
      (fun i hi k => up i hi k.1)
      (fun i hi k => down i hi k.1)
      (fun a b ab bn part => long a b ab bn (fun i ai ib => (part i ai ib).1)
        (fun i ai ib => (part i ai (by omega)).2 (i+1) (by omega)
          (part (i+1) (by omega) (by omega)).1 (Or.inr rfl)))
    have left : θ/2 ≤ -h l ∧
        ((0 < l → ¬cmp (l-1) → g (l-1) ≤ D) →
          q l ≤ -h l + (if 0 < l then q (l-1) else 0)) ∧
        (¬(0 < l → ¬cmp (l-1) → g (l-1) ≤ D) → D/2 ≤ -h l) := by
      by_cases p : 0 < l
      · have eq : h l = -C (l-1) l := by simp [h,p.ne',ln.ne,start p,nl]
        rw [eq,neg_neg,if_pos p]
        obtain ⟨a,b,c⟩ := credit (l-1) l (by omega) ln (start p) nl
        exact ⟨a,fun v => b (v p),fun v => c (fun k => v (fun _ => k))⟩
      have z : l = 0 := by omega
      have eq : h l = -m := by simp [h,z]
      rw [eq,neg_neg,if_neg p,add_zero]
      exact ⟨by linarith only [budget,dpos,Dm,dθ],fun _ => (caps l ln).2,
        fun _ => by linarith only [dpos,dD,Dm]⟩
    have right : θ/2 ≤ h r ∧
        ((r < n → ¬cmp r → g r ≤ D) → q (r-1) ≤ h r + (if r < n then q r else 0)) ∧
        (¬(r < n → ¬cmp r → g r ≤ D) → D/2 ≤ h r) := by
      by_cases p : r < n
      · have eq : h r = C r (r-1) := by simp [h,pr.ne',p.ne,nr]
        rw [eq,if_pos p]
        obtain ⟨a,b,c⟩ := credit r (r-1) p rr (stop p) nr
        exact ⟨a,fun v => b (v p),fun v => c (fun k => v (fun _ => k))⟩
      have z : r = n := by omega
      have eq : h r = m := by simp [h,z,hn.ne']
      rw [eq,if_neg p,add_zero]
      exact ⟨by linarith only [budget,dpos,Dm,dθ],fun _ => (caps (r-1) rr).2,
        fun _ => by linarith only [dpos,dD,Dm]⟩
    linarith only [bound left right]
  have total : e 0 + h 0 ≤ e n + h n :=
    run_telescope47 n (fun i => e i + h i) keep single run
  rw [show h 0 = -m by simp [h],show h n = m by simp [h,hn.ne']] at total
  linarith only [total]

end MinimumFrontier

namespace MinimumFrontier

private theorem gap_interval49 (q a r b L U : ℚ)
    (qp : 0 < q) (ap : 0 < a) (moment : r*a ≤ q*q) (second : q*b ≤ q*a+a*a)
    (nn : 0 ≤ L*U) (lo : L*a ≤ q) (hi : q ≤ U*a) :
    r + L*U*a ≤ (L+U)*q ∧ L*U*(b-a)+q ≤ (L+U)*a := by
  have sides := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)
  constructor
  · apply le_of_mul_le_mul_left _ ap
    linarith only [moment,sides]
  · apply le_of_mul_le_mul_left _ qp
    linarith only [sides,mul_le_mul_of_nonneg_left second nn]

set_option maxHeartbeats 500000 in
private theorem outside_ratio49 (q a r s b : ℚ)
    (qp : 0 < q) (cap : q ≤ 280/1000) (ap : 0 < a)
    (moment : r*a ≤ q*q) (rate : 195*r ≤ 100*s)
    (p4 : 4*(1-q) ≤ s+3*a+4*b) (second : q*b ≤ q*a+a*a)
    (upper : s-r ≤ 1120/1000) : q ≤ (215/100)*a := by
  have high : q ≤ (425/100)*a := by
    by_contra! lo
    have bl : (425/100)*b ≤ (525/100)*a := by
      apply le_of_mul_le_mul_left _ qp
      linarith only [second,mul_le_mul_of_nonneg_right lo.le ap.le]
    linarith only [rate,p4,cap,upper,bl,lo]
  by_contra! lo
  have iv := gap_interval49 q a r b (215/100) (425/100)
    qp ap moment second (by norm_num) lo.le high
  linarith only [cap,p4,upper,iv.1,iv.2,lo,high]

set_option maxHeartbeats 500000 in
private theorem near_ratio49 (q a r s b : ℚ)
    (qp : 0 < q) (cap : q ≤ 280/1000) (ap : 0 < a)
    (moment : r*a ≤ q*q) (rate : 195*r ≤ 100*s)
    (p3 : 3*(1-q) ≤ s+2*a+b) (p4 : 4*(1-q) ≤ s+3*a+4*b)
    (second : q*b ≤ q*a+a*a) (upper : s-r ≤ 1040/1000) :
    q ≤ (1447/1000)*a := by
  have high := outside_ratio49 q a r s b qp cap ap moment rate p4 second
    (by linarith only [upper])
  have middle : q ≤ 2*a := by
    by_contra! lo
    have iv := gap_interval49 q a r b 2 (215/100)
      qp ap moment second (by norm_num) lo.le high
    linarith only [cap,p4,upper,iv.1,iv.2,lo,high]
  by_contra! lo
  have iv := gap_interval49 q a r b (1447/1000) 2
    qp ap moment second (by norm_num) lo.le middle
  linarith only [cap,p3,upper,iv.1,iv.2,lo,middle]

private theorem short_ratio49 (q a r s b : ℚ)
    (qp : 0 < q) (cap : q ≤ 280/1000) (ap : 0 < a)
    (moment : r*a ≤ q*q) (rate : 195*r ≤ 100*s)
    (p25 : 5*(1-q) ≤ 2*s+4*a) (p3 : 3*(1-q) ≤ s+2*a+b)
    (p4 : 4*(1-q) ≤ s+3*a+4*b) (second : q*b ≤ q*a+a*a)
    (upper : s-r ≤ 1) : q ≤ (1227/1000)*a := by
  have high := near_ratio49 q a r s b qp cap ap moment rate p3 p4 second
    (by linarith only [upper])
  by_contra! lo
  have iv := gap_interval49 q a r b (1227/1000) (1447/1000)
    qp ap moment second (by norm_num) lo.le high
  linarith only [cap,p25,upper,iv.1,lo,high]

theorem near_scalar49 (q a r s b : ℚ)
    (qp : 0 < q) (cap : q ≤ 280/1000) (ap : 0 < a) (aq : a ≤ q)
    (moment : r*a ≤ q*q) (rate : 195*r ≤ 100*s)
    (p25 : 5*(1-q) ≤ 2*s+4*a) (p3 : 3*(1-q) ≤ s+2*a+b)
    (p4 : 4*(1-q) ≤ s+3*a+4*b) (second : q*b ≤ q*a+a*a)
    (upper : s-r ≤ 1040/1000) :
    183/1000 < a ∧ q-a < 87/1000 ∧ 5/2-11/2*q ≤ s-r := by
  have bound := near_ratio49 q a r s b qp cap ap moment rate p3 p4 second upper
  have slope := scalar_slope48 q a r 2 ap aq moment (by linarith only [bound,ap])
  have gap : 5/2-11/2*q ≤ s-r := by linarith only [slope,p25]
  exact ⟨by linarith only [gap,upper,bound],by linarith only [bound,cap],gap⟩

theorem short_scalar49 (q a r s b : ℚ)
    (qp : 0 < q) (cap : q ≤ 280/1000) (ap : 0 < a) (_aq : a ≤ q)
    (moment : r*a ≤ q*q) (rate : 195*r ≤ 100*s)
    (p25 : 5*(1-q) ≤ 2*s+4*a) (p3 : 3*(1-q) ≤ s+2*a+b)
    (p4 : 4*(1-q) ≤ s+3*a+4*b) (second : q*b ≤ q*a+a*a)
    (upper : s-r ≤ 1) : q-a < 52/1000 := by
  have bound := short_ratio49 q a r s b qp cap ap moment rate p25 p3 p4 second upper
  linarith only [bound,cap]

set_option maxHeartbeats 500000 in
theorem outside_scalar49 (q a r s b : ℚ)
    (qp : 0 < q) (cap : q ≤ 280/1000) (ap : 0 < a) (aq : a ≤ q)
    (moment : r*a ≤ q*q) (rate : 195*r ≤ 100*s)
    (p25 : 5*(1-q) ≤ 2*s+4*a) (_p3 : 3*(1-q) ≤ s+2*a+b)
    (p4 : 4*(1-q) ≤ s+3*a+4*b) (second : q*b ≤ q*a+a*a)
    (upper : s-r ≤ 1120/1000) :
    120/1000 < a ∧ (1040/1000 ≤ s-r → 1560/1000 ≤ s-r+2*q) := by
  have high := outside_ratio49 q a r s b qp cap ap moment rate p4 second upper
  by_cases tiny : q ≤ 26/100
  · have mid : q ≤ 2*a := by
      by_contra! lo
      have iv := gap_interval49 q a r b 2 (215/100)
        qp ap moment second (by norm_num) lo.le high
      linarith only [tiny,p4,upper,iv.1,iv.2,lo,high]
    have slope := scalar_slope48 q a r 2 ap aq moment mid
    constructor
    · linarith only [upper,p25,mid,slope]
    · intro _
      linarith only [tiny,p25,slope]
  constructor
  · linarith only [tiny,high]
  · intro long
    linarith only [tiny,long]

set_option maxHeartbeats 500000 in
theorem neutral_scalar49 (q a r s b : ℚ)
    (qp : 0 < q) (cap : q ≤ 280/1000) (ap : 0 < a) (aq : a ≤ q)
    (moment : r*a ≤ q*q) (rate : 195*r ≤ 100*s)
    (p25 : 5*(1-q) ≤ 2*s+4*a) (p3 : 3*(1-q) ≤ s+2*a+b)
    (p4 : 4*(1-q) ≤ s+3*a+4*b) (second : q*b ≤ q*a+a*a)
    (upper : s-r ≤ 1020/1000) (A : ℚ)
    (h1 : A ≤ 2*(q-a)+2*(s-5/2*(1-q)+2*a))
    (h2 : A ≤ q-a+4*(s-5/2*(1-q)+2*a)) :
    A < 172/1000 ∧ (s-r ≤ 1 → A < 95/1000) := by
  constructor
  · have bound := near_ratio49 q a r s b qp cap ap moment rate p3 p4 second
      (by linarith only [upper])
    have slope := scalar_slope48 q a r (1447/1000) ap aq moment bound
    by_cases low : q-a ≤ 57/1000
    · linarith only [h1,slope,cap,upper,low]
    · linarith only [h2,slope,cap,upper,low]
  intro short
  have bound := short_ratio49 q a r s b qp cap ap moment rate p25 p3 p4 second short
  have slope := scalar_slope48 q a r (1227/1000) ap aq moment bound
  by_cases low : q-a ≤ 32/1000
  · linarith only [h1,slope,cap,short,low]
  · linarith only [h2,slope,cap,short,low]

end MinimumFrontier

namespace FiniteOrderCorrelation

noncomputable section

open scoped Classical

private theorem list_unique49 {k : ℕ} {f g : Fin k → ℕ}
    (hf : StrictMono f) (hg : StrictMono g)
    (e : Finset.univ.image f = Finset.univ.image g) : f = g := by
  by_contra ne
  let S := Finset.univ.filter (fun i => f i ≠ g i)
  have nz : S.Nonempty := by
    by_contra h
    apply ne
    funext i
    by_contra n
    exact h ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,n⟩⟩
  obtain ⟨i,hi,first⟩ := Finset.exists_min_image S Fin.val nz
  have prior (j : Fin k) (ji : j < i) : f j = g j := by
    by_contra n
    exact ji.not_ge (first j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,n⟩))
  rcases lt_or_gt_of_ne (Finset.mem_filter.mp hi).2 with lt|lt
  · have mem : f i ∈ Finset.univ.image g := by
      rw [← e]
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp mem
    have ji : j < i := by
      apply lt_of_not_ge
      intro h
      have z := hg.monotone h
      rw [hj] at z
      exact lt.not_ge z
    exact (hf ji).ne ((prior j ji).trans hj)
  · have mem : g i ∈ Finset.univ.image f := by
      rw [e]
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp mem
    have ji : j < i := by
      apply lt_of_not_ge
      intro h
      have z := hf.monotone h
      rw [hj] at z
      exact lt.not_ge z
    exact (hg ji).ne ((prior j ji).symm.trans hj)

private def weak_lists49 (m k : ℕ) : Finset (Fin k → Fin (m+1)) :=
  Finset.univ.filter (fun u => Monotone u)

private def top_lists49 (m k : ℕ) : Finset (Fin k → Fin (m+1)) :=
  (weak_lists49 m k).filter (fun u => ∃ i, (u i).val = m)

private theorem weak_card49 (m k : ℕ) :
    (weak_lists49 m k).card ≤ (m+k).choose k := by
  let up (u : Fin k → Fin (m+1)) (i : Fin k) := (u i).val + i.val
  have strict (u : Fin k → Fin (m+1)) (hu : Monotone u) : StrictMono (up u) := by
    intro i j ij
    have h : (u i).val ≤ (u j).val := hu ij.le
    have lt : i.val < j.val := ij
    unfold up
    omega
  let target := (Finset.range (m+k)).powersetCard k
  have size : target.card = (m+k).choose k := by simp [target,Finset.card_powersetCard]
  rw [← size]
  refine Finset.card_le_card_of_injOn (fun u => Finset.univ.image (up u)) ?_ ?_
  · intro u hu
    have h : Monotone u := (Finset.mem_filter.mp hu).2
    refine Finset.mem_powersetCard.mpr ⟨?_,?_⟩
    · intro a ha
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      apply Finset.mem_range.mpr
      have ui := (u i).isLt
      have ik := i.isLt
      unfold up
      omega
    · rw [Finset.card_image_of_injective _ (strict u h).injective]
      simp
  · intro u hu v hv eq
    have e := list_unique49 (strict u (Finset.mem_filter.mp hu).2)
      (strict v (Finset.mem_filter.mp hv).2) eq
    funext i
    apply Fin.ext
    exact Nat.add_right_cancel (show (u i).val + i.val = (v i).val + i.val from congrFun e i)

private theorem top_card49 (m k : ℕ) :
    (top_lists49 m k).card ≤ (m+(k-1)).choose (k-1) := by
  let inc (i : Fin (k-1)) : Fin k := ⟨i.val,by have := i.isLt; omega⟩
  have last (u : Fin k → Fin (m+1)) (hu : u ∈ top_lists49 m k)
      (i : Fin k) (hi : ¬ i.val < k-1) : (u i).val = m := by
    obtain ⟨hw,j,hj⟩ := Finset.mem_filter.mp hu
    have mono : Monotone u := (Finset.mem_filter.mp hw).2
    have le : (u j).val ≤ (u i).val := mono (show j ≤ i by omega)
    have := (u i).isLt
    omega
  refine le_trans ?_ (weak_card49 m (k-1))
  refine Finset.card_le_card_of_injOn (fun u => u ∘ inc) ?_ ?_
  · intro u hu
    have mono : Monotone u := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    intro i j ij
    exact mono (show inc i ≤ inc j from ij)
  · intro u hu v hv eq
    funext i
    by_cases hi : i.val < k-1
    · exact congrFun eq ⟨i.val,hi⟩
    exact Fin.ext ((last u hu i hi).trans (last v hv i hi).symm)

variable {P : Type} [PartialOrder P] [Fintype P]

private theorem tie_sort49 {m : ℕ} {x y : P} (xy : ¬x ≤ y) (yx : ¬y ≤ x)
    (r : P → Fin m) (mr : Monotone r) (tie : r x = r y) :
    ∃ f ∈ adjacentOrders43 x y, ∀ a b : P, r a < r b → f a < f b := by
  let p (a : P) : ℕ :=
    if a ≤ x ∨ a ≤ y then (if a = x then 1 else if a = y then 2 else 0) else 3
  have cap (a : P) : p a ≤ 3 := by unfold p; split_ifs <;> omega
  have pm : Monotone p := by
    intro a b ab
    rcases ab.eq_or_lt with e|lt
    · exact le_of_eq (congrArg p e)
    by_cases hb : b ≤ x ∨ b ≤ y
    · have h : a < x ∨ a < y := hb.imp (fun t => lt.trans_le t) (fun t => lt.trans_le t)
      have ax : a ≠ x := by
        rintro rfl
        exact h.elim (lt_irrefl _) (fun t => xy t.le)
      have ay : a ≠ y := by
        rintro rfl
        exact h.elim (fun t => yx t.le) (lt_irrefl _)
      have ha : a ≤ x ∨ a ≤ y := h.imp (fun t => t.le) (fun t => t.le)
      have zero : p a = 0 := by simp [p,ha,ax,ay]
      rw [zero]
      exact Nat.zero_le _
    have endp : p b = 3 := by simp [p,hb]
    rw [endp]
    exact cap a
  let w (a : P) := 4*(r a).val + p a
  have wm : Monotone w := by
    intro a b h
    exact Nat.add_le_add (Nat.mul_le_mul_left 4 (show (r a).val ≤ (r b).val from mr h)) (pm h)
  let F := oneBasedOrders ([] : List (P × P))
  have full (f : P →o ℕ) : f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P) := by
    simp [F,oneBasedOrders,Nat.card_eq_fintype_card]
  obtain ⟨f,hf,mv⟩ := MinimumFrontier.rank_by_priority45 F full w wm
  have rangeF : Set.range f = Set.Icc 1 (Fintype.card P) := hf.1
  have px : p x = 1 := by simp [p]
  have py : p y = 2 := by simp [p,show y ≠ x from fun e => yx e.le]
  have same : (r x).val = (r y).val := congrArg Fin.val tie
  have lt : f x < f y := mv x y (by unfold w; omega)
  have endy : f y ≤ Fintype.card P := by
    have h : f y ∈ Set.range f := ⟨y,rfl⟩
    rw [rangeF] at h
    exact h.2
  have next : f x + 1 ∈ Set.range f := by rw [rangeF]; exact ⟨by omega,by omega⟩
  obtain ⟨z,hz⟩ := next
  have adj : f x + 1 = f y := by
    by_cases zy : z = y
    · subst z
      exact hz.symm
    have zx : z ≠ x := by rintro rfl; omega
    have other : p z = 0 ∨ p z = 3 := by
      by_cases h : z ≤ x ∨ z ≤ y <;> simp [p,h,zx,zy]
    have out : w z < w x ∨ w y < w z := by unfold w; omega
    rcases out with h|h
    · have := mv z x h
      omega
    · have := mv y z h
      omega
  refine ⟨f,⟨(Pad43.one x y f).mpr ⟨rangeF,lt⟩,adj⟩,?_⟩
  intro a b ab
  apply mv
  have h : (r a).val < (r b).val := ab
  have := cap a
  unfold w
  omega

private theorem tie_list49 {m : ℕ} {x y : P} (xy : ¬x ≤ y) (yx : ¬y ≤ x)
    (r : P → Fin m) (mr : Monotone r) (tie : r x = r y) :
    ∃ (f : P →o ℕ) (hf : f ∈ adjacentOrders43 x y)
      (u : Fin (Fintype.card P - 1) → Fin m),
      Monotone u ∧ ∀ a, r a = u (collapseRank43 hf a) := by
  obtain ⟨f,hf,move⟩ := tie_sort49 xy yx r mr tie
  have compat (a b : P) (h : collapseRank43 hf a ≤ collapseRank43 hf b) : r a ≤ r b := by
    by_contra! bad
    have lt := move b a bad
    have fx := adjacentBounds43 hf x
    have fa := adjacentBounds43 hf a
    have fb := adjacentBounds43 hf b
    have adj : f x + 1 = f y := hf.2
    change (if f a ≤ f x then f a - 1 else f a - 2) ≤
      (if f b ≤ f x then f b - 1 else f b - 2) at h
    have eq : f a = f y ∧ f b = f x := by split_ifs at h <;> omega
    have ay : a = y := adjacentInjective43 hf eq.1
    have bx : b = x := adjacentInjective43 hf eq.2
    rw [ay,bx,tie] at bad
    exact lt_irrefl _ bad
  choose z hz using collapseSurj43 hf
  refine ⟨f,hf,fun i => r (z i),?_,?_⟩
  · intro i j ij
    apply compat
    rwa [hz,hz]
  · intro a
    apply le_antisymm
    · exact compat _ _ (hz (collapseRank43 hf a)).symm.le
    · exact compat _ _ (hz (collapseRank43 hf a)).le

private theorem tie_store49 (m : ℕ) {x y : P} (xy : ¬x ≤ y) (yx : ¬y ≤ x)
    (G : Finset (P → Fin (m+1)))
    (D : Finset (Fin (Fintype.card P - 1) → Fin (m+1)))
    (good : ∀ r ∈ G, Monotone r ∧ r x = r y)
    (keep : ∀ r ∈ G, ∀ u : Fin (Fintype.card P - 1) → Fin (m+1),
      Monotone u → (∀ a, ∃ i, r a = u i) → u ∈ D) :
    G.card ≤ (adjacentOrders43 x y).ncard * D.card := by
  let fin := adjacentFinite43 x y
  let pairs := fin.toFinset ×ˢ D
  let decode (p : (P →o ℕ) × (Fin (Fintype.card P - 1) → Fin (m+1))) : P → Fin (m+1) :=
    if hf : p.1 ∈ adjacentOrders43 x y then p.2 ∘ collapseRank43 hf else fun _ => 0
  have sub : G ⊆ pairs.image decode := by
    intro r hr
    obtain ⟨mr,tie⟩ := good r hr
    obtain ⟨f,hf,u,mu,eq⟩ := tie_list49 xy yx r mr tie
    have mem := keep r hr u mu (fun a => ⟨collapseRank43 hf a,eq a⟩)
    refine Finset.mem_image.mpr ⟨(f,u),Finset.mem_product.mpr
      ⟨fin.mem_toFinset.mpr hf,mem⟩,?_⟩
    funext a
    simpa only [decode,dif_pos hf,Function.comp_apply] using (eq a).symm
  rw [Set.ncard_eq_toFinset_card _ fin,← Finset.card_product]
  exact (Finset.card_le_card sub).trans Finset.card_image_le

theorem tie_upper49 (m : ℕ) {x y : P} (xy : ¬x ≤ y) (yx : ¬y ≤ x) :
    tie49 (m+1) x y ≤ (adjacentOrders43 x y).ncard *
      (m + Fintype.card P - 1).choose (Fintype.card P - 1) := by
  let G := (timeSet (m+1) ([] : List (P × P))).filter (fun r => r x = r y)
  have card : 1 ≤ Fintype.card P := by
    let _ : Nonempty P := ⟨x⟩
    exact Fintype.card_pos
  have same : m + Fintype.card P - 1 = m + (Fintype.card P - 1) := by omega
  rw [same]
  refine le_trans (tie_store49 m xy yx G (weak_lists49 m _) ?_ ?_)
    (Nat.mul_le_mul_left _ (weak_card49 m _))
  · intro r hr
    obtain ⟨h,e⟩ := Finset.mem_filter.mp hr
    exact ⟨(mem_timeSet.mp h).1,e⟩
  · intro _ _ u hu _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩

private theorem tie_below49 (m : ℕ) (x y : P) (G : Finset (P → Fin (m+1)))
    (good : ∀ r ∈ G, Monotone r ∧ r x = r y ∧ ¬ ∃ a, (r a).val = m) :
    G.card ≤ tie49 m x y := by
  have bound (p : ↥G) (a : P) : (p.val a).val < m := by
    have notop := (good _ p.property).2.2
    have ne : (p.val a).val ≠ m := fun h => notop ⟨a,h⟩
    have := (p.val a).isLt
    omega
  let shrink (p : ↥G) (a : P) : Fin m := ⟨(p.val a).val,bound p a⟩
  rw [← Finset.card_attach]
  unfold tie49
  refine Finset.card_le_card_of_injOn shrink ?_ ?_
  · intro p _
    obtain ⟨mono,tie,_⟩ := good _ p.property
    refine Finset.mem_filter.mpr ⟨mem_timeSet.mpr ⟨?_,by simp [Comparisons]⟩,?_⟩
    · intro a b ab
      exact mono ab
    · apply Fin.ext
      change (p.val x).val = (p.val y).val
      exact congrArg Fin.val tie
  · intro p _ q _ eq
    apply Subtype.ext
    funext a
    apply Fin.ext
    have h : (shrink p a).val = (shrink q a).val := congrArg Fin.val (congrFun eq a)
    exact h

theorem tie_step49 (m : ℕ) {x y : P} (xy : ¬x ≤ y) (yx : ¬y ≤ x) :
    tie49 (m+1) x y ≤ tie49 m x y + (adjacentOrders43 x y).ncard *
      (m + Fintype.card P - 2).choose (Fintype.card P - 2) := by
  let G := (timeSet (m+1) ([] : List (P × P))).filter (fun r => r x = r y)
  let top (r : P → Fin (m+1)) := ∃ a, (r a).val = m
  have good (r : P → Fin (m+1)) (hr : r ∈ G) : Monotone r ∧ r x = r y := by
    obtain ⟨h,e⟩ := Finset.mem_filter.mp hr
    exact ⟨(mem_timeSet.mp h).1,e⟩
  have small : (G.filter (fun r => ¬top r)).card ≤ tie49 m x y := by
    apply tie_below49
    intro r hr
    obtain ⟨h,e⟩ := Finset.mem_filter.mp hr
    exact ⟨(good r h).1,(good r h).2,e⟩
  have big : (G.filter top).card ≤ (adjacentOrders43 x y).ncard *
      (m + (Fintype.card P - 1 - 1)).choose (Fintype.card P - 1 - 1) := by
    refine le_trans (tie_store49 m xy yx (G.filter top) (top_lists49 m _) ?_ ?_)
      (Nat.mul_le_mul_left _ (top_card49 m _))
    · intro r hr
      exact good r (Finset.mem_filter.mp hr).1
    · intro r hr u hu incl
      obtain ⟨a,ha⟩ := (Finset.mem_filter.mp hr).2
      obtain ⟨i,hi⟩ := incl a
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩,i,?_⟩
      rw [← hi]
      exact ha
  have card : 2 ≤ Fintype.card P := by
    have ne : x ≠ y := fun h => xy h.le
    have h := Finset.card_le_univ ({x,y} : Finset P)
    rw [Finset.card_pair ne] at h
    exact h
  have same : m + Fintype.card P - 2 = m + (Fintype.card P - 1 - 1) := by omega
  have sub : Fintype.card P - 2 = Fintype.card P - 1 - 1 := by omega
  have split : (G.filter top).card + (G.filter (fun r => ¬top r)).card = G.card :=
    @Finset.card_filter_add_card_filter_not _ G top inferInstance inferInstance
  change G.card ≤ _
  rw [same,sub,← split,add_comm (G.filter top).card]
  exact Nat.add_le_add small big

end

end FiniteOrderCorrelation

namespace FiniteOrderCorrelation

noncomputable section

open scoped Classical

variable {P : Type} [PartialOrder P] [Fintype P]

theorem weak_second49 {x y : P} (xy : ¬ x ≤ y) (yx : ¬ y ≤ x) :
    let n := Fintype.card P
    let A := (adjacentOrders43 x y).ncard
    let B := (gapTwo49 x y).ncard
    let C := (oneBasedOrders [(y,x)]).ncard
    (n-1)*(B*C) ≤ (n-1)*(A*C)+n*(A*A) := by
  have ne : x ≠ y := fun h => xy h.le
  have nn : 2 ≤ Fintype.card P := by
    have h := Finset.card_le_card (show ({x,y} : Finset P) ⊆ Finset.univ from Finset.subset_univ _)
    simpa [ne] using h
  apply transfer49 _ _ _ _ nn
  intro m _
  have hi := tie_upper49 m xy yx
  have mid := tie_step49 m xy yx
  have bound := grid_cancel49 _ _ _ _ _ _ _ (split_lower49 m xy yx)
    mid (shift_zero49 m x y) (time_lower49 m x y)
  refine bound.trans (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_))
    (Nat.mul_le_mul hi hi))
  rw [show m + Fintype.card P - 1 = m + Fintype.card P - 2 + 1 by omega]
  exact mono_choose49 _ _

end

end FiniteOrderCorrelation

namespace FiniteOrderCorrelation

noncomputable section

open scoped Classical

private theorem pad_event49 {P : Type} [PartialOrder P] [Fintype P]
    (x y : P) (R : ℕ → ℕ → Prop) :
    {f ∈ oneBasedOrders [(x,y)] | R (f x) (f y)}.ncard =
      {g ∈ oneBasedOrders [(Pad43.Label.old x,Pad43.Label.old y)] |
        R (g (.old x)) (g (.old y))}.ncard := by
  refine Set.ncard_congr (fun f _ => Pad43.extend f) ?_ ?_ ?_
  · rintro f ⟨hf,test⟩
    obtain ⟨hr,lt⟩ := (Pad43.one x y f).mp hf
    exact ⟨(Pad43.one _ _ _).mpr ⟨Pad43.extend_range hr,lt⟩,test⟩
  · intro f g _ _ e
    ext t
    exact DFunLike.congr_fun e (Pad43.Label.old t)
  · rintro g ⟨hg,test⟩
    obtain ⟨hr,lt⟩ := (Pad43.one _ _ g).mp hg
    obtain ⟨h,eq⟩ := Pad43.restrict_range hr
    exact ⟨Pad43.restrict g,⟨(Pad43.one x y _).mpr ⟨h,lt⟩,test⟩,eq⟩

private theorem scaled_second49 (k : ℕ) :
    ∀ {P : Type} [PartialOrder P] [Fintype P] {x y : P}, ¬ x ≤ y → ¬ y ≤ x →
      let d := Fintype.card P + k
      let A := (adjacentOrders43 x y).ncard
      let B := (gapTwo49 x y).ncard
      let C := (oneBasedOrders [(y,x)]).ncard
      (d-1)*(B*C) ≤ (d-1)*(A*C) + d*(A*A) := by
  induction k with
  | zero =>
    intro P _ _ x y xy yx
    exact weak_second49 xy yx
  | succ k ih =>
    intro P _ _ x y xy yx
    have a : (adjacentOrders43 x y).ncard =
        (adjacentOrders43 (Pad43.Label.old x) (Pad43.Label.old y)).ncard :=
      pad_event49 x y (fun i j => i+1 = j)
    have b : (gapTwo49 x y).ncard =
        (gapTwo49 (Pad43.Label.old x) (Pad43.Label.old y)).ncard :=
      pad_event49 x y (fun i j => i+2 = j)
    have c : (oneBasedOrders [(y,x)]).ncard =
        (oneBasedOrders [(Pad43.Label.old y,Pad43.Label.old x)]).ncard := by
      have aux {α : Type} (S : Set α) : {i ∈ S | True} = S := by ext i; simp
      have p := pad_event49 y x (fun _ _ => True)
      rw [aux,aux] at p
      exact p
    have z := ih (x := Pad43.Label.old x) (y := Pad43.Label.old y) xy yx
    have size : Fintype.card (Pad43.Label P) + k = Fintype.card P + k.succ := by
      rw [Pad43.card_label]
      omega
    rw [size,← a,← b,← c] at z
    exact z

theorem sharp_second49 {P : Type} [PartialOrder P] [Fintype P] {x y : P}
    (xy : ¬ x ≤ y) (yx : ¬ y ≤ x) :
    let A := (adjacentOrders43 x y).ncard
    let B := (gapTwo49 x y).ncard
    let C := (oneBasedOrders [(y,x)]).ncard
    C*B ≤ C*A + A*A := by
  let A := (adjacentOrders43 x y).ncard
  let B := (gapTwo49 x y).ncard
  let C := (oneBasedOrders [(y,x)]).ncard
  let d := Fintype.card P + (A*A + 2)
  have hp : (d-1)*(B*C) ≤ (d-1)*(A*C) + d*(A*A) :=
    scaled_second49 (A*A + 2) xy yx
  have big : A*A < d-1 := by unfold d; omega
  have lift : d*(A*A) = (d-1)*(A*A) + A*A := by
    calc
      d*(A*A) = (d-1+1)*(A*A) :=
        congrArg (fun i : ℕ => i*(A*A)) (show d = d-1+1 by omega)
      _ = _ := by rw [add_mul,one_mul]
  rw [lift] at hp
  change C*B ≤ C*A + A*A
  rw [Nat.mul_comm C B,Nat.mul_comm C A]
  by_contra! bad
  have lo := Nat.mul_le_mul_left (d-1) (show A*C + A*A + 1 ≤ B*C from bad)
  rw [mul_add,mul_one,mul_add] at lo
  omega

end

end FiniteOrderCorrelation

namespace MinimumFrontier

open FiniteOrderCorrelation

variable {P : Type} [PartialOrder P] [Finite P]

theorem second49 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {x y : P} (xy : ¬ x ≤ y) (yx : ¬ y ≤ x) :
    q47 F x y * prob F (fun f => f y = f x+2) ≤
      q47 F x y * b47 F x y + b47 F x y * b47 F x y := by
  classical
  let _ := Fintype.ofFinite P
  have a : {f ∈ F | f y = f x+1} = adjacentOrders43 x y := by
    ext f
    change (f ∈ F ∧ f y = f x+1) ↔ f ∈ oneBasedOrders [(x,y)] ∧ f x+1 = f y
    rw [full,Nat.card_eq_fintype_card,Pad43.one]
    constructor
    · rintro ⟨hf,h⟩
      exact ⟨⟨hf,by omega⟩,h.symm⟩
    · rintro ⟨⟨hf,_⟩,h⟩
      exact ⟨hf,h.symm⟩
  have b : {f ∈ F | f y = f x+2} = gapTwo49 x y := by
    ext f
    change (f ∈ F ∧ f y = f x+2) ↔ f ∈ oneBasedOrders [(x,y)] ∧ f x+2 = f y
    rw [full,Nat.card_eq_fintype_card,Pad43.one]
    constructor
    · rintro ⟨hf,h⟩
      exact ⟨⟨hf,by omega⟩,h.symm⟩
    · rintro ⟨⟨hf,_⟩,h⟩
      exact ⟨hf,h.symm⟩
  have c : {f ∈ F | f y < f x} = oneBasedOrders [(y,x)] := by
    ext f
    change (f ∈ F ∧ f y < f x) ↔ f ∈ oneBasedOrders [(y,x)]
    rw [full,Nat.card_eq_fintype_card,Pad43.one]
  unfold q47 b47
  rw [← adj_eq42 F full xy yx]
  unfold prob
  rw [a,b,c,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast sharp_second49 xy yx

end MinimumFrontier

namespace MinimumFrontier

open ExactOrderRank

variable {P : Type} [PartialOrder P] [Finite P]

set_option maxHeartbeats 1000000 in
theorem site49 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {x y : P} (xy : ¬ x ≤ y) (yx : ¬ y ≤ x) (cap : q47 F x y ≤ 280/1000) :
    let q := q47 F x y
    let a := b47 F x y
    let d := d47 F full x y
    let ξ := xi48 F full x y
    (d ≤ 1120/1000 → 120/1000 < a ∧ (1040/1000 ≤ d → 1560/1000 ≤ d+2*q)) ∧
    (d ≤ 1040/1000 → 183/1000 < a ∧ q-a < 87/1000 ∧ 5/2-11/2*q ≤ d) ∧
    (d ≤ 1 → q-a < 52/1000) ∧
    (d ≤ 1020/1000 → ∀ A : ℚ, A ≤ 2*(q-a)+2*ξ → A ≤ q-a+4*ξ →
      A < 172/1000 ∧ (d ≤ 1 → A < 95/1000)) := by
  dsimp only [xi48,d47,q47,b47]
  rw [← signed_gap43 F full x y]
  unfold q47 at cap
  have ne : x ≠ y := fun e => xy e.le
  have split := opposite43 F full ne
  have aq : prob F (fun f => f x = f y+1) ≤ prob F (fun f => f y < f x) := by
    apply prob_mono F full
    intro f _ h
    omega
  have moment := directed_moment43 F full ne.symm
  have rate := two_ratio49 F full (x := x) (y := y) (by linarith only [split,cap])
  have second := second49 F full xy yx
  unfold q47 b47 at second
  have p25 : 5*(1-prob F (fun f => f y < f x)) ≤
      2*directedGap43 F full x y + 4*prob F (fun f => f x = f y+1) := by
    linarith only [new_pressure44 F full xy yx (bounds_swaps44 F full xy),split]
  have p3 : 3*(1-prob F (fun f => f y < f x)) ≤
      directedGap43 F full x y + 2*prob F (fun f => f x = f y+1) +
        prob F (fun f => f y = f x+2) := by
    linarith only [three_tails43 F full x y,adj_eq42 F full xy yx,split]
  have p4 : 4*(1-prob F (fun f => f y < f x)) ≤
      directedGap43 F full x y + 3*prob F (fun f => f x = f y+1) +
        4*prob F (fun f => f y = f x+2) := by
    linarith only [fourTails44 F full x y,gap_three44 F full xy,adj_eq42 F full xy yx,split]
  have pos : directedGap43 F full x y - directedGap43 F full y x ≤ 1120/1000 →
      0 < prob F (fun f => f x = f y+1) := by
    intro upper
    linarith only [pressure44 F full xy yx,split,cap,rate,upper]
  refine ⟨?_,?_,?_,?_⟩
  · intro upper
    have ap := pos upper
    exact outside_scalar49 _ _ _ _ _ (ap.trans_le aq) cap ap aq moment rate p25 p3 p4 second upper
  · intro upper
    have ap := pos (by linarith only [upper])
    exact near_scalar49 _ _ _ _ _ (ap.trans_le aq) cap ap aq moment rate p25 p3 p4 second upper
  · intro upper
    have ap := pos (by linarith only [upper])
    exact short_scalar49 _ _ _ _ _ (ap.trans_le aq) cap ap aq moment rate p25 p3 p4 second upper
  · intro upper A h1 h2
    have ap := pos (by linarith only [upper])
    exact neutral_scalar49 _ _ _ _ _ (ap.trans_le aq) cap ap aq moment rate p25 p3 p4 second
      upper A h1 h2

end MinimumFrontier

namespace MinimumFrontier

open ExactOrderRank

open scoped Classical

variable {P : Type} [PartialOrder P] [Finite P]

def near49 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P)) (x y : P) :=
  ¬x ≤ y ∧ d47 F full x y ≤ 1040/1000

theorem neutral_left49 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {x y z : P} (xy : ¬ x ≤ y) (yx : ¬ y ≤ x) (xz : ¬ x ≤ z) (zx : ¬ z ≤ x)
    (yz : ¬ y ≤ z) (zy : ¬ z ≤ y)
    (cap : q47 F x y ≤ 280/1000) (near : d47 F full x y ≤ 1020/1000) :
    b47 F z x < 172/1000 ∧ (d47 F full x y ≤ 1 → b47 F z x < 95/1000) := by
  obtain ⟨a,b⟩ := neutral_bounds48 F full xy yx xz zx yz zy
  exact (site49 F full xy yx cap).2.2.2 near _ a b

theorem neutral_right49 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {x y z : P} (xy : ¬ x ≤ y) (yx : ¬ y ≤ x) (xz : ¬ x ≤ z) (zx : ¬ z ≤ x)
    (yz : ¬ y ≤ z) (zy : ¬ z ≤ y)
    (cap : q47 F x y ≤ 280/1000) (near : d47 F full x y ≤ 1020/1000) :
    b47 F y z < 172/1000 ∧ (d47 F full x y ≤ 1 → b47 F y z < 95/1000) := by
  let G := {g : Pᵒᵈ →o ℕ | Set.range g = Set.Icc 1 (Nat.card Pᵒᵈ)}
  have gf : ∀ g, g ∈ G ↔ Set.range g = Set.Icc 1 (Nat.card Pᵒᵈ) := fun _ => Iff.rfl
  let t : P → Pᵒᵈ := OrderDual.toDual
  have size : G.ncard = F.ncard := reverse_size44 F full
  have qeq : q47 G (t y) (t x) = q47 F x y := by
    have e : {f ∈ F | f y < f x}.ncard = {g ∈ G | g (t x) < g (t y)}.ncard :=
      reverse_count F full (fun f => f y < f x) (fun g => g (t x) < g (t y))
        (fun f hf => (reverse_order ((full f).mp hf) x y).symm)
    unfold q47 prob
    rw [size,← e]
  have beq : b47 G (t z) (t y) = b47 F y z := by
    have e : {f ∈ F | f y = f z+1}.ncard = {g ∈ G | g (t z) = g (t y)+1}.ncard := by
      apply reverse_count F full (fun f => f y = f z+1) (fun g => g (t z) = g (t y)+1)
      intro f hf
      change f y = f z+1 ↔ Nat.card P + 1 - f z = Nat.card P + 1 - f y + 1
      have u := (in_bounds ((full f).mp hf) y).2
      have v := (in_bounds ((full f).mp hf) z).2
      omega
    unfold b47 prob
    rw [size,← e]
  have deq : d47 G gf (t y) (t x) = d47 F full x y := by
    have e (u : P) : rankMass42 F full u + rankMass42 G gf (t u) =
        ((Nat.card P : ℚ)+1)*F.ncard := reverse_mass44 F full u
    unfold d47
    rw [size,show rankMass42 G gf (t x) - rankMass42 G gf (t y) =
      rankMass42 F full y - rankMass42 F full x by linarith only [e x,e y]]
  have h := neutral_left49 G gf (x := t y) (y := t x) (z := t z)
    xy yx zy yz zx xz (qeq.trans_le cap) (deq.trans_le near)
  rw [beq,deq] at h
  exact h

end MinimumFrontier

namespace MinimumFrontier

open ExactOrderRank

open scoped Classical

variable {P : Type} [PartialOrder P] [Finite P]

theorem near_bound49 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {x y : P} (forward : Ahead F x y)
    (cap : q47 F x y ≤ 280/1000) (near : near49 F full x y) :
    183/1000 < b47 F x y ∧ q47 F x y - b47 F x y < 87/1000 := by
  have h := (site49 F full near.1 (not_back47 F full forward) cap).2.1 near.2
  exact ⟨h.1,h.2.1⟩

set_option maxHeartbeats 1000000 in
theorem adjacent_payment49 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {w : ℕ → P} {n : ℕ} (ord : order47 F w n)
    (cap : ∀ i, i < n → q47 F (w i) (w (i+1)) ≤ 280/1000)
    (i : ℕ) (hi : i < n) (cmp : w i < w (i+1)) :
    (if 0 < i ∧ near49 F full (w (i-1)) (w (i-1+1))
      then q47 F (w (i-1)) (w (i-1+1)) else 0) +
    (if i+1 < n ∧ near49 F full (w (i+1)) (w (i+1+1))
      then q47 F (w (i+1)) (w (i+1+1)) else 0) ≤
    d47 F full (w i) (w (i+1)) - 1 := by
  have ne (j k : ℕ) (jk : j < k) (kn : k ≤ n) : w j ≠ w k :=
    fun h => not_back47 F full (ord j k jk kn) h.ge
  by_cases high : 1560/1000 ≤ d47 F full (w i) (w (i+1))
  · split_ifs with a b b
    · linarith only [high,cap (i-1) (by omega),cap (i+1) b.1]
    · linarith only [high,cap (i-1) (by omega)]
    · linarith only [high,cap (i+1) b.1]
    · linarith only [high]
  have prev : 0 < i ∧ near49 F full (w (i-1)) (w (i-1+1)) →
      w (i-1) ≠ w i ∧ w (i-1) ≠ w (i+1) ∧ w (i-1) < w (i+1) := by
    rintro ⟨ipos,h⟩
    have eq : i-1+1=i := by omega
    have low := (near_bound49 F full (ord (i-1) (i-1+1) (by omega) (by omega))
      (cap (i-1) (by omega)) h).2
    rw [eq] at h low
    refine ⟨ne (i-1) i (by omega) (by omega),ne (i-1) (i+1) (by omega) (by omega),?_⟩
    have bound := right_reversal48 F full cmp low
    refine force_comparison48 F full (ord (i-1) (i+1) (by omega) (by omega))
      (D := 2600/1000) bound (by norm_num) ?_ (by norm_num) (by norm_num)
    rw [gap_add47 F full (w (i-1)) (w i) (w (i+1))]
    linarith only [high,h.2]
  have next : i+1 < n ∧ near49 F full (w (i+1)) (w (i+1+1)) →
      w (i+1+1) ≠ w i ∧ w (i+1+1) ≠ w (i+1) ∧ w i < w (i+1+1) := by
    rintro ⟨hn,h⟩
    have low := (near_bound49 F full (ord (i+1) (i+1+1) (by omega) (by omega))
      (cap (i+1) hn) h).2
    refine ⟨(ne i (i+1+1) (by omega) (by omega)).symm,
      (ne (i+1) (i+1+1) (by omega) (by omega)).symm,?_⟩
    have bound := left_reversal48 F full cmp low
    refine force_comparison48 F full (ord i (i+1+1) (by omega) (by omega))
      (D := 2600/1000) bound (by norm_num) ?_ (by norm_num) (by norm_num)
    rw [gap_add47 F full (w i) (w (i+1)) (w (i+1+1))]
    linarith only [high,h.2]
  split_ifs with a b b
  · have k := between47 F full (a := w (i-1)) (b := w (i+1+1)) cmp
      (.inr (prev a)) (.inr (next b)) (ne (i-1) (i+1+1) (by omega) b.1)
    rw [Nat.sub_add_cancel a.1]
    linarith only [k]
  · have k := between47 F full (a := w (i-1)) (b := w (i+1)) cmp
      (.inr (prev a)) (.inl rfl) (prev a).2.1
    rw [Nat.sub_add_cancel a.1]
    rw [qrefl47] at k
    linarith only [k]
  · have k := between47 F full (a := w i) (b := w (i+1+1)) cmp
      (.inl rfl) (.inr (next b)) (next b).1.symm
    rw [qrefl47] at k
    linarith only [k]
  · have k := between47 F full (a := w i) (b := w (i+1)) cmp
      (.inl rfl) (.inl rfl) cmp.ne
    rw [qrefl47,qrefl47] at k
    linarith only [k]

end MinimumFrontier

namespace MinimumFrontier

open ExactOrderRank

open scoped Classical

variable {P : Type} [PartialOrder P] [Finite P]

private theorem first49 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {x y z : P} (xy : Ahead F x y) (xz : Ahead F x z)
    (cap : q47 F x y ≤ 280/1000) (inc : ¬x ≤ y)
    (short : d47 F full x y ≤ 1) (yz : y < z) (bound : d47 F full y z ≤ 2120/1000) :
    x < z := by
  have low := (site49 F full inc (not_back47 F full xy) cap).2.2.1 short
  have small := right_reversal48 F full yz low
  refine force_comparison48 F full xz (D := 3120/1000)
    small (by norm_num) ?_ (by norm_num) (by norm_num)
  rw [gap_add47 F full x y z]
  linarith only [short,bound]

private theorem last49 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {x y z : P} (yz : Ahead F y z) (xz : Ahead F x z)
    (cap : q47 F y z ≤ 280/1000) (inc : ¬y ≤ z)
    (short : d47 F full y z ≤ 1) (xy : x < y) (bound : d47 F full x y ≤ 2120/1000) :
    x < z := by
  have low := (site49 F full inc (not_back47 F full yz) cap).2.2.1 short
  have small := left_reversal48 F full xy low
  refine force_comparison48 F full xz (D := 3120/1000)
    small (by norm_num) ?_ (by norm_num) (by norm_num)
  rw [gap_add47 F full x y z]
  linarith only [short,bound]

set_option maxHeartbeats 1500000 in
theorem stretch49 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {w : ℕ → P} {n l r : ℕ} (ord : order47 F w n)
    (cap : ∀ i, i < n → q47 F (w i) (w (i+1)) ≤ 280/1000)
    (wide : l+2 ≤ r) (rn : r ≤ n)
    (run : ∀ i, l ≤ i → i < r → near49 F full (w i) (w (i+1)))
    (light : ∀ i, l ≤ i → i+2 ≤ r → d47 F full (w i) (w (i+1)) ≤ 1020/1000 ∨
        d47 F full (w (i+1)) (w (i+2)) ≤ 1020/1000)
    (a : d47 F full (w l) (w (l+1)) ≤ 1)
    (b : d47 F full (w (r-1)) (w r) ≤ 1)
    (pre : 0 < l → ¬ w (l-1) < w l → d47 F full (w (l-1)) (w l) ≤ 1120/1000)
    (post : r < n → ¬ w r < w (r+1) → d47 F full (w r) (w (r+1)) ≤ 1120/1000) :
    (r : ℚ) - l - q47 F (w l) (w (l+1)) - q47 F (w (r-1)) (w r) +
      (if 0 < l then q47 F (w (l-1)) (w l) else 0) +
      (if r < n then q47 F (w r) (w (r+1)) else 0) ≤
      d47 F full (w l) (w r) := by
  have back (i j : ℕ) (ij : i < j) (jn : j ≤ n) :=
    not_back47 F full (ord i j ij jn)
  have two (i : ℕ) (li : l ≤ i) (ir : i+2 ≤ r) : w i < w (i+2) := by
    have u := run i li (by omega)
    have v := run (i+1) (by omega) (by omega)
    have no := back i (i+2) (by omega) (by omega)
    apply lt_of_le_not_ge _ no
    by_contra bad
    rcases light i li ir with ui|vi
    · have small := (neutral_right49 F full u.1 (back i (i+1) (by omega) (by omega))
        bad no v.1 (back (i+1) (i+2) (by omega) (by omega)) (cap i (by omega)) ui).1
      have big := (near_bound49 F full (ord (i+1) (i+2) (by omega) (by omega))
        (cap (i+1) (by omega)) v).1
      linarith only [small,big]
    have small := (neutral_left49 F full v.1 (back (i+1) (i+2) (by omega) (by omega))
      (back i (i+1) (by omega) (by omega)) u.1 no bad (cap (i+1) (by omega)) vi).1
    have big := (near_bound49 F full (ord i (i+1) (by omega) (by omega))
      (cap i (by omega)) u).1
    linarith only [small,big]
  have nl := run l le_rfl (by omega)
  have nr := run (r-1) (by omega) (by omega)
  have cr := cap (r-1) (by omega)
  rw [show r-1+1 = r by omega] at nr cr
  have left3 (h : l+3 ≤ r) : w l < w (l+3) := by
    refine first49 F full (ord l (l+1) (by omega) (by omega))
      (ord l (l+3) (by omega) (by omega)) (cap l (by omega)) nl.1 a
      (two (l+1) (by omega) h) ?_
    rw [gap_add47 F full (w (l+1)) (w (l+2))]
    linarith only [(run (l+1) (by omega) (by omega)).2,(run (l+2) (by omega) (by omega)).2]
  have right3 (h : l+3 ≤ r) : w (r-3) < w r := by
    have u := two (r-3) (by omega) (by omega)
    rw [show r-3+2 = r-1 by omega] at u
    refine last49 F full (ord (r-1) r (by omega) rn) (ord (r-3) r (by omega) rn)
      cr nr.1 b u ?_
    have t := (run (r-3) (by omega) (by omega)).2
    have s := (run (r-2) (by omega) (by omega)).2
    rw [show r-3+1 = r-2 by omega] at t
    rw [show r-2+1 = r-1 by omega] at s
    rw [gap_add47 F full (w (r-3)) (w (r-2))]
    linarith only [t,s]
  obtain ⟨left,right⟩ := ends48 w l r two left3 right3
  refine long48 F full ord wide rn left right ?_ ?_
  · intro hl
    by_cases he : w (l-1) < w l
    · exact he.trans (left r wide le_rfl)
    have long := pre hl he
    have bl := back (l-1) l (by omega) (by omega)
    have il : ¬w (l-1) ≤ w l := fun e => he (lt_of_le_not_ge e bl)
    have cl := cap (l-1) (by omega)
    rw [show l-1+1 = l by omega] at cl
    have u : w (l-1) < w (l+1) := by
      have no := back (l-1) (l+1) (by omega) (by omega)
      apply lt_of_le_not_ge _ no
      by_contra bad
      have small := (neutral_left49 F full nl.1 (back l (l+1) (by omega) (by omega))
        bl il no bad (cap l (by omega)) (by linarith only [a])).2 a
      have big := ((site49 F full il bl cl).1 long).1
      linarith only [small,big]
    by_cases far : l+3 ≤ r
    · exact u.trans (right (l+1) (by omega) far)
    have e : l+1 = r-1 := by omega
    rw [e] at u
    refine last49 F full (ord (r-1) r (by omega) rn) (ord (l-1) r (by omega) rn)
      cr nr.1 b u ?_
    rw [gap_add47 F full (w (l-1)) (w l),← e]
    linarith only [long,a]
  · intro hr
    by_cases he : w r < w (r+1)
    · exact (left r wide le_rfl).trans he
    have long := post hr he
    have br := back r (r+1) (by omega) hr
    have ir : ¬w r ≤ w (r+1) := fun e => he (lt_of_le_not_ge e br)
    have u : w (r-1) < w (r+1) := by
      have no := back (r-1) (r+1) (by omega) hr
      apply lt_of_le_not_ge _ no
      by_contra bad
      have small := (neutral_right49 F full nr.1 (back (r-1) r (by omega) rn)
        bad no ir br cr (by linarith only [b])).2 b
      have big := ((site49 F full ir br (cap r hr)).1 long).1
      linarith only [small,big]
    by_cases far : l+3 ≤ r
    · exact (left (r-1) (by omega) (by omega)).trans u
    have e : l+1 = r-1 := by omega
    rw [← e] at u
    refine first49 F full (ord l (l+1) (by omega) (by omega))
      (ord l (r+1) (by omega) hr) (cap l (by omega)) nl.1 a u ?_
    rw [gap_add47 F full (w (l+1)) (w r),e]
    linarith only [long,b]

end MinimumFrontier

namespace MinimumFrontier

open ExactOrderRank

open scoped Classical

variable {P : Type} [PartialOrder P] [Finite P]

set_option maxHeartbeats 1200000 in
theorem segment_bound49 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {w : ℕ → P} {n : ℕ} (hn : 0 < n) (ord : order47 F w n)
    (cap : ∀ i, i < n → q47 F (w i) (w (i+1)) ≤ 280/1000) :
    (n : ℚ) - d47 F full (w 0) (w n) ≤ 560/1000 := by
  let _ := Fintype.ofFinite P
  let e (i : ℕ) := (rankMass42 F full (w i) / F.ncard) - (i : ℚ)
  let g (i : ℕ) := d47 F full (w i) (w (i+1)) - 1
  let q (i : ℕ) := q47 F (w i) (w (i+1))
  let near (i : ℕ) := near49 F full (w i) (w (i+1))
  let cmp (i : ℕ) := w i < w (i+1)
  have diff (i j : ℕ) : e j - e i = d47 F full (w i) (w j) - ((j : ℚ)-i) := by
    unfold e d47
    rw [sub_div]
    ring
  have before (i : ℕ) (h : i < n) := ord i (i+1) (by omega) h
  have sum : e 0 - e n ≤ 560/1000 := by
    have bound (i : ℕ) (h : i < n) (nearby : near i) :
        5/2-11/2*q i ≤ g i+1 := by
      have u := ((site49 F full nearby.1 (not_back47 F full (before i h))
        (cap i h)).2.1 nearby.2).2.2
      unfold q g
      linarith only [u]
    refine le_trans (account49 n hn (280/1000) (40/1000) (40/1000) (120/1000)
      (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
      e g q near cmp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) (by norm_num)
    · intro i _
      rw [diff,Nat.cast_add,Nat.cast_one]
      unfold g
      ring
    · intro i h
      by_cases close : near i
      · have v : q i ≤ 280/1000 := cap i h
        linarith only [v,bound i h close]
      by_cases c : w i ≤ w (i+1)
      · have u := comparable_rank42 F full (lt_of_le_not_ge c (not_back47 F full (before i h)))
        have p : 0 < (F.ncard : ℚ) := by exact_mod_cast order_family_positive F full
        have b : 1 ≤ d47 F full (w i) (w (i+1)) := by
          rw [d47,le_div_iff₀ p]
          linarith only [u]
        unfold g
        linarith only [b]
      have far : 1040/1000 < d47 F full (w i) (w (i+1)) :=
        lt_of_not_ge fun le => close ⟨c,le⟩
      unfold g
      linarith only [far]
    · intro i h
      exact ⟨by unfold q q47 prob; positivity,cap i h⟩
    · intro i h close
      have a := (near_bound49 F full (before i h) (cap i h) close).1
      unfold q
      linarith only [a,b_le_q47 F full (w i) (w (i+1))]
    · intro i _ close
      unfold g
      linarith only [close.2]
    · intro i h far inc
      have ny := not_back47 F full (before i h)
      have nx : ¬w i ≤ w (i+1) := fun h => inc (lt_of_le_not_ge h ny)
      have long : 1040/1000 < d47 F full (w i) (w (i+1)) :=
        lt_of_not_ge fun le => far ⟨nx,le⟩
      unfold g q
      refine ⟨by linarith only [long],?_⟩
      intro small
      have bd := ((site49 F full nx ny (cap i h)).1 (by linarith only [small])).2 long.le
      linarith only [bd]
    · intro i h comp
      exact adjacent_payment49 F full ord cap i h comp
    · intro i h close hi
      linarith only [hi,bound i h close]
    · intro i h close _
      have v : q i ≤ 280/1000 := cap i h
      linarith only [v,bound i h close]
    · intro i h close high
      linarith only [high,bound i h close]
    · intro l r wide rn run cuts a b pre post
      have rp : r-1+1 = r := by omega
      have lp : 0 < l → l-1+1 = l := by omega
      unfold g at a b pre post
      unfold cmp at pre post
      rw [rp] at b
      have light (i : ℕ) (li : l ≤ i) (ir : i+2 ≤ r) :
          d47 F full (w i) (w (i+1)) ≤ 1020/1000 ∨ d47 F full (w (i+1)) (w (i+2)) ≤ 1020/1000 := by
        rcases cuts i li ir with u|u
        · left
          unfold g at u
          linarith only [u]
        · right
          unfold g at u
          linarith only [u]
      have both := stretch49 F full ord cap wide rn run light
        (by linarith only [a]) (by linarith only [b])
        (by
          intro hl inc
          have h := pre hl
          rw [lp hl] at h
          linarith only [h inc])
        (by intro hr inc; linarith only [post hr inc])
      rw [diff]
      unfold q
      rw [rp]
      by_cases p : 0 < l
      · rw [if_pos p,lp p]
        rw [if_pos p] at both
        linarith only [both]
      rw [if_neg p]
      rw [if_neg p] at both
      linarith only [both]
  have d := diff 0 n
  rw [Nat.cast_zero,sub_zero] at d
  linarith only [sum,d]

end MinimumFrontier

namespace MinimumFrontier

variable {P : Type} [PartialOrder P] [Finite P]

theorem consecutive49 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (no : ¬HasBalance F) (nt : ¬Std.Total (α := P) (· ≤ ·)) :
    ∃ x y, Next41 F x y ∧ 280/1000 < q47 F x y := by
  let _ := Fintype.ofFinite P
  by_contra fail
  have cap : ∀ a b, Next41 F a b → prob F (fun f => f b < f a) ≤ 280/1000 :=
    fun a b ab => le_of_not_gt fun h => fail ⟨a,b,ab,h⟩
  obtain ⟨x,y,step,xy,yx,_,up,later,_,_⟩ := short_pair43 F full no nt
  obtain ⟨u,_,ux,left⟩ := gain48 F full no nt (show (280:ℚ)/1000 ≤ 1/3 by norm_num)
    cap step xy (crossing_left44 F full no step xy yx (later y step.1))
  obtain ⟨v,yv,_,right⟩ := gain_right48 F full no nt (show (280:ℚ)/1000 ≤ 1/3 by norm_num)
    cap step xy (crossing_right44 F full no step xy yx up.le)
  have uv := ux.trans_lt ((score_lt42 F full no step.1).trans_le yv)
  obtain ⟨w,n,hn,wu,wv,count,ord,steps⟩ := list_segment47 F full no uv
  have bd := segment_bound49 F full hn ord (fun i h => cap _ _ (steps i h))
  rw [wu,wv] at bd
  have pos : 0 < (F.ncard : ℚ) := by exact_mod_cast order_family_positive F full
  have low : (n : ℚ) - 560/1000 ≤ d47 F full u v := by linarith only [bd]
  rw [d47,le_div_iff₀ pos] at low
  rw [count,Nat.cast_add] at right
  linarith only [left,right,low,pos]

end MinimumFrontier

namespace MinimumFrontier

open ExactOrderRank

variable {P : Type} [PartialOrder P] [Finite P]

set_option maxHeartbeats 4000000 in
theorem gap_four50 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {x y : P} (xy : ¬ x ≤ y) :
    prob F (fun f => f y = f x + 4) ≤ 2 * prob F (fun f => f y = f x + 3) := by
  classical
  let G := fun f : P →o ℕ => f y = f x + 4
  let H := fun f : P →o ℕ => f y = f x + 3
  let L := fun f : P →o ℕ => ∃ p, f p = f x + 1 ∧ x ≤ p
  let R := fun f : P →o ℕ => ∃ p, f p = f x + 3 ∧ p ≤ y
  let A := fun f => G f ∧ ¬ L f
  let B := fun f => G f ∧ ¬ R f
  let hard := fun f => G f ∧ L f ∧ R f
  let easy := fun f => G f ∧ ¬ L f ∧ ¬ R f
  let onlyRight := fun f => G f ∧ L f ∧ ¬ R f
  have a : prob F A ≤ prob F H := by
    apply shiftEvent44 F full A H (fun f => f x) (fun g => g x - 1)
    · intro f hf h
      have e : f y = f x + 4 := h.1
      have r := (full f).mp hf
      have top := (in_bounds r y).2
      have mem : f x + 1 ∈ Set.range f := by rw [r]; exact ⟨by omega, by omega⟩
      obtain ⟨p,hp⟩ := mem
      exact ⟨x,p,rfl,hp,fun xp => h.2 ⟨p,hp,xp⟩⟩
    intro f _ h g _ move
    have e : f y = f x + 4 := h.1
    change g x - 1 = f x ∧ g y = g x + 3
    rw [move x,move y]
    unfold slide36
    split_ifs <;> omega
  have b : prob F B ≤ prob F H := by
    apply shiftEvent44 F full B H (fun f => f x + 3) (fun g => g x + 3)
    · intro f hf h
      have e : f y = f x + 4 := h.1
      have r := (full f).mp hf
      have top := (in_bounds r y).2
      have mem : f x + 3 ∈ Set.range f := by rw [r]; exact ⟨by omega, by omega⟩
      obtain ⟨p,hp⟩ := mem
      exact ⟨p,y,hp,e,fun py => h.2 ⟨p,hp,py⟩⟩
    intro f _ h g _ move
    have e : f y = f x + 4 := h.1
    change g x + 3 = f x + 3 ∧ g y = g x + 3
    rw [move x,move y]
    unfold slide36
    split_ifs <;> omega
  let M := fun f : P →o ℕ => ∃ z, f z = f x + 2 ∧ z ≤ y
  let X := fun f => hard f ∧ M f
  let Y := fun f => hard f ∧ ¬ M f
  let K := fun f => easy f ∧ M f
  let J := fun f => easy f ∧ ¬ M f
  let D := fun f => G f ∧ ¬ L f ∧ (∃ p, f p = f x + 2 ∧ x ≤ p) ∧ R f
  let E := fun f => G f ∧ L f ∧ M f ∧ ¬ R f
  have midpos (f : P →o ℕ) (hf : f ∈ F) (h : G f) : ∃ z, f z = f x + 2 := by
    have r := (full f).mp hf
    have top := (in_bounds r y).2
    change f y = f x + 4 at h
    exact show f x + 2 ∈ Set.range f from by rw [r]; exact ⟨by omega, by omega⟩
  have left1 : prob F X ≤ prob F D := by
    apply shiftEvent44 F full X D (fun f => f x+1) (fun g => g x+1)
    · rintro f _ ⟨⟨_,⟨p,hp,xp⟩,_⟩,⟨z,hz,zy⟩⟩
      exact ⟨p,z,hp,hz,fun pz => xy (xp.trans (pz.trans zy))⟩
    rintro f _ ⟨⟨e,⟨p,hp,xp⟩,⟨q,hq,qy⟩⟩,⟨z,hz,zy⟩⟩ g hg move
    change f y = f x + 4 at e
    have gx : g x = f x := by rw [move]; unfold slide36; split_ifs <;> omega
    have gy : g y = f y := by rw [move]; unfold slide36; split_ifs <;> omega
    have gp : g p = f x + 2 := by rw [move]; unfold slide36; split_ifs; omega
    have gz : g z = f x + 1 := by rw [move]; unfold slide36; split_ifs <;> omega
    have gq : g q = f x + 3 := by rw [move]; unfold slide36; split_ifs <;> omega
    refine ⟨by omega,show g y = g x + 4 by omega,?_,⟨p,by omega,xp⟩,q,by omega,qy⟩
    rintro ⟨s,hs,xs⟩
    have sz : s = z := range_injective ((full g).mp hg) (by omega)
    exact xy (xs.trans (sz.le.trans zy))
  have left2 : prob F D ≤ prob F K := by
    apply shiftEvent44 F full D K (fun f => f x+2) (fun g => g x+2)
    · rintro f _ ⟨_,_,⟨p,hp,xp⟩,⟨q,hq,qy⟩⟩
      exact ⟨p,q,hp,hq,fun pq => xy (xp.trans (pq.trans qy))⟩
    rintro f _ ⟨e,nl,⟨p,hp,xp⟩,⟨q,hq,qy⟩⟩ g hg move
    change f y = f x + 4 at e
    have gx : g x = f x := by rw [move]; unfold slide36; split_ifs <;> omega
    have gy : g y = f y := by rw [move]; unfold slide36; split_ifs <;> omega
    have gp : g p = f x + 3 := by rw [move]; unfold slide36; split_ifs; omega
    have gq : g q = f x + 2 := by rw [move]; unfold slide36; split_ifs <;> omega
    refine ⟨by omega,⟨show g y = g x + 4 by omega,?_,?_⟩,q,by omega,qy⟩
    · rintro ⟨s,hs,xs⟩
      refine nl ⟨s,?_,xs⟩
      rw [move] at hs
      unfold slide36 at hs
      split_ifs at hs <;> omega
    · rintro ⟨s,hs,sy⟩
      have ps : p = s := range_injective ((full g).mp hg) (by omega)
      exact xy (xp.trans (ps.le.trans sy))
  have right1 : prob F Y ≤ prob F E := by
    apply shiftEvent44 F full Y E (fun f => f x+2) (fun g => g x+2)
    · rintro f hf ⟨⟨e,_,⟨q,hq,qy⟩⟩,nm⟩
      obtain ⟨z,hz⟩ := midpos f hf e
      exact ⟨z,q,hz,hq,fun zq => nm ⟨z,hz,zq.trans qy⟩⟩
    rintro f hf ⟨⟨e,⟨p,hp,xp⟩,⟨q,hq,qy⟩⟩,nm⟩ g hg move
    obtain ⟨z,hz⟩ := midpos f hf e
    change f y = f x + 4 at e
    have gx : g x = f x := by rw [move]; unfold slide36; split_ifs <;> omega
    have gy : g y = f y := by rw [move]; unfold slide36; split_ifs <;> omega
    have gp : g p = f x + 1 := by rw [move]; unfold slide36; split_ifs <;> omega
    have gq : g q = f x + 2 := by rw [move]; unfold slide36; split_ifs <;> omega
    have gz : g z = f x + 3 := by rw [move]; unfold slide36; split_ifs; omega
    refine ⟨by omega,show g y = g x + 4 by omega,⟨p,by omega,xp⟩,⟨q,by omega,qy⟩,?_⟩
    rintro ⟨s,hs,sy⟩
    have zs : z = s := range_injective ((full g).mp hg) (by omega)
    exact nm ⟨z,hz,zs.le.trans sy⟩
  have right2 : prob F E ≤ prob F J := by
    apply shiftEvent44 F full E J (fun f => f x+1) (fun g => g x+1)
    · rintro f _ ⟨_,⟨p,hp,xp⟩,⟨q,hq,qy⟩,_⟩
      exact ⟨p,q,hp,hq,fun pq => xy (xp.trans (pq.trans qy))⟩
    rintro f _ ⟨e,⟨p,hp,xp⟩,⟨q,hq,qy⟩,nr⟩ g hg move
    change f y = f x + 4 at e
    have gx : g x = f x := by rw [move]; unfold slide36; split_ifs <;> omega
    have gy : g y = f y := by rw [move]; unfold slide36; split_ifs <;> omega
    have gp : g p = f x + 2 := by rw [move]; unfold slide36; split_ifs; omega
    have gq : g q = f x + 1 := by rw [move]; unfold slide36; split_ifs <;> omega
    refine ⟨by omega,⟨show g y = g x + 4 by omega,?_,?_⟩,?_⟩
    · rintro ⟨s,hs,xs⟩
      have sq : s = q := range_injective ((full g).mp hg) (by omega)
      exact xy (xs.trans (sq.le.trans qy))
    · rintro ⟨s,hs,sy⟩
      refine nr ⟨s,?_,sy⟩
      rw [move] at hs
      unfold slide36 at hs
      split_ifs at hs <;> omega
    · rintro ⟨s,hs,sy⟩
      have ps : p = s := range_injective ((full g).mp hg) (by omega)
      exact xy (xp.trans (ps.le.trans sy))
  have c : prob F hard ≤ prob F easy := by
    have hs : prob F X + prob F Y = prob F hard := by
      apply prob_add F full
      · exact fun _ _ h k => k.2 h.2
      intro f _
      by_cases m : M f <;> simp [X,Y,m]
    have es : prob F K + prob F J = prob F easy := by
      apply prob_add F full
      · exact fun _ _ h k => k.2 h.2
      intro f _
      by_cases m : M f <;> simp [K,J,m]
    linarith only [hs,es,left1,left2,right1,right2]
  have splitR : prob F easy + prob F onlyRight = prob F B := by
    apply prob_add F full
    · intro f _ h k
      exact h.2.1 k.2.1
    intro f _
    by_cases h : L f <;> simp [easy, onlyRight, B, h]
  have splitL : prob F hard + prob F onlyRight = prob F (fun f => G f ∧ L f) := by
    apply prob_add F full
    · intro f _ h k
      exact k.2.2 h.2.2
    intro f _
    by_cases h : R f <;> simp [hard, onlyRight, h]
  have total : prob F A + prob F (fun f => G f ∧ L f) = prob F G := by
    apply prob_add F full
    · intro f _ h k
      exact h.2 k.2
    intro f _
    by_cases h : L f <;> simp [A,h]
  change prob F G ≤ 2 * prob F H
  linarith only [a,b,c,splitR,splitL,total]

private theorem fiveTails50 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P)) (x y : P) :
    5 * prob F (fun f => f x < f y) ≤ directedGap43 F full x y +
      4 * prob F (fun f => f y = f x+1) + 3 * prob F (fun f => f y = f x+2) +
      2 * prob F (fun f => f y = f x+3) + prob F (fun f => f y = f x+4) := by
  let S := (family_finite F full).toFinset
  have le : ∀ f ∈ S, 5 * (if f x < f y then (1 : ℚ) else 0) ≤
      ((f y - f x : ℕ) : ℚ) + 4 * (if f y = f x+1 then (1 : ℚ) else 0) +
      3 * (if f y = f x+2 then (1 : ℚ) else 0) +
      2 * (if f y = f x+3 then (1 : ℚ) else 0) +
      (if f y = f x+4 then (1 : ℚ) else 0) := by
    intro f _
    by_cases h : f x < f y
    · rw [if_pos h]
      by_cases a : f y = f x+1
      · rw [if_pos a,if_neg (show f y ≠ f x+2 by omega),
          if_neg (show f y ≠ f x+3 by omega),if_neg (show f y ≠ f x+4 by omega),
          show f y - f x = 1 by omega]
        norm_num
      rw [if_neg a]
      by_cases b : f y = f x+2
      · rw [if_pos b,if_neg (show f y ≠ f x+3 by omega),
          if_neg (show f y ≠ f x+4 by omega),show f y - f x = 2 by omega]
        norm_num
      rw [if_neg b]
      by_cases c : f y = f x+3
      · rw [if_pos c,if_neg (show f y ≠ f x+4 by omega),show f y - f x = 3 by omega]
        norm_num
      rw [if_neg c]
      by_cases d : f y = f x+4
      · rw [if_pos d,show f y - f x = 4 by omega]
        norm_num
      rw [if_neg d]
      have p : (5 : ℚ) ≤ ((f y - f x : ℕ) : ℚ) := by
        exact_mod_cast (show 5 ≤ f y - f x by omega)
      linarith only [p]
    rw [if_neg h,if_neg (show f y ≠ f x+1 by omega),if_neg (show f y ≠ f x+2 by omega),
      if_neg (show f y ≠ f x+3 by omega),if_neg (show f y ≠ f x+4 by omega)]
    simp
  have total := Finset.sum_le_sum le
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    ← Finset.mul_sum] at total
  rw [← hit_eq43 F full (fun f => f x < f y),← hit_eq43 F full (fun f => f y = f x+1),
    ← hit_eq43 F full (fun f => f y = f x+2),← hit_eq43 F full (fun f => f y = f x+3),
    ← hit_eq43 F full (fun f => f y = f x+4),
    directedGap43,← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,
    ← add_div,← add_div,← add_div,← add_div]
  exact div_le_div_of_nonneg_right total (by positivity)

theorem half_scalar50 (q a r s b : ℚ)
    (qp : 0 < q) (cap : q ≤ 1/3) (ap : 0 < a) (aq : a ≤ q)
    (moment : r*a ≤ q*q) (rate : 129*r ≤ 100*s)
    (p25 : 5*(1-q) ≤ 2*s+4*a) (p3 : 3*(1-q) ≤ s+2*a+b)
    (p4 : 4*(1-q) ≤ s+3*a+4*b) (p5 : 5*(1-q) ≤ s+4*a+11*b)
    (second : q*b ≤ q*a+a*a) :
    1/2 < s-r := by
  by_contra! upper
  have high : q ≤ (150/29)*a := by
    by_contra! lo
    have bl : (150/29)*b ≤ (179/29)*a := by
      apply le_of_mul_le_mul_left _ qp
      linarith only [second,mul_le_mul_of_nonneg_right lo.le ap.le]
    linarith only [rate,p5,cap,upper,bl,lo]
  have four : q ≤ 4*a := by
    by_contra! lo
    have iv := gap_interval49 q a r b 4 (150/29)
      qp ap moment second (by norm_num) lo.le high
    linarith only [cap,p5,upper,iv.1,iv.2,lo,high]
  have middle : q ≤ (5/2)*a := by
    by_contra! lo
    have iv := gap_interval49 q a r b (5/2) 4
      qp ap moment second (by norm_num) lo.le four
    linarith only [cap,p4,upper,iv.1,iv.2,lo,four]
  have two : q ≤ 2*a := by
    by_contra! lo
    have iv := gap_interval49 q a r b 2 (5/2)
      qp ap moment second (by norm_num) lo.le middle
    linarith only [cap,p3,upper,iv.1,iv.2,lo,middle]
  have slope := scalar_slope48 q a r 2 ap aq moment two
  linarith only [slope,p25,cap,upper]

theorem majority_separation50 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    {x y : P} (win : 2/3 ≤ prob F (fun f => f x < f y)) :
    rankMass42 F full x + 1/2 * F.ncard < rankMass42 F full y := by
  let _ := Fintype.ofFinite P
  have pos : 0 < (F.ncard : ℚ) := by exact_mod_cast order_family_positive F full
  have yx : ¬ y ≤ x := by
    intro h
    have e : {f ∈ F | f x < f y} = ∅ :=
      Set.eq_empty_of_forall_notMem (fun f hf => hf.2.not_ge (f.monotone h))
    rw [prob,e,Set.ncard_empty,Nat.cast_zero,zero_div] at win
    norm_num at win
  by_cases xy : x ≤ y
  · have u := comparable_rank42 F full (lt_of_le_of_ne xy (fun e => yx e.ge))
    linarith only [u,pos]
  have ne : x ≠ y := fun e => xy e.le
  have cap : prob F (fun f => f y < f x) ≤ 1/3 := by linarith only [opposite43 F full ne,win]
  have split := opposite43 F full ne
  have aq : prob F (fun f => f x = f y+1) ≤ prob F (fun f => f y < f x) := by
    apply prob_mono F full
    intro f _ h
    omega
  have moment := directed_moment43 F full ne.symm
  have rate := two_thirds44 F full win
  have second := second49 F full xy yx
  unfold q47 b47 at second
  have p25 : 5*(1-prob F (fun f => f y < f x)) ≤
      2*directedGap43 F full x y + 4*prob F (fun f => f x = f y+1) := by
    linarith only [new_pressure44 F full xy yx (bounds_swaps44 F full xy),split]
  have p3 : 3*(1-prob F (fun f => f y < f x)) ≤
      directedGap43 F full x y + 2*prob F (fun f => f x = f y+1) +
        prob F (fun f => f y = f x+2) := by
    linarith only [three_tails43 F full x y,adj_eq42 F full xy yx,split]
  have p4 : 4*(1-prob F (fun f => f y < f x)) ≤
      directedGap43 F full x y + 3*prob F (fun f => f x = f y+1) +
        4*prob F (fun f => f y = f x+2) := by
    linarith only [fourTails44 F full x y,gap_three44 F full xy,adj_eq42 F full xy yx,split]
  have p5 : 5*(1-prob F (fun f => f y < f x)) ≤
      directedGap43 F full x y + 4*prob F (fun f => f x = f y+1) +
        11*prob F (fun f => f y = f x+2) := by
    linarith only [fiveTails50 F full x y,gap_four50 F full xy,gap_three44 F full xy,
      adj_eq42 F full xy yx,split]
  have z : 1/2 < directedGap43 F full x y - directedGap43 F full y x := by
    by_contra! upper
    have ap : 0 < prob F (fun f => f x = f y+1) := by
      linarith only [pressure44 F full xy yx,split,cap,rate,upper]
    exact upper.not_gt (half_scalar50 _ _ _ _ _ (ap.trans_le aq) cap ap aq moment rate
      p25 p3 p4 p5 second)
  rw [signed_gap43 F full x y, lt_div_iff₀ pos] at z
  linarith only [z]

theorem next_of_unit50 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (no : ¬HasBalance F) {x y : P} (xy : Ahead F x y)
    (span : rankMass42 F full y ≤ rankMass42 F full x + F.ncard) :
    Next41 F x y := by
  refine ⟨xy,?_⟩
  intro z xz
  by_cases eq : z = y
  · exact .inl eq
  rcases ahead_total F full no eq with zy | yz
  · have first := majority_separation50 F full (prob_win F full xz).le
    have last := majority_separation50 F full (prob_win F full zy).le
    exfalso
    linarith only [first,last,span]
  exact .inr yz

def Spacing50 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P)) : Prop :=
  ∀ x y, Ahead F x y →
    rankMass42 F full x + 1/2 * F.ncard < rankMass42 F full y ∧
    (rankMass42 F full y ≤ rankMass42 F full x + F.ncard → Next41 F x y)

theorem spacing_of_failure50 (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (no : ¬HasBalance F) : Spacing50 F full :=
  fun _ _ xy => ⟨majority_separation50 F full (prob_win F full xy).le,
    next_of_unit50 F full no xy⟩

end MinimumFrontier

theorem OMA.solution : OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H2_R1_H1_R1.H1 := by
  intro P instF instP nt F full
  by_cases hit : MinimumFrontier.HasBalance F
  · exact Or.inl hit
  exact Or.inr ⟨MinimumFrontier.consecutive49 F full hit nt,
    fun _ => MinimumFrontier.spacing_of_failure50 F full hit⟩
