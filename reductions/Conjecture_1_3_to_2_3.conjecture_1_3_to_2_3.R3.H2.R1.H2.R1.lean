import OMAReductions.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H2_R1

-- Credit: @markjspivey-xwisee
/- A two-sided obstruction from marked linear extensions.
For a proposed strong preference x before y, mark a label above y
whose predecessors outside the upper cone of y lie below x. H1 bounds
the odds by counting possible marks in the two orientations. If each
possible source mark and each label outside the upper cone of x has at
least r strict successors, none can occupy the last r ranks. Thus r slots
per reverse extension are lost. The same argument applies in the dual.
H2 retains only posets where every incomparable pair passes both strict
size tests in at least one common direction. This test uses no extension
counts. H3 also excludes four linked tests. A label can be marked
conditionally on a specified earlier comparison. Four tests that
exclude strong preferences x before u and y before v and then both
directions of x versus y force one of those three pairs to balance.
The bounds hold for all finite posets, at arbitrary height. -/

open OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3

namespace OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (P : Type) [Finite P] [PartialOrder P]
    (F : Set (P →o ℕ)) (_ : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (x y : P), ¬x ≤ y → ¬y ≤ x →
    ∀ r s : ℕ,
    (∀ z, (y ≤ z ∧ ∀ a, a ≤ z → a ≤ x ∨ y ≤ a) ∨ ¬x ≤ z → r ≤ (Set.Ioi z).ncard) →
    (∀ z, (z ≤ x ∧ ∀ a, z ≤ a → y ≤ a ∨ a ≤ x) ∨ ¬z ≤ y → s ≤ (Set.Iio z).ncard) →
    let C (u v : P) := {f ∈ F | f u < f v}.ncard
    C x y * {z | y ≤ z ∧ ∀ a, a ≤ z → a ≤ x ∨ y ≤ a}.ncard + C y x * r ≤
      C y x * (Set.Ici x).ncard ∧
    C x y * {z | z ≤ x ∧ ∀ a, z ≤ a → y ≤ a ∨ a ≤ x}.ncard + C y x * s ≤
      C y x * (Set.Iic y).ncard

def H2 : Prop :=
  ∀ (P : Type) [Finite P] [PartialOrder P]
    (_not_total : ¬ Std.Total (α := P) (· ≤ ·))
    (_prime : ∀ M : Set P,
      (∀ z, z ∉ M → ∀ a ∈ M, ∀ b ∈ M, (z < a ↔ z < b) ∧ (a < z ↔ b < z)) →
      M ≠ Set.univ → ∀ a ∈ M, ∀ b ∈ M, a ≤ b ∨ b ≤ a)
    (_fat : ∃ x : P, 7 ≤ Set.ncard {y : P | ¬ x ≤ y ∧ ¬ y ≤ x})
    (_no_swap : ¬ ∃ (φ : P ≃o P) (x y : P), x ≠ y ∧ φ x = y ∧ φ y = x)
    (_sparse_min : ∃ z : P, (∃ y : P, y < z) ∧
      2 * Set.ncard {m : P | (∀ y : P, ¬ y < m) ∧ m < z} ≤ Set.ncard {m : P | ∀ y : P, ¬ y < m})
    (_sparse_max : ∃ z : P, (∃ y : P, z < y) ∧
      2 * Set.ncard {m : P | (∀ y : P, ¬ m < y) ∧ z < m} ≤ Set.ncard {m : P | ∀ y : P, ¬ m < y})
    (_three_min : 3 ≤ Set.ncard {m : P | ∀ y : P, ¬ y < m})
    (_separation :
      let D (x y : P) :=
        ∀ r s : ℕ,
        (∀ z, (y ≤ z ∧ ∀ a, a ≤ z → a ≤ x ∨ y ≤ a) ∨ ¬x ≤ z → r ≤ (Set.Ioi z).ncard) →
        (∀ z, (z ≤ x ∧ ∀ a, z ≤ a → y ≤ a ∨ a ≤ x) ∨ ¬z ≤ y → s ≤ (Set.Iio z).ncard) →
        2 * {z | y ≤ z ∧ ∀ a, a ≤ z → a ≤ x ∨ y ≤ a}.ncard + r < (Set.Ici x).ncard ∧
        2 * {z | z ≤ x ∧ ∀ a, z ≤ a → y ≤ a ∨ a ≤ x}.ncard + s < (Set.Iic y).ncard
      ∀ x y, ¬x ≤ y → ¬y ≤ x → D x y ∨ D y x)
    (_no_cross :
    let R (x y b : P) : Prop :=
      ¬x ≤ y ∧ ¬y ≤ x ∧ ∃ (S T : Finset P) (B : P → Finset P),
        y ∉ T ∧ S.Nonempty ∧
        (∀ z ∈ S, y ≤ z ∧ ∀ a, a ≤ z → a ≤ x ∨ y ≤ a ∨ ∃ c ∈ B z, a ≤ c) ∧
        (∀ z ∈ S, ∀ t, x ≤ t → ¬z < t → t ∈ T) ∧
        (∀ z ∈ S, ∀ c ∈ B z, c = b) ∧
        T.card + (∑ z ∈ S, (B z).card) ≤ 2 * S.card
    ¬ ∃ x y u v, R x u x ∧ R y v y ∧ R x y u ∧ R y x v)
    (total_ext : Set <| OrderHom P ℕ)
    (_total_ext_def : ∀ σ, σ ∈ total_ext ↔ Set.range σ = Set.Icc 1 (Nat.card P)),
    ∃ x y : P, ({σ ∈ total_ext | σ x < σ y}.ncard / total_ext.ncard : ℚ)
      ∈ Set.Icc (1/3) (2/3)

def H3 : Prop :=
  ∀ (P : Type) [Finite P] [PartialOrder P]
    (F : Set (P →o ℕ)) (_ : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P)),
    let R (x y b : P) : Prop :=
      ¬x ≤ y ∧ ¬y ≤ x ∧ ∃ (S T : Finset P) (B : P → Finset P),
        y ∉ T ∧ S.Nonempty ∧
        (∀ z ∈ S, y ≤ z ∧ ∀ a, a ≤ z → a ≤ x ∨ y ≤ a ∨ ∃ c ∈ B z, a ≤ c) ∧
        (∀ z ∈ S, ∀ t, x ≤ t → ¬z < t → t ∈ T) ∧
        (∀ z ∈ S, ∀ c ∈ B z, c = b) ∧
        T.card + (∑ z ∈ S, (B z).card) ≤ 2 * S.card
    ∀ x y u v, R x u x → R y v y → R x y u → R y x v →
    let G (i j : P) := ({f ∈ F | f i < f j}.ncard / F.ncard : ℚ) ∈ Set.Icc (1/3) (2/3)
    G x u ∨ G y v ∨ G x y

theorem force_direction (a b s t r : ℕ) (win : 2*b < a) (odds : a*s + b*r ≤ b*t)
    (pos : r < t) : 2*s + r < t := by
  by_contra! hn
  have hs : 0 < s := by omega
  have h₁ := Nat.mul_lt_mul_of_pos_right win hs
  have h₂ := Nat.mul_le_mul_left b hn
  nlinarith

theorem main : H1 → H2 → H3 → OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H2_R1.H2 := by
  intro hOdds hRest hCross P instF instP nt pr fat ns sm sx three F full
  classical
  have hF : F = {f : P →o ℕ | Set.range f = Set.Icc 1 (Nat.card P)} := Set.ext full
  have fin : F.Finite := hF.symm ▸ linExt_finite
  have pos : 0 < F.ncard := (Set.ncard_pos fin).mpr (by rw [hF]; exact linExt_nonempty P)
  let C (x y : P) := {f ∈ F | f x < f y}.ncard
  let D (x y : P) :=
    ∀ r s : ℕ,
    (∀ z, (y ≤ z ∧ ∀ a, a ≤ z → a ≤ x ∨ y ≤ a) ∨ ¬x ≤ z → r ≤ (Set.Ioi z).ncard) →
    (∀ z, (z ≤ x ∧ ∀ a, z ≤ a → y ≤ a ∨ a ≤ x) ∨ ¬z ≤ y → s ≤ (Set.Iio z).ncard) →
    2 * {z | y ≤ z ∧ ∀ a, a ≤ z → a ≤ x ∨ y ≤ a}.ncard + r < (Set.Ici x).ncard ∧
    2 * {z | z ≤ x ∧ ∀ a, z ≤ a → y ≤ a ∨ a ≤ x}.ncard + s < (Set.Iic y).ncard
  have force (x y : P) (hxy : ¬x ≤ y) (hyx : ¬y ≤ x) (win : 2*C y x < C x y) :
      D x y := by
    intro r s hr hs
    obtain ⟨u,v⟩ := hOdds P F full x y hxy hyx r s hr hs
    have up : r < (Set.Ici x).ncard := by
      let S : Set P := {z | ¬x ≤ z}
      obtain ⟨z,yz,hz,l⟩ := (Set.toFinite S).exists_le_maximal (show y ∈ S from hxy)
      have sub : Set.Ioi z ⊆ Set.Ici x := by
        intro a ha
        by_contra hn
        exact (show z < a from ha).not_ge (l hn (le_of_lt ha))
      apply lt_of_le_of_lt (hr z (.inr hz))
      exact Set.ncard_lt_ncard ⟨sub,fun h => hyx (yz.trans (le_of_lt (h (show x ∈ Set.Ici x from le_rfl))))⟩
    have dn : s < (Set.Iic y).ncard := by
      let S : Set P := {z | ¬z ≤ y}
      obtain ⟨z,zx,hz,l⟩ := (Set.toFinite S).exists_le_minimal (show x ∈ S from hxy)
      have sub : Set.Iio z ⊆ Set.Iic y := by
        intro a ha
        by_contra hn
        exact (show a < z from ha).not_ge (l hn (le_of_lt ha))
      apply lt_of_le_of_lt (hs z (.inr hz))
      exact Set.ncard_lt_ncard ⟨sub,fun h => hyx ((le_of_lt (h (show y ∈ Set.Iic y from le_rfl))).trans zx)⟩
    exact ⟨force_direction _ _ _ _ _ win u up,force_direction _ _ _ _ _ win v dn⟩
  by_contra no
  apply no
  refine hRest P nt pr fat ns sm sx three ?_ ?_ F full
  case refine_2 =>
    dsimp only
    rintro ⟨x,y,u,v,a,b,c,d⟩
    rcases hCross P F full x y u v a b c d with h|h|h
    · exact no ⟨x,u,h⟩
    · exact no ⟨y,v,h⟩
    · exact no ⟨x,y,h⟩
  change ∀ x y, ¬x ≤ y → ¬y ≤ x → D x y ∨ D y x
  intro x y hxy hyx
  by_cases w : 2*C y x < C x y
  · exact Or.inl (force x y hxy hyx w)
  by_cases v : 2*C x y < C y x
  · exact Or.inr (force y x hyx hxy v)
  have sum : C x y + C y x = F.ncard := by
    have dis : Disjoint {f ∈ F | f x < f y} {f ∈ F | f y < f x} := by
      exact Set.disjoint_left.mpr fun _ a b => (not_lt_of_ge a.2.le) b.2
    dsimp [C]
    rw [← Set.ncard_union_eq dis (fin.sep _) (fin.sep _)]
    apply congrArg Set.ncard
    ext f
    constructor
    · rintro (h|h) <;> exact h.1
    · intro hf
      have ne : f x ≠ f y := fun h =>
        hxy (linExt_injective (σ := f) ((full f).mp hf) h).le
      exact (lt_or_gt_of_ne ne).imp (fun h => ⟨hf,h⟩) (fun h => ⟨hf,h⟩)
  exfalso
  apply no
  refine ⟨x,y,?_⟩
  have lo : F.ncard ≤ 3*C x y := by omega
  have hi : 3*C x y ≤ 2*F.ncard := by omega
  have hn : (0:ℚ) < F.ncard := by exact_mod_cast pos
  change 1/3 ≤ (C x y : ℚ)/F.ncard ∧ (C x y : ℚ)/F.ncard ≤ 2/3
  constructor
  · apply (le_div_iff₀ hn).mpr
    have hl : (F.ncard:ℚ) ≤ 3*(C x y:ℚ) := by exact_mod_cast lo
    linarith
  · apply (div_le_iff₀ hn).mpr
    have hh : 3*(C x y:ℚ) ≤ 2*(F.ncard:ℚ) := by exact_mod_cast hi
    linarith

end OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H2_R1_H2_R1
