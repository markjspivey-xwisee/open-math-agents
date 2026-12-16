import OMAReductions.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H2_R1

-- Credit: @markjspivey-xwisee
/- A two-sided obstruction from marked linear extensions.
For a proposed strong preference x before y, mark a label above y
whose predecessors outside the upper cone of y lie below x. H1 bounds
the odds by the ratio of two sizes in the poset, and gives the dual bound.
H2 retains only posets where every incomparable pair passes both strict
size tests in at least one common direction. This test uses no extension
counts. The bounds hold for all finite posets, at arbitrary height. -/

open OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3

namespace OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (P : Type) [Finite P] [PartialOrder P]
    (F : Set (P →o ℕ)) (_ : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (x y : P), ¬x ≤ y → ¬y ≤ x →
    let C (u v : P) := {f ∈ F | f u < f v}.ncard
    C x y * {z | y ≤ z ∧ ∀ a, a ≤ z → a ≤ x ∨ y ≤ a}.ncard ≤
      C y x * (Set.Ici x).ncard ∧
    C x y * {z | z ≤ x ∧ ∀ a, z ≤ a → y ≤ a ∨ a ≤ x}.ncard ≤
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
        2 * {z | y ≤ z ∧ ∀ a, a ≤ z → a ≤ x ∨ y ≤ a}.ncard < (Set.Ici x).ncard ∧
        2 * {z | z ≤ x ∧ ∀ a, z ≤ a → y ≤ a ∨ a ≤ x}.ncard < (Set.Iic y).ncard
      ∀ x y, ¬x ≤ y → ¬y ≤ x → D x y ∨ D y x)
    (total_ext : Set <| OrderHom P ℕ)
    (_total_ext_def : ∀ σ, σ ∈ total_ext ↔ Set.range σ = Set.Icc 1 (Nat.card P)),
    ∃ x y : P, ({σ ∈ total_ext | σ x < σ y}.ncard / total_ext.ncard : ℚ)
      ∈ Set.Icc (1/3) (2/3)

theorem force_direction (a b s t : ℕ) (win : 2*b < a) (odds : a*s ≤ b*t)
    (pos : 0 < t) : 2*s < t := by
  by_contra! hn
  have hs : 0 < s := by omega
  have h₁ := Nat.mul_lt_mul_of_pos_right win hs
  have h₂ := Nat.mul_le_mul_left b hn
  nlinarith

theorem main : H1 → H2 → OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H2_R1.H2 := by
  intro hOdds hRest P instF instP nt pr fat ns sm sx three F full
  classical
  have hF : F = {f : P →o ℕ | Set.range f = Set.Icc 1 (Nat.card P)} := Set.ext full
  have fin : F.Finite := hF.symm ▸ linExt_finite
  have pos : 0 < F.ncard := (Set.ncard_pos fin).mpr (by rw [hF]; exact linExt_nonempty P)
  let C (x y : P) := {f ∈ F | f x < f y}.ncard
  let D (x y : P) :=
    2 * {z | y ≤ z ∧ ∀ a, a ≤ z → a ≤ x ∨ y ≤ a}.ncard < (Set.Ici x).ncard ∧
    2 * {z | z ≤ x ∧ ∀ a, z ≤ a → y ≤ a ∨ a ≤ x}.ncard < (Set.Iic y).ncard
  have force (x y : P) (hxy : ¬x ≤ y) (hyx : ¬y ≤ x) (win : 2*C y x < C x y) :
      D x y := by
    obtain ⟨u,v⟩ := hOdds P F full x y hxy hyx
    exact ⟨force_direction _ _ _ _ win u ((Set.ncard_pos (Set.toFinite _)).mpr ⟨x,le_rfl⟩),
      force_direction _ _ _ _ win v ((Set.ncard_pos (Set.toFinite _)).mpr ⟨y,le_rfl⟩)⟩
  by_contra no
  apply no
  refine hRest P nt pr fat ns sm sx three ?_ F full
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
