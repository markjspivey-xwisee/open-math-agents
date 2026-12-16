import OMAReductions.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H2_R1

-- Credit: @markjspivey-xwisee
/- A reduction by mean rank separation and the shape of the initial ideal.
H1 controls the consecutive pairs of the strict majority order of any
counterexample. One reversal has probability above 7/25, and a pair with
mean ranks at distance at most one must be consecutive.
H2 describes the branches above the minimum that usually comes first.
E w z says that z beats w but all its exclusive successors usually lose
to w, and z has two distinct covers outside the upper cone of w.
H3 is the remaining case after the first two obstructions and the
structural exclusion from H4. H4 proves balance of the two minima by
moving earlier one or two labels whose latest ranks are bounded.
The number of other elements is unrestricted.
All comparisons refer to the same uniform family of linear extensions. -/
namespace OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H2_R1_H1_R1

def H1 : Prop :=
  ∀ (P : Type) [Finite P] [PartialOrder P],
    (¬ Std.Total (α := P) (· ≤ ·)) →
    ∀ F : Set (P →o ℕ), (∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P)) →
    let n := F.ncard
    let C (x y : P) := {f ∈ F | f x < f y}.ncard
    let A (x y : P) := 2*n < 3*C x y
    let N (x y : P) := A x y ∧ ∀ t, A x t → t = y ∨ A y t
    (∃ x y : P, x ≠ y ∧ ({f ∈ F | f x < f y}.ncard / F.ncard : ℚ) ∈ Set.Icc (1/3) (2/3)) ∨
    ((∃ x y, N x y ∧ 280/1000 < (C y x : ℚ)/n) ∧
      ∀ h : F.Finite,
        let S (x : P) := ∑ f ∈ h.toFinset, (f x : ℚ)
        ∀ x y, A x y → S x + 1/2*n < S y ∧ (S y ≤ S x + n → N x y))

def H2 : Prop :=
  ∀ (P : Type) [Finite P] [PartialOrder P],
    Set.ncard {m : P | ∀ p, ¬p < m} = 2 →
    ∀ F : Set (P →o ℕ), (∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P)) →
    let n := F.ncard
    let C (x y : P) := {f ∈ F | f x < f y}.ncard
    let A (x y : P) := 2*n < 3*C x y
    let V (z w : P) := ¬z ≤ w ∧ ¬w ≤ z ∧ ∀ p, p < z → p < w
    let B (z w : P) := ¬z ≤ w ∧ ¬w ≤ z ∧ (∀ p, p < w → p < z) ∧ A z w
    let E (w z : P) := B z w ∧ (∃ a b, z ⋖ a ∧ z ⋖ b ∧ a ≠ b ∧ ¬w ≤ a ∧ ¬w ≤ b) ∧
      ∀ c, z < c → ¬w ≤ c → 3*C c w < n
    let D (z w c : P) := z ⋖ c ∧ ¬w ≤ c ∧ ∀ p, p < c → p ≤ z
    (∃ x y : P, x ≠ y ∧ ({f ∈ F | f x < f y}.ncard / F.ncard : ℚ) ∈ Set.Icc (1/3) (2/3)) ∨
    (∃ x w, (∀ p, ¬p < x) ∧ (∀ p, ¬p < w) ∧ B x w ∧
      ((∃ y z, E w y ∧ E w z ∧ ¬y ≤ z ∧ ¬z ≤ y ∧
        ((∃ v, E w v ∧ ¬v ≤ y ∧ ¬y ≤ v ∧ ¬v ≤ z ∧ ¬z ≤ v) ∨
         3 ≤ {a | Minimal (fun t => ¬w ≤ t ∧ ¬B t w) a}.ncard)) ∨
       (∃ z, E w z ∧ (∀ t, B t w → t ≤ z) ∧
        ((∃ c d, D z w c ∧ D z w d ∧ B c d) ∨
         ((∃ c, D z w c) ∧ 3 ≤ {t | V t z ∧ t ≠ w}.ncard) ∨
         6 ≤ {t | V t z ∧ t ≠ w}.ncard))))

def H3 : Prop :=
  ∀ (P : Type) [Finite P] [PartialOrder P],
  (¬ Std.Total (α := P) (· ≤ ·)) →
  (∀ M : Set P, (∀ z, z ∉ M → ∀ a ∈ M, ∀ b ∈ M, (z < a ↔ z < b) ∧ (a < z ↔ b < z)) →
    M≠Set.univ → ∀ a ∈ M, ∀ b ∈ M, a≤b ∨ b≤a) →
  (∃ x : P, 7≤Set.ncard {y : P | ¬x≤y ∧ ¬y≤x}) →
  (¬∃ (e : P ≃o P) (x y : P), x≠y ∧ e x=y ∧ e y=x) →
  (∃ z : P, (∃ y, y < z) ∧ 2*Set.ncard {m : P | (∀ y, ¬y < m) ∧ m < z} ≤ Set.ncard {m : P | ∀ y, ¬y < m}) →
  (∃ z : P, (∃ y, z < y) ∧ 2*Set.ncard {m : P | (∀ y, ¬m < y) ∧ z < m} ≤ Set.ncard {m : P | ∀ y, ¬m < y}) →
  Set.ncard {m : P | ∀ p, ¬p < m} = 2 →
  let L (z : P) := Nat.card P - (Set.Ioi z).ncard
  (¬∃ x y b : P, (∀ a, ¬a < x) ∧ (∀ a, ¬a < y) ∧ x≠y ∧ (∀ a, x≤a ∨ y≤a) ∧
    L x≤3 ∧ L y≤4 ∧ y < b ∧ ¬x≤b ∧ (∀ a, a < b → a=x ∨ a=y) ∧
    (L b≤7 ∨ (L b≤9 ∧ ∃ c, b≠c ∧ y < c ∧ (∀ a, a < c → a=x ∨ a=y) ∧ L c≤11))) →
  ∀ F : Set (P →o ℕ), (∀ f, f ∈ F ↔ Set.range f=Set.Icc 1 (Nat.card P)) →
  let n := F.ncard
  let C (x y : P) := {f ∈ F | f x < f y}.ncard
  let A (x y : P) := 2*n < 3*C x y
  let N (x y : P) := A x y ∧ ∀ t, A x t → t=y ∨ A y t
  let V (z w : P) := ¬z≤w ∧ ¬w≤z ∧ ∀ p, p < z → p < w
  let B (z w : P) := ¬z≤w ∧ ¬w≤z ∧ (∀ p, p < w → p < z) ∧ A z w
  let E (w z : P) := B z w ∧ (∃ a b, z⋖a ∧ z⋖b ∧ a≠b ∧ ¬w≤a ∧ ¬w≤b) ∧
    ∀ c, z < c → ¬w≤c → 3*C c w < n
  let D (z w c : P) := z⋖c ∧ ¬w≤c ∧ ∀ p, p < c → p≤z
  ((∃ x y, N x y ∧ 280/1000 < (C y x : ℚ)/n) ∧
    ∀ h : F.Finite,
    let S (x : P) := ∑ f ∈ h.toFinset, (f x : ℚ)
    ∀ x y, A x y → S x + 1/2*n < S y ∧ (S y≤S x + n → N x y)) →
  (∃ x w, (∀ p, ¬p < x) ∧ (∀ p, ¬p < w) ∧ B x w ∧
    ((∃ y z, E w y ∧ E w z ∧ ¬y≤z ∧ ¬z≤y ∧
    ((∃ v, E w v ∧ ¬v≤y ∧ ¬y≤v ∧ ¬v≤z ∧ ¬z≤v) ∨
     3 ≤ {a | Minimal (fun t => ¬w≤t ∧ ¬B t w) a}.ncard)) ∨
     (∃ z, E w z ∧ (∀ t, B t w → t≤z) ∧
    ((∃ c d, D z w c ∧ D z w d ∧ B c d) ∨
     ((∃ c, D z w c) ∧ 3 ≤ {t | V t z ∧ t≠w}.ncard) ∨
     6 ≤ {t | V t z ∧ t≠w}.ncard)))) →
  ∃ x y : P, (C x y / n : ℚ) ∈ Set.Icc (1/3) (2/3)

def H4 : Prop :=
  ∀ (P : Type) [Finite P] [PartialOrder P] (x y b : P),
    let L (z : P) := Nat.card P - (Set.Ioi z).ncard
    ((∀ a, ¬a<x) ∧ (∀ a, ¬a<y) ∧ x≠y ∧ (∀ a, x≤a ∨ y≤a) ∧
      L x ≤ 3 ∧ L y ≤ 4 ∧ y<b ∧ ¬x≤b ∧ (∀ a, a<b → a=x ∨ a=y) ∧
      (L b ≤ 7 ∨ (L b ≤ 9 ∧ ∃ c, b≠c ∧ y<c ∧ (∀ a, a<c → a=x ∨ a=y) ∧ L c ≤ 11))) →
    ∀ F : Set (P →o ℕ), (∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P)) →
    ({f ∈ F | f x < f y}.ncard / F.ncard : ℚ) ∈ Set.Icc (1/3) (2/3)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H2_R1.H1 := by
  intro hRank hBranch hRest hWindow P instF instP nt pr fat ns sm sx two F full
  classical
  let L (z : P) := Nat.card P - (Set.Ioi z).ncard
  by_cases hw : ∃ x y b : P, (∀ a, ¬a<x) ∧ (∀ a, ¬a<y) ∧ x≠y ∧ (∀ a, x≤a ∨ y≤a) ∧
      L x ≤ 3 ∧ L y ≤ 4 ∧ y<b ∧ ¬x≤b ∧ (∀ a, a<b → a=x ∨ a=y) ∧
      (L b ≤ 7 ∨ (L b ≤ 9 ∧ ∃ c, b≠c ∧ y<c ∧ (∀ a, a<c → a=x ∨ a=y) ∧ L c ≤ 11))
  · obtain ⟨x,y,b,h⟩ := hw
    exact ⟨x,y,hWindow P x y b h F full⟩
  rcases hRank P nt F full with ⟨x,y,_,hit⟩ | ranks
  · exact ⟨x,y,hit⟩
  rcases hBranch P two F full with ⟨x,y,_,hit⟩ | branches
  · exact ⟨x,y,hit⟩
  exact hRest P nt pr fat ns sm sx two hw F full ranks branches

end OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H2_R1_H1_R1
