import OMAReductions.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H2_R1

-- Credit: @markjspivey-xwisee
/- A two-sided obstruction from marked linear extensions.
For a proposed strong preference x before y, mark a label above y
whose predecessors outside the upper cone of y lie below x. H1 bounds
the odds by counting possible marks in the two orientations. If each
possible source mark and each label outside the upper cone of x has at
least r strict successors, none can occupy the last r ranks. Thus r slots
per reverse extension are lost. The same argument applies in the dual.
H2 requires one strict total order extending the poset, with
simultaneous upper and lower matching tests. H3 retains the earlier
four-comparison result and derives strict inequalities for every
choice of marks using the same preference order and its reversal.
H4 turns these inequalities into actual matchings by Hall's theorem.
At cutoff r, take marks with at least r successors. A mark with no
extra condition has two copies. One earlier witness permits a single
copy. Even after deleting any r+1 labels the copies have distinct
representatives. The extra eligible targets with fewer than r successors
account for the excluded final positions. All H2 tests are structural.
H3 also proves that adding a single preferred comparison cannot
make a nonidentity permutation order preserving from P to the enlarged
order. Precompose the extensions satisfying that comparison. Since more
than two thirds of the extensions survive, every strong orientation
pulls back to one of frequency above one third, hence remains strong.
A finite strict total order has no nonidentity increasing permutation.
The joint bound in H1 uses indices so that repeated labels can carry
integer weights. If j+1 selected labels occur before a minimum, the
union of their principal ideals fits before it. Summing the resulting
tail bounds forces the average required size below a third of the
latest rank. H2 imposes this and the original size inequalities on
the same order as the matchings and on its reversal in the dual.
H1 now also proves a two-minimum inequality. If a precedes b and b
precedes y in the preference order and both b and y are minimal,
the latest rank of y must exceed (9 times the size of the principal
ideal of a plus 3) divided by 2. H2 requires this in each orientation.
The conditional insertion idea and the unit case of the mean threshold
are from Heilman and GPT Astra 6.3, hexagon:2612.02085v2, Lemma B.4.1.
The proof below invokes no result from that manuscript. -/

open OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3

namespace OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (P : Type) [Finite P] [PartialOrder P]
    (F : Set (P →o ℕ)) (_ : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P)),
    let Test (Q : Type) [PartialOrder Q] (R : Q → Q → Prop) :=
      (∀ y, (∀ z, ¬z < y) →
        let L := Nat.card Q - (Set.Ioi y).ncard
        (∀ a b, (∀ z, ¬z < b) → R a b → R b y → 9*(Set.Iic a).ncard+3 < 2*L) ∧
        ∀ (S : Finset ℕ) (a : ℕ → Q) (d : ℕ → ℕ), S.Nonempty →
        (∀ i ∈ S, R (a i) y) →
        (∀ j ∈ Finset.range S.card, d j ≤ L ∧ ∀ T : Finset ℕ, T ⊆ S → j < T.card →
          d j ≤ {z | ∃ i ∈ T, z ≤ a i}.ncard) →
        3*(∑ j ∈ Finset.range S.card, d j) < S.card*L)
    let R (x y : P) := 2*F.ncard < 3*{f ∈ F | f x < f y}.ncard
    (∀ x y : P, ¬x ≤ y → ¬y ≤ x →
    ∀ r s : ℕ,
    (∀ z, (y ≤ z ∧ ∀ a, a ≤ z → a ≤ x ∨ y ≤ a) ∨ ¬x ≤ z → r ≤ (Set.Ioi z).ncard) →
    (∀ z, (z ≤ x ∧ ∀ a, z ≤ a → y ≤ a ∨ a ≤ x) ∨ ¬z ≤ y → s ≤ (Set.Iio z).ncard) →
    let C (u v : P) := {f ∈ F | f u < f v}.ncard
    C x y * {z | y ≤ z ∧ ∀ a, a ≤ z → a ≤ x ∨ y ≤ a}.ncard + C y x * r ≤
      C y x * (Set.Ici x).ncard ∧
    C x y * {z | z ≤ x ∧ ∀ a, z ≤ a → y ≤ a ∨ a ≤ x}.ncard + C y x * s ≤
      C y x * (Set.Iic y).ncard) ∧
    Test P R ∧ Test Pᵒᵈ (fun a b => R (OrderDual.ofDual b) (OrderDual.ofDual a))

def H2 : Prop :=
  ∀ (P:Type) [Finite P] [PartialOrder P]
  (_nt:¬ Std.Total (α := P) (·≤·))
  (_prime:∀ M:Set P,
    (∀ z, z ∉ M→∀ a∈M, ∀ b∈M, (z < a↔z < b)∧(a < z↔b < z))→
    M≠Set.univ→∀ a∈M, ∀ b∈M, a≤b∨b≤a)
  (_fat:∃ x:P, 7≤Set.ncard {y:P | ¬ x≤y∧¬ y≤x})
  (_ns:¬ ∃ (φ:P ≃o P) (x y:P), x≠y∧φ x=y∧φ y=x)
  (_sm:∃ z:P, (∃ y:P, y < z)∧
    2 * Set.ncard {m:P | (∀ y:P, ¬ y < m)∧m < z}≤Set.ncard {m:P | ∀ y:P, ¬ y < m})
  (_sx:∃ z:P, (∃ y:P, z < y)∧
    2 * Set.ncard {m:P | (∀ y:P, ¬ m < y)∧z < m}≤Set.ncard {m:P | ∀ y:P, ¬ m < y})
  (_m:3≤Set.ncard {m:P | ∀ y:P, ¬ y < m})
  (_match :
    let Test (Q:Type) [PartialOrder Q] (R:Q→Q→Prop) :=
      (∀ y, (∀ z, ¬z < y)→
        let L := Nat.card Q - (Set.Ioi y).ncard
        (∀ a b, (∀ z, ¬z < b)→R a b→R b y→9*(Set.Iic a).ncard+3 < 2*L) ∧
        ∀ (S:Finset ℕ) (a:ℕ→Q) (d:ℕ→ℕ), S.Nonempty→
        (∀ i∈S, R (a i) y)→
        (∀ j∈Finset.range S.card, d j≤L∧ ∀ T:Finset ℕ, T ⊆ S→j < T.card→
          d j≤{z | ∃ i∈T, z≤a i}.ncard)→
        3*(∑ j∈Finset.range S.card, d j) < S.card*L)∧
      ∀ x y, R x y→¬x≤y→¬y≤x→
        ((∀ r, (∀ z, (y≤z∧ ∀ a, a≤z→a≤x∨y≤a)∨¬x≤z→ r≤(Set.Ioi z).ncard)→
          2*{z | y≤z∧ ∀ a, a≤z→a≤x∨y≤a}.ncard+r < (Set.Ici x).ncard)∧
        ∀ (r:ℕ) (E:Finset Q), E.card≤ r + 1→
          let M := {q:Q × Bool | y≤q.1∧r≤(Set.Ioi q.1).ncard∧
            ((∀ a, a≤q.1→a≤x∨y≤a)∨
              (q.2=false∧ ∃ b, R b x∧ ∀ a, a≤q.1→a≤x∨y≤a∨a≤b))}
          ∃ f:M→Q, Function.Injective f∧ ∀ q, f q ∉ E∧
            ((x≤f q∧¬q.val.1 < f q)∨(Set.Ioi (f q)).ncard < r))
    ∃ R:P→P→Prop, (∀ a, ¬ R a a)∧
        (∀ a b c, R a b→R b c→R a c)∧(∀ a b, a≠b→R a b∨R b a)∧
        (∀ a b, a < b→R a b)∧
        (∀ c d, R c d→∀ e:Equiv.Perm P,
          (∀ u v, u≤v→e u≤e v∨e u≤ c∧d≤e v)→∀ x, e x=x)∧Test P R∧
        Test Pᵒᵈ (fun a b => R (OrderDual.ofDual b) (OrderDual.ofDual a)))
  (F:Set (P →o ℕ))
  (_F_def:∀ σ, σ∈F↔Set.range σ=Set.Icc 1 (Nat.card P)),
  ∃ x y:P, ({σ∈F | σ x < σ y}.ncard / F.ncard:ℚ)
   ∈Set.Icc (1/3) (2/3)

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
    (∀ x y u v, R x u x → R y v y → R x y u → R y x v →
    let G (i j : P) := ({f ∈ F | f i < f j}.ncard / F.ncard : ℚ) ∈ Set.Icc (1/3) (2/3)
    G x u ∨ G y v ∨ G x y) ∧
    ((¬∃ a b, ({f ∈ F | f a < f b}.ncard / F.ncard : ℚ) ∈ Set.Icc (1/3) (2/3)) →
      let Test (Q : Type) [PartialOrder Q] (R : Q → Q → Prop) :=
        ∀ x y, R x y → ¬x ≤ y → ¬y ≤ x →
          ∀ (S : Finset Q) (B : Q → Finset Q) (T : Finset Q) (r : ℕ),
            S.Nonempty → y ∉ T →
            (∀ z ∈ S, y ≤ z ∧ ∀ a, a ≤ z → a ≤ x ∨ y ≤ a ∨ ∃ b ∈ B z, a ≤ b) →
            (∀ z ∈ S, ∀ t, x ≤ t → ¬z < t → t ∈ T) →
            (∀ z, z ∈ S ∨ z ∉ T → r ≤ (Set.Ioi z).ncard) →
            (∀ z ∈ S, ∀ b ∈ B z, R b x) →
            2 * S.card + r < T.card + ∑ z ∈ S, (B z).card
      ∃ R : P → P → Prop, (∀ a, ¬ R a a) ∧
          (∀ a b c, R a b → R b c → R a c) ∧ (∀ a b, a ≠ b → R a b ∨ R b a) ∧
          (∀ a b, a < b → R a b) ∧
        (∀ c d, R c d → ∀ e : Equiv.Perm P,
          (∀ u v, u≤v → e u≤e v ∨ e u≤c ∧ d≤e v) → ∀ x, e x=x) ∧
          (∀ a b, R a b ↔ 2*F.ncard < 3*{f ∈ F | f a < f b}.ncard) ∧ Test P R ∧
          Test Pᵒᵈ (fun a b => R (OrderDual.ofDual b) (OrderDual.ofDual a)))

def H4 : Prop :=
  ∀ (P : Type) [Finite P] [PartialOrder P] (R : P → P → Prop),
  (∀ x y, R x y → ¬x ≤ y → ¬y ≤ x →
  ∀ (S : Finset P) (B : P → Finset P) (T : Finset P) (r : ℕ),
    S.Nonempty → y ∉ T →
    (∀ z ∈ S, y ≤ z ∧ ∀ a, a ≤ z → a ≤ x ∨ y ≤ a ∨ ∃ b ∈ B z, a ≤ b) →
    (∀ z ∈ S, ∀ t, x ≤ t → ¬z < t → t ∈ T) →
    (∀ z, z ∈ S ∨ z ∉ T → r ≤ (Set.Ioi z).ncard) →
    (∀ z ∈ S, ∀ b ∈ B z, R b x) →
    2 * S.card + r < T.card + ∑ z ∈ S, (B z).card) →
  ∀ x y, R x y → ¬x ≤ y → ¬y ≤ x →
  ∀ (r : ℕ) (E : Finset P), E.card ≤ r + 1 →
    let M := {q : P × Bool | y ≤ q.1 ∧ r ≤ (Set.Ioi q.1).ncard ∧
      ((∀ a, a ≤ q.1 → a ≤ x ∨ y ≤ a) ∨
        (q.2 = false ∧ ∃ b, R b x ∧ ∀ a, a ≤ q.1 → a ≤ x ∨ y ≤ a ∨ a ≤ b))}
    ∃ f : M → P, Function.Injective f ∧ ∀ q, f q ∉ E ∧
      ((x ≤ f q ∧ ¬q.val.1 < f q) ∨ (Set.Ioi (f q)).ncard < r)

theorem force_direction (a b s t r : ℕ) (win : 2*b < a) (odds : a*s + b*r ≤ b*t)
    (pos : r < t) : 2*s + r < t := by
  by_contra! hn
  have hs : 0 < s := by omega
  have h₁ := Nat.mul_lt_mul_of_pos_right win hs
  have h₂ := Nat.mul_le_mul_left b hn
  nlinarith

theorem main : H1 → H2 → H3 → H4 → OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H2_R1.H2 := by
  intro hOdds hRest hCross hHall P instF instP nt pr fat ns sm sx three F full
  classical
  have hF : F = {f : P →o ℕ | Set.range f = Set.Icc 1 (Nat.card P)} := Set.ext full
  have fin : F.Finite := hF.symm ▸ linExt_finite
  obtain ⟨odds,joint,dual⟩ := hOdds P F full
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
    obtain ⟨u,v⟩ := odds x y hxy hyx r s hr hs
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
  refine hRest P nt pr fat ns sm sx three ?_ F full
  obtain ⟨R,ir,tr,all,ext,rig,real,up,dn⟩ := (hCross P F full).2 no
  have direction (x y : P) (w : R x y) (hxy : ¬x ≤ y) (hyx : ¬y ≤ x) : D x y := by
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
    have h : 2*F.ncard < 3*C x y := (real x y).mp w
    exact force x y hxy hyx (by omega)
  refine ⟨R,ir,tr,all,ext,rig,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro y hy _L
    refine ⟨?_,?_⟩
    · intro a b hb ab by'
      exact (joint y hy).1 a b hb ((real _ _).mp ab) ((real _ _).mp by')
    intro S a d so win cost
    exact (joint y hy).2 S a d so (fun i hi => (real _ _).mp (win i hi)) cost
  · intro x y win xy yx
    refine ⟨?_,hHall P R up x y win xy yx⟩
    intro r hr
    exact (direction x y win xy yx r 0 hr (fun _ _ => Nat.zero_le _)).1
  · intro y hy _L
    refine ⟨?_,?_⟩
    · intro a b hb ab by'
      exact (dual y hy).1 a b hb ((real _ _).mp ab) ((real _ _).mp by')
    intro S a d so win cost
    exact (dual y hy).2 S a d so (fun i hi => (real _ _).mp (win i hi)) cost
  · intro x y win xy yx
    refine ⟨?_,hHall Pᵒᵈ _ dn x y win xy yx⟩
    intro r hr
    exact (direction (OrderDual.ofDual y) (OrderDual.ofDual x) win xy yx 0 r
      (fun _ _ => Nat.zero_le _) hr).2

end OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H2_R1_H2_R1
