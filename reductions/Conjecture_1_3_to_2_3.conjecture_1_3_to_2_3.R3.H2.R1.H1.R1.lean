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
directional obstruction from H4. If the second minimum must occur by
position four, one may use a single early witness, two fixed witnesses,
or weights on arbitrarily many elements available after the two minima.
The preferred minimum has no rank restriction. The balanced pair may
be a different pair. The earlier more specific theorem on the minima
and its sharp rank-seven bound are retained in the proof file.
A second test in H4 works at arbitrary ranks. A mark is eligible when
every predecessor outside the second cone is the first minimum or is
already forced into the protected prefix. The prices p cover successive
layers. All comparisons use the same uniform family of linear extensions.
H4 also treats the case where no successor of w is ready after x,w.
If w has a successor, L w is at most four and every label outside the
upper cone of w is due by rank six, the two surviving branches can
be compared by counting insertions into the initial four positions. -/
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
  ∀ (P:Type) [Finite P] [PartialOrder P],
  (¬ Std.Total (α := P) (·≤·))→
  (∀ M:Set P, (∀ z, z ∉ M→∀ a∈M, ∀ b∈M, (z<a↔z<b)∧(a<z↔b<z))→
    M≠Set.univ→∀ a∈M, ∀ b∈M, a≤b∨b≤a)→
  (∃ x:P, 7≤Set.ncard {y:P | ¬x≤y∧¬y≤x})→
  (¬∃ (e:P ≃o P) (x y:P), x≠y∧e x=y∧e y=x)→
  (∃ z:P, (∃ y, y<z)∧2*Set.ncard {m:P | (∀ y, ¬y< m)∧m<z}≤Set.ncard {m:P | ∀ y, ¬y< m})→
  (∃ z:P, (∃ y, z<y)∧2*Set.ncard {m:P | (∀ y, ¬m<y)∧z< m}≤Set.ncard {m:P | ∀ y, ¬m<y})→
  Set.ncard {m:P | ∀ p, ¬p< m}=2→
  let L (z:P) := Nat.card P - (Set.Ioi z).ncard
  ∀ F:Set (P →o ℕ), (∀ f, f∈F↔Set.range f=Set.Icc 1 (Nat.card P))→
  let n := F.ncard
  let C (x y:P) := {f∈F | f x<f y}.ncard
  let A (x y:P) := 2*n<3*C x y
  let N (x y:P) := A x y ∧ ∀ t, A x t→t=y∨A y t
  let V (z w:P) := ¬z≤w∧¬w≤z ∧ ∀ p, p<z→p<w
  let B (z w:P) := ¬z≤w∧¬w≤z∧(∀ p, p<w→p<z)∧A z w
  let E (w z:P) := B z w∧(∃ a b, z⋖a∧z⋖b∧a≠b∧¬w≤a∧¬w≤b)∧
    ∀ c, z< c→¬w≤ c→3*C c w<n
  let D (z w c:P) := z⋖c∧¬w≤ c ∧ ∀ p, p< c→p≤z
  ((∃ x y, N x y∧280/1000<(C y x:ℚ)/n)∧
    ∀ h:F.Finite,
    let S (x:P) := ∑ f∈h.toFinset, (f x:ℚ)
    ∀ x y, A x y→S x + 1/2*n<S y∧(S y≤S x + n→N x y))→
  (∃ x w, (∀ p, ¬p<x)∧(∀ p, ¬p<w)∧B x w ∧
    (let J (b:P) := w<b ∧ ∀ a, a<b→a=x∨a=w
     ¬((L w≤4∧(((∃ b,w<b)∧(∀ b,¬J b)∧∀ z,¬w≤z→L z≤6)∨
      (∃ b, J b∧¬x≤b∧(L b≤8∨(L b≤9 ∧ ∃ c, b≠c∧J c∧L c≤11)))∨
      (∃ (S:Finset P) (v:P→ℕ) (q:ℕ), 0<q∧q≤∑ b∈S, v b∧
        ∀ b∈S, J b∧(v b*(L b-2)≤2*q∨(¬x≤b∧v b*(L b-2)≤5*q)))))∨
      (∃ (p:ℕ→ℕ) (q r:ℕ), 0<q∧1< r∧
       p 2*(r-1-{z | ¬x≤z∧z≠w∧L z≤ r}.ncard)≤2*q*(r-1)∧
       ∀ i, 2≤ i→ i≤L w→∃ k, i < k∧
       q*(k-i)+p (i+1)*(k-i-{z | w<z∧L z≤k ∧ ∀ a, a≤z→a=x∨w≤a∨L a≤ i}.ncard)≤p i*(k-i))))∧
    ((∃ y z, E w y∧E w z∧¬y≤z∧¬z≤y∧
    ((∃ v, E w v∧¬v≤y∧¬y≤v∧¬v≤z∧¬z≤v)∨
     3≤{a | Minimal (fun t => ¬w≤t∧¬B t w) a}.ncard))∨
     (∃ z, E w z∧(∀ t, B t w→t≤z)∧
    ((∃ c d, D z w c∧D z w d∧B c d)∨
     ((∃ c, D z w c)∧3≤{t | V t z∧t≠w}.ncard)∨
     6≤{t | V t z∧t≠w}.ncard))))→
  ∃ x y:P, (C x y / n:ℚ)∈Set.Icc (1/3) (2/3)

def H4 : Prop :=
  ∀ (P : Type) [Finite P] [PartialOrder P] (x w : P),
    Set.ncard {m : P | ∀ p, ¬p < m} = 2 →
    (∀ a, ¬a < x) → (∀ a, ¬a < w) → x ≠ w →
    let L (z : P) := Nat.card P - (Set.Ioi z).ncard
    let J (b : P) := w < b ∧ ∀ a, a < b → a=x ∨ a=w
    ((L w ≤ 4 ∧ (((∃ b, w < b) ∧ (∀ b, ¬ J b) ∧ ∀ z, ¬ w ≤ z → L z ≤ 6) ∨
      (∃ b, J b ∧ ¬x≤b ∧ (L b≤8 ∨ (L b≤9 ∧ ∃ c, b≠c ∧ J c ∧ L c≤11))) ∨
      (∃ (S : Finset P) (v : P → ℕ) (q : ℕ), 0 < q ∧ q≤∑ b ∈ S, v b ∧
        ∀ b ∈ S, J b ∧ (v b*(L b-2)≤2*q ∨ (¬x≤b ∧ v b*(L b-2)≤5*q))))) ∨
     (∃ (p : ℕ → ℕ) (q r : ℕ), 0 < q ∧ 1 < r ∧
       p 2*(r-1-{z | ¬x≤z ∧ z≠w ∧ L z≤ r}.ncard)≤2*q*(r-1) ∧
       ∀ i, 2 ≤ i → i ≤ L w → ∃ k, i < k ∧
       q*(k-i)+p (i+1)*(k-i-{z | w<z ∧ L z≤k ∧ ∀ a, a≤z → a=x ∨ w≤a ∨ L a ≤ i}.ncard)≤p i*(k-i))) →
    ∀ F : Set (P →o ℕ), (∀ f, f ∈ F ↔ Set.range f=Set.Icc 1 (Nat.card P)) →
    2 * F.ncard < 3 * {f ∈ F | f x < f w}.ncard →
    ∃ a c : P, ({f ∈ F | f a < f c}.ncard / F.ncard : ℚ) ∈ Set.Icc (1/3) (2/3)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H2_R1.H1 := by
  intro hRank hBranch hRest hWindow P instF instP nt pr fat ns sm sx two F full
  classical
  rcases hRank P nt F full with ⟨x,y,_,hit⟩ | ranks
  · exact ⟨x,y,hit⟩
  rcases hBranch P two F full with ⟨x,y,_,hit⟩ | branches
  · exact ⟨x,y,hit⟩
  obtain ⟨x,w,hx,hw,hb,hbr⟩ := branches
  by_contra no
  apply no
  refine hRest P nt pr fat ns sm sx two F full ranks ⟨x,w,hx,hw,hb,?_,hbr⟩
  dsimp only
  intro witness
  exact no (hWindow P x w two hx hw (fun e => hb.1 e.le) witness F full hb.2.2.2)

end OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H2_R1_H1_R1
