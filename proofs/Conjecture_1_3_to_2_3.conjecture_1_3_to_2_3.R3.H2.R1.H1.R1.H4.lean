import OMAReductions.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H2_R1_H1_R1

-- Credit: @markjspivey-xwisee
/- A sufficient condition for the two minima to be balanced.
Normalize them to ranks 1 and 2. Moving the later one to rank 2 shows
how much extra weight can occur in each direction. When one or two
labels are available at rank 3, the excess is paid for by advancing them
to ranks specified by an injective map of the two original positions.
The rank advances use the adjacent involutions of Ayyer, Klee and
Schilling (arXiv:1205.7074), adapted from our marked-extension work
in PR 303236. The two-minimum arguments build on MinimumFrontier.
The final section uses a separate rank cutoff at every prefix length.
It has no fixed bound on either minimum and includes the endpoints.
The proof tracks a chosen label z above or equal to the first minimum
x. Arrival.exclude bounds its probability of beating the other minimum.
While z is still absent we use its predecessor count and the size of
its upper cone to bound the next step. Setting z=x and using the same
price for both cases proves the rank profile part of H4. This extends
the earlier ChatGPT-assisted argument about the first position of z. -/

open OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3

namespace MixedMarks

variable {P : Type} [PartialOrder P] [Finite P]

abbrev Word (P : Type) [PartialOrder P] [Finite P] :=
  {f : P →o ℕ // Set.range f = Set.Icc 1 (Nat.card P)}

theorem inj (f : Word P) : Function.Injective f.val :=
  linExt_injective f.property

theorem rank (f : Word P) (z : P) : 1 ≤ f.val z ∧ f.val z ≤ Nat.card P :=
  linExt_mem_Icc f.property z

theorem place (f : Word P) (j : ℕ) (lo : 1 ≤ j) (hi : j ≤ Nat.card P) :
    ∃ z, f.val z = j := by
  change j ∈ Set.range f.val
  rw [f.property]
  exact ⟨lo, hi⟩

def Free (i : ℕ) (f : Word P) : Prop :=
  ∃ a b, f.val a = i ∧ f.val b = i+1 ∧ ¬a ≤ b ∧ ¬b ≤ a

theorem swap_mono (i : ℕ) (f : Word P) (h : Free i f) :
    Monotone (fun a => Equiv.swap i (i+1) (f.val a)) := by
  obtain ⟨a,b,ha,hb,hab,_⟩ := h
  intro u v huv
  have hr := f.val.monotone huv
  have hn : ¬ (f.val u = i ∧ f.val v = i+1) := by
    rintro ⟨hu,hv⟩
    apply hab
    rwa [← inj f (hu.trans ha.symm), ← inj f (hv.trans hb.symm)]
  simp only [Equiv.swap_apply_def]
  split_ifs <;> omega

def swapped (i : ℕ) (f : Word P) (h : Free i f) : Word P := by
  refine ⟨⟨_, swap_mono i f h⟩, ?_⟩
  obtain ⟨a,b,ha,hb,_,_⟩ := h
  change Set.range (fun z => Equiv.swap i (i+1) (f.val z)) = _
  refine Eq.trans ?_ f.property
  ext j
  constructor
  · rintro ⟨z,rfl⟩
    change Equiv.swap i (i+1) (f.val z) ∈ Set.range f.val
    rw [Equiv.swap_apply_def]
    split_ifs
    · exact ⟨b,hb⟩
    · exact ⟨a,ha⟩
    · exact ⟨z,rfl⟩
  · rintro ⟨z,rfl⟩
    by_cases hz : f.val z = i
    · exact ⟨b, by simp [hb,hz]⟩
    by_cases ht : f.val z = i+1
    · exact ⟨a, by simp [ha,ht]⟩
    exact ⟨z, Equiv.swap_apply_of_ne_of_ne hz ht⟩

noncomputable def move (i : ℕ) (f : Word P) : Word P := by
  classical
  exact if h : Free i f then swapped i f h else f

theorem moved {i : ℕ} {f : Word P} (h : Free i f) (z : P) :
    (move i f).val z = Equiv.swap i (i+1) (f.val z) := by
  rw [move, dif_pos h]
  rfl

theorem fixed {i : ℕ} {f : Word P} (h : ¬Free i f) : move i f = f := by
  rw [move, dif_neg h]

theorem exchange {i : ℕ} {f : Word P} {a b : P}
    (ha : f.val a = i) (hb : f.val b = i+1) (hab : ¬a ≤ b) (hba : ¬b ≤ a) :
    (move i f).val a = i+1 ∧ (move i f).val b = i := by
  have h : Free i f := ⟨a,b,ha,hb,hab,hba⟩
  rw [moved h, moved h, ha, hb]
  simp

theorem twice (i : ℕ) (f : Word P) : move i (move i f) = f := by
  by_cases h : Free i f
  · have h' : Free i (move i f) := by
      obtain ⟨a,b,ha,hb,hab,hba⟩ := h
      obtain ⟨ea,eb⟩ := exchange ha hb hab hba
      exact ⟨b,a,eb,ea,hba,hab⟩
    apply Subtype.ext
    apply OrderHom.ext
    funext z
    rw [moved h', moved h]
    simp
  · rw [fixed h, fixed h]

noncomputable def step (i : ℕ) : Equiv.Perm (Word P) :=
  ⟨move i, move i, twice i, twice i⟩

theorem step_lt (i : ℕ) (f : Word P) (z : P) (hz : f.val z < i) :
    (step i f).val z = f.val z := by
  change (move i f).val z = _
  by_cases h : Free i f
  · rw [moved h, Equiv.swap_apply_of_ne_of_ne hz.ne (by omega)]
  · rw [fixed h]

noncomputable def sweep (i : ℕ) : ℕ → Equiv.Perm (Word P)
  | 0 => Equiv.refl _
  | d+1 => (sweep (i+1) d).trans (step i)

theorem before (i d : ℕ) (f : Word P) (z : P) (hz : f.val z < i) :
    (sweep i d f).val z = f.val z := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    have he := ih (i+1) (by omega)
    change (step i (sweep (i+1) d f)).val z = _
    rw [step_lt _ _ _ (by omega), he]

theorem down (i : ℕ) (hi : 1 ≤ i) (f : Word P) (z : P) (hz : f.val z = i+1) :
    ∃ a ≤ z, (step i f).val a = i := by
  obtain ⟨b,hb⟩ := place f i hi (by have := (rank f z).2; omega)
  by_cases h : b ≤ z
  · have hn : ¬ Free i f := by
      rintro ⟨u,v,hu,hv,huv,_⟩
      apply huv
      rwa [inj f (hu.trans hb.symm), inj f (hv.trans hz.symm)]
    exact ⟨b,h,show (move i f).val b = i by rw [fixed hn,hb]⟩
  · have hzb : ¬ z ≤ b := by
      intro he
      have := f.val.monotone he
      omega
    exact ⟨z,le_rfl,(exchange hb hz h hzb).2⟩

theorem transport (i d : ℕ) (hi : 1 ≤ i) (f : Word P) (z : P) (hz : f.val z = i+d) :
    ∃ a ≤ z, (sweep i d f).val a = i := by
  induction d generalizing i with
  | zero => exact ⟨z,le_rfl,hz⟩
  | succ d ih =>
    obtain ⟨b,hb,eq⟩ := ih (i+1) (by omega) (by omega)
    obtain ⟨a,ha,e⟩ := down i hi _ b eq
    exact ⟨a,ha.trans hb,e⟩

theorem before_symm (i d : ℕ) (f : Word P) (z : P) (hz : f.val z < i) :
    ((sweep i d).symm f).val z = f.val z := by
  let g : Word P := (sweep i d).symm f
  obtain ⟨a,ha⟩ := place g (f.val z) (rank f z).1 (rank f z).2
  have e : (sweep i d g).val a = f.val z := (before i d g a (ha ▸ hz)).trans ha
  rw [show sweep i d g = f from Equiv.apply_symm_apply _ _] at e
  exact (inj f e) ▸ ha

theorem step_after (i : ℕ) (f : Word P) (z : P) (hz : i+1 < f.val z) :
    (step i f).val z = f.val z := by
  change (move i f).val z = _
  by_cases h : Free i f
  · rw [moved h, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
  · rw [fixed h]

theorem sweep_after (i d : ℕ) (f : Word P) (z : P) (hz : i+d < f.val z) :
    (sweep i d f).val z = f.val z := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    have he := ih (i+1) (by omega)
    change (step i (sweep (i+1) d f)).val z = _
    rw [step_after _ _ _ (by omega), he]

/-- A strict successor needs a distinct higher rank. -/
theorem finish (f : Word P) (z : P) : f.val z + (Set.Ioi z).ncard ≤ Nat.card P := by
  have bound : (Set.Ioi z).ncard ≤ (Set.Icc (f.val z + 1) (Nat.card P)).ncard := by
    refine Set.ncard_le_ncard_of_injOn f.val ?_ (inj f).injOn
    intro a ha
    have hl : z < a := ha
    have he := f.val.monotone hl.le
    have ne : f.val z ≠ f.val a := fun q => hl.ne (inj f q)
    exact ⟨by omega,(rank f a).2⟩
  rw [Set.ncard_Icc_nat] at bound
  have := (rank f z).2
  omega

end MixedMarks

namespace MixedMarks
open OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3
variable {P : Type} [PartialOrder P] [Finite P]

instance wordFin : Finite (Word P) := by
  exact Set.finite_coe_iff.mpr (linExt_finite (P := P))

theorem strictly (f : Word P) {a b : P} (h : a < b) : f.val a < f.val b :=
  lt_of_le_of_ne (f.val.monotone h.le) (fun k => h.ne (inj f k))

theorem promoted (i d : ℕ) (f : Word P) (z : P)
    (hi : 1 ≤ i) (start : f.val z = i+d)
    (early : ∀ a, a < z → f.val a < i) :
    (sweep i d f).val z = i ∧
    ∀ a, a ≠ z → (sweep i d f).val a =
      if i ≤ f.val a ∧ f.val a < i+d then f.val a + 1 else f.val a := by
  induction d generalizing i with
  | zero =>
    refine ⟨start,?_⟩
    intro a _
    change f.val a = _
    split <;> omega
  | succ d ih =>
    let v := sweep (i+1) d f
    obtain ⟨e,shift⟩ := ih (i+1) (by omega) (by omega)
      (fun a h => Nat.lt_succ_of_lt (early a h))
    change v.val z = i+1 at e
    obtain ⟨b,hb⟩ := place v i hi (by have := (rank v z).2; omega)
    have bz : ¬ b ≤ z := by
      intro le
      have ne : b ≠ z := by intro h; subst b; omega
      have l := early b (lt_of_le_of_ne le ne)
      have hv : v.val b = f.val b := before (i+1) d f b (by omega)
      omega
    have zb : ¬ z ≤ b := by
      intro h
      have := v.val.monotone h
      omega
    have free : Free i v := ⟨b,z,hb,e,bz,zb⟩
    refine ⟨(exchange hb e bz zb).2,?_⟩
    intro a ne
    change (move i v).val a = _
    have en : v.val a ≠ i+1 := fun he => ne (inj v (he.trans e.symm))
    have h : v.val a = _ := shift a ne
    rw [moved free, Equiv.swap_apply_def]
    split_ifs at * <;> omega

noncomputable def advance (P : Type) [PartialOrder P] [Finite P] (i r : ℕ) :
    Equiv.Perm (Word P) := sweep i (r-i)

theorem advance_rank {i r : ℕ} (f : Word P) (z : P)
    (hi : 1 ≤ i) (start : f.val z = r) (le : i ≤ r)
    (early : ∀ a, a < z → f.val a < i) :
    (advance P i r f).val z = i ∧ ∀ a, a ≠ z → (advance P i r f).val a =
      if i ≤ f.val a ∧ f.val a < r then f.val a + 1 else f.val a := by
  have h := promoted i (r-i) f z hi (by omega) early
  rw [Nat.add_sub_of_le le] at h
  exact h

def W (x y : P) := {f : Word P | f.val x = 1 ∧ f.val y = 2}
def front (x y b : P) := {f ∈ W x y | f.val b = 3}
def ready (x y b : P) := ∀ a, a < b → a = x ∨ a = y

theorem readyIn {x y b : P} (h : ready x y b) {f : Word P} (hf : f ∈ W x y) :
    ∀ a, a < b → f.val a < 3 := by
  intro a ha
  rcases h a ha with rfl|rfl
  · rw [hf.1]; omega
  · rw [hf.2]; omega

theorem keepW {x y : P} {f : Word P} (hf : f ∈ W x y) (i j : ℕ) (hi : 3 ≤ i) :
    advance P i j f ∈ W x y :=
  ⟨(before i (j-i) f x (by rw [hf.1]; omega)).trans hf.1,
   (before i (j-i) f y (by rw [hf.2]; omega)).trans hf.2⟩

/-- Put b at rank 3, then c at rank k. Both moves go towards the front.
The rank of c immediately after the first move is determined by i and j. -/
noncomputable def double (P : Type) [PartialOrder P] [Finite P] (i j k : ℕ) :
    Equiv.Perm (Word P) :=
  (advance P 3 i).trans (advance P k (if j < i then j+1 else j))

theorem packed {x y b c : P} (hb : ready x y b) (hc : ready x y c)
    {f : Word P} (hf : f ∈ W x y) {i j k : ℕ} (bi : f.val b = i) (cj : f.val c = j)
    (ib : 5 ≤ i) (jc : 5 ≤ j) (ne : i ≠ j) (lo : 4 ≤ k) (hi : k ≤ j) :
    double P i j k f ∈ front x y b ∧ (double P i j k f).val c = k := by
  let g := advance P 3 i f
  have w : g ∈ W x y := keepW hf _ _ le_rfl
  have cb : c ≠ b := by intro e; subst c; omega
  obtain ⟨b3,shift⟩ := advance_rank (i:=3) f b (by omega) bi (by omega) (readyIn hb hf)
  have gc : g.val c = if j < i then j+1 else j := by
    have h : g.val c = _ := shift c cb
    rw [cj] at h
    simpa [show 3 ≤ j by omega] using h
  have h := advance_rank (i:=k) g c (by omega) gc (by split <;> omega)
    (fun a ha => lt_of_lt_of_le (readyIn hc w a ha) (by omega))
  exact ⟨⟨keepW w k _ (by omega),
    (before k _ g b (by change g.val b = 3 at b3; omega)).trans b3⟩,h.1⟩
end MixedMarks

namespace MixedMarks
namespace Pack
def code (i j : ℕ) : ℕ × ℕ :=
  if i ≤ 7 then (i-5,j)
  else if j ≤ 7 then (j-5,if i = 8 then 4 else j)
  else if i = 8 then (3,j-5)
  else (3,if j = 8 then 7 else j-2)
def Window (i j : ℕ) : Prop := 5 ≤ i ∧ i ≤ 9 ∧ 5 ≤ j ∧ j ≤ 11 ∧ i ≠ j

theorem valid {i j : ℕ} (h : Window i j) :
    4 ≤ (code i j).2 ∧ ((code i j).1 ≤ 2 ∧ (code i j).2 ≤ j ∨
         (code i j).1 = 3 ∧ (code i j).2 ≤ i) := by
  unfold Window at h
  unfold code
  split_ifs <;> norm_num <;> omega

set_option maxHeartbeats 1200000 in
theorem recover {i j m n : ℕ} (h : Window i j) (g : Window m n)
    (same : code i j = code m n) : i = m ∧ j = n := by
  unfold Window at h g
  unfold code at same
  split_ifs at same <;> simp only [Prod.mk.injEq] at same <;> omega
end Pack

variable {P : Type} [PartialOrder P] [Finite P]
open Pack

noncomputable def route (P : Type) [PartialOrder P] [Finite P] (i j : ℕ) :
    Equiv.Perm (Word P) :=
  if (code i j).1 = 3 then double P j i (code i j).2 else double P i j (code i j).2

def lateTwo (x y b c : P) :=
    {f ∈ W x y | 5 ≤ f.val b ∧ 5 ≤ f.val c}

theorem packTwo {x y b c : P} (hb : ready x y b) (hc : ready x y c)
    (ne : b ≠ c)
    (bl : ∀ f ∈ W x y, f.val b ≤ 9) (cl : ∀ f ∈ W x y, f.val c ≤ 11) :
    (lateTwo x y b c).ncard ≤ 3 * (front x y b).ncard + (front x y c).ncard := by
  classical
  let A := lateTwo x y b c
  let B := front x y b ×ˢ Set.Icc 0 (2 : ℕ)
  let C := front x y c ×ˢ ({3} : Set ℕ)
  let φ := fun f : Word P =>
    (route P (f.val b) (f.val c) f, (code (f.val b) (f.val c)).1)
  have win (f) (hf : f ∈ A) : Window (f.val b) (f.val c) :=
    ⟨hf.2.1,bl f hf.1,hf.2.2,cl f hf.1,fun e => ne (inj f e)⟩
  have lands (f) (hf : f ∈ A) :
      φ f ∈ B ∪ C ∧ (if (φ f).2 = 3 then (φ f).1.val b else (φ f).1.val c) =
      (code (f.val b) (f.val c)).2 := by
    have w := win f hf
    obtain ⟨lo,h⟩ := valid w
    rcases h with ⟨k,le⟩|⟨k,le⟩
    · have hn : (code (f.val b) (f.val c)).1 ≠ 3 := by omega
      have q := packed hb hc hf.1 rfl rfl hf.2.1 hf.2.2 w.2.2.2.2 lo le
      dsimp only [φ,route]
      rw [if_neg hn, if_neg hn]
      exact ⟨Or.inl ⟨q.1,Nat.zero_le _,k⟩,q.2⟩
    · have q := packed hc hb hf.1 rfl rfl hf.2.2 hf.2.1 (Ne.symm w.2.2.2.2) lo le
      dsimp only [φ,route]
      rw [if_pos k, if_pos k]
      exact ⟨Or.inr ⟨q.1,k⟩,q.2⟩
  have one : Set.InjOn φ A := by
    intro f hf g hg e
    have same : code (f.val b) (f.val c) = code (g.val b) (g.val c) := by
      apply Prod.ext
      · exact congrArg Prod.snd e
      · rw [← (lands f hf).2,← (lands g hg).2,e]
    obtain ⟨u,v⟩ := recover (win f hf) (win g hg) same
    have d : route P (f.val b) (f.val c) f = route P (g.val b) (g.val c) g :=
      congrArg Prod.fst e
    rw [u,v] at d
    exact (route P _ _).injective d
  have bf : B.Finite := (Set.toFinite _).prod (Set.finite_Icc _ _)
  have cf : C.Finite := (Set.toFinite _).prod (Set.finite_singleton _)
  have h := Set.ncard_le_ncard_of_injOn φ (fun f hf => (lands f hf).1) one (bf.union cf)
  have add := Set.ncard_union_add_ncard_inter B C bf cf
  have bound : A.ncard ≤ B.ncard + C.ncard := by omega
  dsimp only [B,C] at bound
  rw [Set.ncard_prod,Set.ncard_prod,Set.ncard_singleton,Set.ncard_Icc_nat] at bound
  change (lateTwo x y b c).ncard ≤ _
  dsimp only [A] at bound
  omega

theorem packOne {x y b : P} (hb : ready x y b)
    (bl : ∀ f ∈ W x y, f.val b ≤ 7) :
    {f ∈ W x y | 5 ≤ f.val b}.ncard ≤ 3 * (front x y b).ncard := by
  let φ := fun f : Word P => (advance P 3 (f.val b) f, f.val b)
  let D := {f ∈ W x y | 5 ≤ f.val b}
  have into : Set.MapsTo φ D (front x y b ×ˢ Set.Icc 5 (7 : ℕ)) := by
    intro f hf
    have h := advance_rank (i:=3) f b (by omega) rfl (by have := hf.2; omega) (readyIn hb hf.1)
    exact ⟨⟨keepW hf.1 _ _ le_rfl,h.1⟩,hf.2,bl f hf.1⟩
  have one : Set.InjOn φ D := by
    intro f _ g _ e
    have u : f.val b = g.val b := congrArg Prod.snd e
    have d : advance P 3 (f.val b) f = advance P 3 (g.val b) g := congrArg Prod.fst e
    rw [u] at d
    exact (advance P _ _).injective d
  have h := Set.ncard_le_ncard_of_injOn φ into one
    ((Set.toFinite _).prod (Set.finite_Icc _ _))
  rw [Set.ncard_prod,Set.ncard_Icc_nat,mul_comm] at h
  exact h
end MixedMarks

namespace MixedMarks
variable {P : Type} [PartialOrder P] [Finite P]

def Lead (x y : P) := {f : Word P | f.val x < f.val y}
def layer (x y : P) (k : ℕ) := {f ∈ Lead x y | f.val y = k}
def gap (x y : P) (k : ℕ) := {f ∈ W x y | ∀ a, y < a → k < f.val a}

theorem starts {x y : P} (base : ∀ a, x ≤ a ∨ y ≤ a) {f : Word P} (h : f ∈ Lead x y) :
    f.val x = 1 := by
  obtain ⟨z,hz⟩ := place f 1 le_rfl ((rank f x).1.trans (rank f x).2)
  have hx := (rank f x).1
  change f.val x < f.val y at h
  rcases base z with a|a
  · have := f.val.monotone a
    omega
  · have := f.val.monotone a
    omega

theorem layerBound {x y : P} (base : ∀ a, x ≤ a ∨ y ≤ a)
    (miny : ∀ a, ¬a < y) (k : ℕ) :
    (layer x y k).ncard ≤ (gap x y k).ncard := by
  have moves : Set.MapsTo (advance P 2 k) (layer x y k) (gap x y k) := by
    intro f h
    have ex := starts base h.1
    have ey : f.val y = k := h.2
    have lead : f.val x < f.val y := h.1
    have e := (advance_rank (i:=2) f y (by omega) ey (by omega)
      (fun a ha => (miny a ha).elim)).1
    refine ⟨⟨(before 2 _ f x (by omega)).trans ex,e⟩,?_⟩
    intro z hzy
    have h1 := strictly f hzy
    have eq : (advance P 2 k f).val z = f.val z := sweep_after 2 (k-2) f z (by omega)
    omega
  exact Set.ncard_le_ncard_of_injOn _ moves (advance P 2 k).injective.injOn

theorem cap {x y : P} (base : ∀ a, x ≤ a ∨ y ≤ a)
    (miny : ∀ a, ¬a < y) (ey : Nat.card P ≤ (Set.Ioi y).ncard + 4) :
    (Lead x y).ncard ≤ (W x y).ncard + (gap x y 3).ncard + (gap x y 4).ncard := by
  have sub : Lead x y ⊆ W x y ∪ layer x y 3 ∪ layer x y 4 := by
    intro f h
    have ex := starts base h
    have high := finish f y
    have low : f.val x < f.val y := h
    have alt : f.val y = 2 ∨ f.val y = 3 ∨ f.val y = 4 := by omega
    rcases alt with a|a|a
    · exact Or.inl (Or.inl ⟨ex,a⟩)
    · exact Or.inl (Or.inr ⟨h,a⟩)
    · exact Or.inr ⟨h,a⟩
  have le := Set.ncard_mono sub
  have h := Set.ncard_union_add_ncard_inter (W x y) (layer x y 3)
  have j := Set.ncard_union_add_ncard_inter (W x y ∪ layer x y 3) (layer x y 4)
  have a := layerBound base miny 3
  have b := layerBound base miny 4
  omega

theorem small {x y : P} (base : ∀ a, x ≤ a ∨ y ≤ a)
    (miny : ∀ a, ¬a < y) (ey : Nat.card P ≤ (Set.Ioi y).ncard + 3) :
    (Lead x y).ncard ≤ 2 * (W x y).ncard := by
  have le : (gap x y 3).ncard ≤ (W x y).ncard := Set.ncard_mono (fun _ h => h.1)
  have sub : Lead x y ⊆ W x y ∪ layer x y 3 := by
    intro f hf
    have ex := starts base hf
    have a := finish f y
    have b : f.val x < f.val y := hf
    by_cases hh : f.val y = 3
    · exact Or.inr ⟨hf,hh⟩
    · exact Or.inl ⟨ex,by omega⟩
  have h₁ := Set.ncard_mono sub
  have h₂ := Set.ncard_union_add_ncard_inter (W x y) (layer x y 3)
  have h₃ := layerBound base miny 3
  omega

theorem flipSize {x y : P} (xy : ¬x ≤ y) (yx : ¬y ≤ x) :
    (W x y).ncard ≤ (W y x).ncard := by
  have m : Set.MapsTo (step 1) (W x y) (W y x) := by
    intro f h
    have e := exchange (i := 1) h.1 h.2 xy yx
    exact ⟨e.2,e.1⟩
  exact Set.ncard_le_ncard_of_injOn _ m (step 1).injective.injOn

theorem extra {x y b : P} (xy : ¬x ≤ y) (yx : ¬y ≤ x) (xb : ¬x ≤ b) (bx : ¬b ≤ x) :
    (W x y).ncard + (front x y b).ncard ≤ (Lead y x).ncard := by
  have first := flipSize xy yx
  have moves : Set.MapsTo ((step 1).trans (step 2)) (front x y b) (layer y x 3) := by
    intro f h
    have ex : (step 1 f).val x = 2 := (exchange (i:=1) h.1.1 h.1.2 xy yx).1
    have ey : (step 1 f).val y = 1 := (exchange (i:=1) h.1.1 h.1.2 xy yx).2
    have eb : (step 1 f).val b = 3 := (step_after 1 f b (by rw [h.2]; omega)).trans h.2
    have ex' : (step 2 (step 1 f)).val x = 3 := (exchange (i:=2) ex eb xb bx).1
    have ey' : (step 2 (step 1 f)).val y = 1 := (step_lt 2 _ _ (by omega)).trans ey
    exact ⟨show (step 2 (step 1 f)).val y < (step 2 (step 1 f)).val x by omega,ex'⟩
  have count := Set.ncard_le_ncard_of_injOn _ moves
    ((step 1).trans (step 2)).injective.injOn
  have dis : Disjoint (W y x) (layer y x 3) :=
    Set.disjoint_left.mpr fun f h g => absurd (h.2.symm.trans g.2) (by decide)
  have sub : W y x ∪ layer y x 3 ⊆ Lead y x := by
    rintro f (hf|hf)
    · change f.val y < f.val x
      rw [hf.1, hf.2];omega
    · exact hf.1
  have h := Set.ncard_mono sub
  rw [Set.ncard_union_eq dis] at h
  omega

theorem freeSlots {x y b : P} (yb : y < b) :
    (gap x y 3).ncard + (front x y b).ncard ≤ (W x y).ncard := by
  have dis : Disjoint (gap x y 3) (front x y b) :=
    Set.disjoint_left.mpr fun _ h g => (h.2 b yb).ne g.2.symm
  have sub : gap x y 3 ∪ front x y b ⊆ W x y := by
    rintro _ (h|h) <;> exact h.1
  rw [← Set.ncard_union_eq dis]
  exact Set.ncard_mono sub

theorem twoSlots {x y b c : P} (yb : y < b) (yc : y < c) (bc : b ≠ c) :
    (gap x y 3).ncard + (front x y b).ncard + (front x y c).ncard ≤ (W x y).ncard := by
  have dis : Disjoint (gap x y 3) (front x y b) :=
    Set.disjoint_left.mpr fun _ h g => (h.2 b yb).ne g.2.symm
  have dc : Disjoint (gap x y 3 ∪ front x y b) (front x y c) := by
    refine Set.disjoint_left.mpr ?_
    rintro f (h|h) g
    · exact (h.2 c yc).ne g.2.symm
    · exact bc (inj f (h.2.trans g.2.symm))
  have sub : gap x y 3 ∪ front x y b ∪ front x y c ⊆ W x y := by
    rintro _ ((h|h)|h) <;> exact h.1
  rw [← Set.ncard_union_eq dis,← Set.ncard_union_eq dc]
  exact Set.ncard_mono sub
end MixedMarks

namespace MixedMarks
open OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3

variable {P : Type} [PartialOrder P] [Finite P]
theorem lead_eq (x y : P) (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P)) :
    {f ∈ F | f x < f y}.ncard = (Lead x y).ncard := by
  have h : {f ∈ F | f x < f y} = Subtype.val '' (Lead x y) := by
    ext f
    constructor
    · intro a
      exact ⟨⟨f,(full f).mp a.1⟩,a.2,rfl⟩
    · rintro ⟨g,hg,rfl⟩
      exact ⟨(full g.val).mpr g.property,hg⟩
  rw [h,Set.ncard_image_of_injective _ Subtype.val_injective]

theorem fraction {x y : P} (xy : x ≠ y)
    (v : (Lead x y).ncard ≤ 2 * (Lead y x).ncard)
    (w : (Lead y x).ncard ≤ 2 * (Lead x y).ncard)
    (F : Set (P →o ℕ)) (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P)) :
    ({f ∈ F | f x < f y}.ncard / F.ncard : ℚ) ∈ Set.Icc (1/3) (2/3) := by
  have hF : F = {f : P →o ℕ | Set.range f = Set.Icc 1 (Nat.card P)} := Set.ext full
  have fin : F.Finite := hF.symm ▸ linExt_finite
  have pos : 0 < F.ncard := (Set.ncard_pos fin).mpr (by rw [hF]; exact linExt_nonempty P)
  let C (a b : P) := {f ∈ F | f a < f b}.ncard
  have sum : C x y + C y x = F.ncard := by
    have dis : Disjoint {f ∈ F | f x < f y} {f ∈ F | f y < f x} :=
      Set.disjoint_left.mpr fun _ a b => (not_lt_of_ge a.2.le) b.2
    dsimp [C]
    rw [← Set.ncard_union_eq dis (fin.sep _) (fin.sep _)]
    apply congrArg Set.ncard
    ext f
    constructor
    · rintro (h|h) <;> exact h.1
    · intro hf
      have ne : f x ≠ f y := fun h => xy (linExt_injective (σ := f) ((full f).mp hf) h)
      exact (lt_or_gt_of_ne ne).imp (fun h => ⟨hf,h⟩) (fun h => ⟨hf,h⟩)
  have h₁ : C x y = (Lead x y).ncard := lead_eq x y F full
  have h₂ : C y x = (Lead y x).ncard := lead_eq y x F full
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

/-- Two minima x and y have at most one and two other labels respectively
outside their upper sets, after excluding each other. An available label b
above y can be supplemented by a different available label c.
No height, width or cardinality bound is imposed. -/
theorem twoMinima (x y b : P)
    (hx : ∀ a, ¬a < x) (hy : ∀ a, ¬a < y) (ne : x ≠ y)
    (base : ∀ a, x ≤ a ∨ y ≤ a)
    (sx : Nat.card P ≤ (Set.Ioi x).ncard + 3)
    (sy : Nat.card P ≤ (Set.Ioi y).ncard + 4)
    (yb : y < b) (xb : ¬x ≤ b) (hb : ready x y b)
    (window : Nat.card P ≤ (Set.Ioi b).ncard + 7 ∨
      (Nat.card P ≤ (Set.Ioi b).ncard + 9 ∧
        ∃ c, b ≠ c ∧ y < c ∧ ready x y c ∧ Nat.card P ≤ (Set.Ioi c).ncard + 11))
    (F : Set (P →o ℕ)) (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P)) :
    ({f ∈ F | f x < f y}.ncard / F.ncard : ℚ) ∈ Set.Icc (1/3) (2/3) := by
  have xy : ¬x ≤ y := fun h => hy x (lt_of_le_of_ne h ne)
  have yx : ¬y ≤ x := fun h => hx y (lt_of_le_of_ne h ne.symm)
  have bx : ¬b ≤ x := fun h => yx (le_trans yb.le h)
  have low := extra xy yx xb bx
  have basic := cap base hy sy
  have u : (W x y).ncard ≤ (Lead x y).ncard := by
    apply Set.ncard_mono
    intro f h
    change f.val x < f.val y
    rw [h.1,h.2]; omega
  have v := small (x:=y) (y:=x) (fun a => (base a).symm) hx sx
  have q := flipSize yx xy
  refine fraction ne ?_ (by omega) F full
  rcases window with h|⟨h,c,bc,yc,hc,cl⟩
  · have k := freeSlots (x:=x) yb
    have t := packOne hb (by intro f _; have := finish f b; omega)
    have le : (gap x y 4).ncard ≤ {f ∈ W x y | 5 ≤ f.val b}.ncard :=
      Set.ncard_mono (fun f a => ⟨a.1,a.2 b yb⟩)
    omega
  · have k := twoSlots (x:=x) yb yc bc
    have t := packTwo hb hc bc (by intro f _; have := finish f b; omega)
      (by intro f _; have := finish f c; omega)
    have le : (gap x y 4).ncard ≤ (lateTwo x y b c).ncard :=
      Set.ncard_mono (fun f a => ⟨a.1,a.2 b yb,a.2 c yc⟩)
    omega

end MixedMarks

namespace MixedMarks

variable {P : Type} [PartialOrder P] [Finite P]

def Balanced (F : Set (P →o ℕ)) (x y : P) :=
  ({f ∈ F | f x < f y}.ncard / F.ncard : ℚ) ∈ Set.Icc (1/3) (2/3)

end MixedMarks

/- An additional consequence of the same normalization for the remaining
case. If b can be eighth and there is no second witness above y, the
minima themselves need not be the pair we certify. When a and c are
the two incomparable labels outside the upper set of y apart from x,
a strong preference between the minima forces a and c to balance.
The proof counts extensions by the first four positions. -/
namespace MixedMarks.Eighth
variable {P : Type} [PartialOrder P] [Finite P] {x y a c b : P}

def two (x y a c : P) := {f ∈ front x y a | f.val c = 4}
def ahead (x y a c : P) := {f ∈ front x y a | 3 < f.val c}

theorem orderSwap (ac : ¬a ≤ c) (ca : ¬c ≤ a) :
    (two x y a c).ncard ≤ (two x y c a).ncard := by
  have h : Set.MapsTo (step 3) (two x y a c) (two x y c a) := by
    intro f hf
    have h := exchange (i:=3) hf.1.2 hf.2 ac ca
    refine ⟨⟨⟨?_,?_⟩,h.2⟩,h.1⟩
    · exact (step_lt 3 f x (by rw [hf.1.1.1]; decide)).trans hf.1.1.1
    · exact (step_lt 3 f y (by rw [hf.1.1.2]; decide)).trans hf.1.1.2
  exact Set.ncard_le_ncard_of_injOn _ h (step 3).injective.injOn

theorem boundW (hb : ready x y b) (yb : y < b)
    (bl : Nat.card P ≤ (Set.Ioi b).ncard + 8) :
    (W x y).ncard ≤ 6 * (front x y b).ncard := by
  let φ := fun f : Word P => (advance P 3 (f.val b) f, f.val b)
  have into : Set.MapsTo φ (W x y) (front x y b ×ˢ Set.Icc 3 (8 : ℕ)) := by
    intro f hf
    have low := strictly f yb
    have ey := hf.2
    have top := finish f b
    have h := advance_rank (i:=3) f b (by omega) rfl (by omega) (readyIn hb hf)
    exact ⟨⟨keepW hf _ _ le_rfl,h.1⟩,show 3 ≤ f.val b by omega,show f.val b ≤ 8 by omega⟩
  have one : Set.InjOn φ (W x y) := by
    intro f _ g _ e
    have u : f.val b = g.val b := congrArg Prod.snd e
    have d : advance P 3 (f.val b) f = advance P 3 (g.val b) g := congrArg Prod.fst e
    rw [u] at d
    exact (advance P _ _).injective d
  have h := Set.ncard_le_ncard_of_injOn _ into one
    ((Set.toFinite _).prod (Set.finite_Icc _ _))
  rw [Set.ncard_prod,Set.ncard_Icc_nat,mul_comm] at h
  exact h

theorem frontBound (hb : ready x y b) (yb : y < b) (ya : ¬y ≤ a) (yc : ¬y ≤ c)
    (bl : Nat.card P ≤ (Set.Ioi b).ncard + 8) :
    5 * (two x y a c).ncard ≤ 4 * (ahead x y a c).ncard := by
  let φ := fun f : Word P => (advance P 4 (f.val b) f, f.val b)
  let R := ahead x y a c \ two x y a c
  have into : Set.MapsTo φ (two x y a c) (R ×ˢ Set.Icc 5 (8 : ℕ)) := by
    intro f hf
    have low := strictly f yb
    have ey := hf.1.1.2
    have ea := hf.1.2
    have ec := hf.2
    have top := finish f b
    have ab : a ≠ b := by rintro rfl; exact ya yb.le
    have cb : c ≠ b := by rintro rfl; exact yc yb.le
    have h1 : f.val a ≠ f.val b := fun h => ab (inj f h)
    have h2 : f.val c ≠ f.val b := fun h => cb (inj f h)
    obtain ⟨_,moves⟩ := advance_rank (i:=4) f b (by omega) rfl (by omega)
      (fun t ht => Nat.lt_succ_of_lt (readyIn hb hf.1.1 t ht))
    have e : (advance P 4 (f.val b) f).val c = 5 := by rw [moves c cb]; split <;> omega
    have h : advance P 4 (f.val b) f ∈ front x y a :=
      ⟨keepW hf.1.1 _ _ (by decide),by rw [moves a ab]; split <;> omega⟩
    exact ⟨⟨⟨h,show 3 < (advance P 4 (f.val b) f).val c by omega⟩,
      fun hh => absurd (e.symm.trans hh.2) (by decide)⟩,show 5 ≤ f.val b by omega,show f.val b ≤ 8 by omega⟩
  have one : Set.InjOn φ (two x y a c) := by
    intro f _ g _ e
    have u : f.val b = g.val b := congrArg Prod.snd e
    have d : advance P 4 (f.val b) f = advance P 4 (g.val b) g := congrArg Prod.fst e
    rw [u] at d
    exact (advance P _ _).injective d
  have h := Set.ncard_le_ncard_of_injOn _ into one
    ((Set.toFinite _).prod (Set.finite_Icc _ _))
  rw [Set.ncard_prod,Set.ncard_Icc_nat] at h
  have sub : two x y a c ⊆ ahead x y a c := fun _ hf => ⟨hf.1, by rw [hf.2]; decide⟩
  have sum : R.ncard + (two x y a c).ncard = (ahead x y a c).ncard :=
    Set.ncard_sdiff_add_ncard_of_subset sub
  omega

def cut (a c y : P) (i : ℕ) := {f ∈ Lead a c | f.val y = i}
theorem four :
    (cut a c y 1).ncard + (cut a c y 2).ncard + (cut a c y 3).ncard +
    (cut a c y 4).ncard ≤ (Lead a c).ncard := by
  have d : Disjoint (cut a c y 1) (cut a c y 2) :=
    Set.disjoint_left.mpr fun _ h g => absurd (h.2.symm.trans g.2) (by decide)
  have e : Disjoint (cut a c y 1 ∪ cut a c y 2) (cut a c y 3) := by
    apply Set.disjoint_left.mpr
    rintro f (h|h) g <;> exact absurd (h.2.symm.trans g.2) (by decide)
  have k : Disjoint (cut a c y 1 ∪ cut a c y 2 ∪ cut a c y 3) (cut a c y 4) := by
    apply Set.disjoint_left.mpr
    rintro f ((h|h)|h) g <;> exact absurd (h.2.symm.trans g.2) (by decide)
  rw [← Set.ncard_union_eq d,← Set.ncard_union_eq e,← Set.ncard_union_eq k]
  apply Set.ncard_mono
  rintro _ (((h|h)|h)|h) <;> exact h.1

theorem leading (xy : ¬x ≤ y) (yx : ¬y ≤ x) (ya : ¬y ≤ a) (ay : ¬a ≤ y)
    (yc : ¬y ≤ c) (cy : ¬c ≤ y) :
    3 * (ahead x y a c).ncard + (two x y a c).ncard ≤ (Lead a c).ncard := by
  have one : Set.MapsTo (step 1) (ahead x y a c) (cut a c y 1) := by
    intro f hf
    have h : (step 1 f).val y = 1 := (exchange (i:=1) hf.1.1.1 hf.1.1.2 xy yx).2
    have ea := hf.1.2
    have ec := hf.2
    refine ⟨?_,h⟩
    change (step 1 f).val a < (step 1 f).val c
    rw [step_after 1 f a (by omega),step_after 1 f c (by omega)]
    omega
  have sec : ahead x y a c ⊆ cut a c y 2 := by
    intro f h
    exact ⟨show f.val a < f.val c by rw [h.1.2];exact h.2,h.1.1.2⟩
  have third : Set.MapsTo (step 2) (ahead x y a c) (cut a c y 3) := by
    intro f hf
    have ea : (step 2 f).val a = 2 := (exchange (i:=2) hf.1.1.2 hf.1.2 ya ay).2
    have ey : (step 2 f).val y = 3 := (exchange (i:=2) hf.1.1.2 hf.1.2 ya ay).1
    have ec := hf.2
    refine ⟨?_,ey⟩
    change (step 2 f).val a < (step 2 f).val c
    rw [ea,step_after 2 f c ec]
    omega
  have fourth : Set.MapsTo ((step 2).trans (step 3)) (two x y a c) (cut a c y 4) := by
    intro f hf
    have ea : (step 2 f).val a = 2 := (exchange (i:=2) hf.1.1.2 hf.1.2 ya ay).2
    have ey : (step 2 f).val y = 3 := (exchange (i:=2) hf.1.1.2 hf.1.2 ya ay).1
    have ec : (step 2 f).val c = 4 := (step_after 2 f c (by rw [hf.2];decide)).trans hf.2
    have ey' : (step 3 (step 2 f)).val y = 4 := (exchange (i:=3) ey ec yc cy).1
    have ec' : (step 3 (step 2 f)).val c = 3 := (exchange (i:=3) ey ec yc cy).2
    refine ⟨?_,ey'⟩
    change (step 3 (step 2 f)).val a < (step 3 (step 2 f)).val c
    rw [ec',step_lt 3 _ a (by omega),ea];decide
  have p := Set.ncard_le_ncard_of_injOn _ one (step 1).injective.injOn
  have q := Set.ncard_mono sec
  have r := Set.ncard_le_ncard_of_injOn _ third (step 2).injective.injOn
  have s := Set.ncard_le_ncard_of_injOn _ fourth ((step 2).trans (step 3)).injective.injOn
  have t := four (a:=a) (c:=c) (y:=y)
  omega

theorem pairSum (z w : P) (ne : z ≠ w) :
    (Lead z w).ncard + (Lead w z).ncard = Nat.card (Word P) := by
  have d : Disjoint (Lead z w) (Lead w z) :=
    Set.disjoint_left.mpr fun f h g => (not_lt_of_ge (le_of_lt (show f.val z < f.val w from h))) g
  have eq : Lead z w ∪ Lead w z = Set.univ := by
    ext f
    exact iff_of_true (lt_or_gt_of_ne (show f.val z ≠ f.val w from fun e => ne (inj f e))) trivial
  rw [← Set.ncard_union_eq d,eq,Set.ncard_univ]

theorem gapPair (yb : y < b) (rest : ∀ z, ¬ y ≤ z → z = x ∨ z = a ∨ z = c) :
    (gap x y 4).ncard ≤ (two x y a c).ncard + (two x y c a).ncard := by
  have sub : gap x y 4 ⊆ two x y a c ∪ two x y c a := by
    intro f hf
    have l (z) (p : 3 ≤ f.val z) (q : f.val z ≤ 4) : z = a ∨ z = c := by
      have yz : ¬y ≤ z := by
        intro le
        have zy : y ≠ z := fun e => by rw [← e,hf.1.2] at p; omega
        have := hf.2 z (lt_of_le_of_ne le zy)
        omega
      rcases rest z yz with h|h
      · rw [h,hf.1.1] at p; omega
      · exact h
    have size : 4 ≤ Nat.card P := by
      have := hf.2 b yb
      have := (rank f b).2
      omega
    obtain ⟨u,hu⟩ := place f 3 (by decide) (by omega)
    obtain ⟨v,hv⟩ := place f 4 (by decide) size
    rcases l u (by omega) (by omega) with rfl|rfl <;>
      rcases l v (by omega) (by omega) with h|h <;>
      rw [h] at hv
    · omega
    · exact Or.inl ⟨⟨hf.1,hu⟩,hv⟩
    · exact Or.inr ⟨⟨hf.1,hu⟩,hv⟩
    · omega
  have h := Set.ncard_mono sub
  have e := Set.ncard_union_add_ncard_inter (two x y a c) (two x y c a)
  omega

/-- Without an auxiliary label above y, allowing rank eight still guarantees
a balanced pair if the two other points outside y's upper set are incomparable. -/
theorem eighthPair (x y b a c : P) (hx : ∀ z, ¬z < x) (hy : ∀ z, ¬z < y)
    (ne : x ≠ y) (base : ∀ z, x ≤ z ∨ y ≤ z)
    (sx : Nat.card P ≤ (Set.Ioi x).ncard + 3)
    (sy : Nat.card P ≤ (Set.Ioi y).ncard + 4)
    (yb : y < b) (xb : ¬x ≤ b) (hb : ready x y b)
    (bl : Nat.card P ≤ (Set.Ioi b).ncard + 8)
    (ya : ¬y ≤ a) (yc : ¬y ≤ c) (ac : ¬a ≤ c) (ca : ¬c ≤ a)
    (rest : ∀ z, ¬ y ≤ z → z = x ∨ z = a ∨ z = c)
    (F : Set (P →o ℕ)) (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P)) :
    Balanced F x y ∨ Balanced F a c := by
  have xy : ¬x ≤ y := fun h => hy x (lt_of_le_of_ne h ne)
  have yx : ¬y ≤ x := fun h => hx y (lt_of_le_of_ne h ne.symm)
  have bx : ¬b ≤ x := fun h => yx (le_trans yb.le h)
  have ay : ¬a ≤ y := fun h => hy a (lt_of_le_of_ne h (fun e => ya e.ge))
  have cy : ¬c ≤ y := fun h => hy c (lt_of_le_of_ne h (fun e => yc e.ge))
  have low := extra xy yx xb bx
  by_cases good : (Lead x y).ncard ≤ 2 * (Lead y x).ncard
  · left
    have t := small (x:=y) (y:=x) (fun a => (base a).symm) hx sx
    have q := flipSize yx xy
    have u : (W x y).ncard ≤ (Lead x y).ncard := by
      apply Set.ncard_mono
      intro f h
      change f.val x < f.val y
      rw [h.1,h.2]; decide
    exact fraction ne good (by omega) F full
  right
  have lim := cap base hy sy
  have ra := freeSlots (x:=x) yb
  have rb := boundW hb yb bl
  have rc := gapPair yb rest
  have eq : (two x y a c).ncard = (two x y c a).ncard :=
    Nat.le_antisymm (orderSwap ac ca) (orderSwap ca ac)
  have v : (Lead x y).ncard ≤ 2 * (Lead a c).ncard := by
    have u := leading xy yx ya ay yc cy
    have p := frontBound hb yb ya yc bl
    omega
  have w : (Lead x y).ncard ≤ 2 * (Lead c a).ncard := by
    have u := leading xy yx yc cy ya ay
    have p := frontBound hb yb yc ya bl
    omega
  have acn : a ≠ c := fun e => ac e.le
  have q := pairSum a c acn
  have r := pairSum x y ne
  exact fraction acn (by omega) (by omega) F full

end MixedMarks.Eighth

/- A directional extension. If x wins by more than two to one and y
is forced into the first four places, inspect the two other points
outside the upper set of y. A chain gives a direct comparison with y.
For incomparable points, sufficiently many early successors of y force
those two points to balance. An integer weight represents its share
of one common denominator. The summation lemma is from PR 303236. -/
namespace MixedMarks
theorem fiberSize {α β : Type} (S : Finset β) (U : β → Set α)
    (fin : ∀ b, (U b).Finite) :
    {q : α × β | q.2 ∈ S ∧ q.1 ∈ U q.2}.ncard = ∑ b ∈ S, (U b).ncard := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    let A := U a ×ˢ ({a} : Set β)
    let D := {q : α × β | q.2 ∈ S ∧ q.1 ∈ U q.2}
    have e : {q : α × β | q.2 ∈ insert a S ∧ q.1 ∈ U q.2} = A ∪ D := by
      ext ⟨x,b⟩
      simp only [A,D,Set.mem_ofPred_eq,Finset.mem_insert,Set.mem_union,Set.mem_prod,
        Set.mem_singleton_iff]
      by_cases h : b = a
      · subst b
        simp
      · simp [h]
    have d : Disjoint A D := by
      refine Set.disjoint_left.mpr ?_
      rintro ⟨x,b⟩ ⟨_,hb⟩ ⟨hs,_⟩
      exact ha ((show b = a from hb) ▸ (show b ∈ S from hs))
    have fd : D.Finite := by
      apply Set.Finite.subset (((S.finite_toSet).biUnion (t := U) (fun b _ => fin b)).prod S.finite_toSet)
      intro q h
      exact ⟨Set.mem_biUnion h.1 h.2,h.1⟩
    rw [e, Set.ncard_union_eq d ((fin a).prod (Set.finite_singleton _)) fd,
       Finset.sum_insert ha, show D.ncard = _ from ih]
    simp [A,Set.ncard_prod]
end MixedMarks

/- Weighted early successors for a strongly preferred minimum.
Credit @markjspivey-xwisee, with Codex assistance. Apache-2.0. -/
namespace MixedMarks.Weighted
open Eighth
variable {P : Type} [PartialOrder P] [Finite P] {x y b : P}

noncomputable def L (z : P) := Nat.card P - (Set.Ioi z).ncard

def Score (x y : P) :=
  ∃ (S : Finset P) (w : P → ℕ) (q : ℕ), 0 < q ∧ q ≤ ∑ b ∈ S, w b ∧
    ∀ b ∈ S, y < b ∧ ready x y b ∧
      (w b * (L b - 2) ≤ 2*q ∨ (¬x ≤ b ∧ w b * (L b - 2) ≤ 5*q))

theorem frontCap (hb : ready x y b) (yb : y < b) :
    (W x y).ncard ≤ (L b - 2) * (front x y b).ncard := by
  let φ := fun f : Word P => (advance P 3 (f.val b) f, f.val b)
  have into : Set.MapsTo φ (W x y) (front x y b ×ˢ Set.Icc 3 (L b)) := by
    intro f hf
    have low := strictly f yb
    have ey := hf.2
    have top := finish f b
    have h := advance_rank (i:=3) f b (by omega) rfl (by omega) (readyIn hb hf)
    exact ⟨⟨keepW hf _ _ le_rfl,h.1⟩,show 3 ≤ f.val b by omega,
      show f.val b ≤ L b by unfold L; omega⟩
  have one : Set.InjOn φ (W x y) := by
    intro f _ g _ e
    have u : f.val b = g.val b := congrArg Prod.snd e
    have d : advance P 3 (f.val b) f = advance P 3 (g.val b) g := congrArg Prod.fst e
    rw [u] at d
    exact (advance P _ _).injective d
  have h := Set.ncard_le_ncard_of_injOn _ into one
    ((Set.toFinite _).prod (Set.finite_Icc _ _))
  rw [Set.ncard_prod,Set.ncard_Icc_nat,mul_comm,show L b + 1 - 3 = L b - 2 by omega] at h
  exact h

theorem budget (xy : ¬x ≤ y) (yx : ¬y ≤ x) (sc : Score x y) :
    (W x y).ncard + 2 * (gap x y 3).ncard + 3 * (W x y).ncard ≤
    2 * (W x y).ncard + 3 * (Lead y x).ncard := by
  classical
  obtain ⟨S,w,q,pos,big,h⟩ := sc
  let H (d : P) := (front x y d).ncard
  let I := S.filter (fun d => ¬x ≤ d)
  let U (J : Finset P) := {f : Word P | ∃ d ∈ J, f ∈ front x y d}
  have count (J : Finset P) : (∑ d ∈ J, H d) ≤ (U J).ncard := by
    rw [show (∑ d ∈ J, H d) = _ from
      (MixedMarks.fiberSize J (front x y) (fun _ => Set.toFinite _)).symm]
    refine Set.ncard_le_ncard_of_injOn Prod.fst ?_ ?_ (Set.toFinite _)
    · exact fun z hz => ⟨z.2,hz.1,hz.2⟩
    · rintro ⟨f,d⟩ hf ⟨g,e⟩ hg eq
      change f = g at eq
      subst g
      have ne : d = e := inj f (hf.2.2.trans hg.2.2.symm)
      rw [ne]
  have a : (gap x y 3).ncard + (∑ d ∈ S, H d) ≤ (W x y).ncard := by
    have dis : Disjoint (gap x y 3) (U S) := by
      apply Set.disjoint_left.mpr
      rintro f hf ⟨d,dh,fd⟩
      exact (hf.2 d (h d dh).1).ne fd.2.symm
    have sub : gap x y 3 ∪ U S ⊆ W x y := by
      rintro f (hf|⟨d,_,hf⟩) <;> exact hf.1
    have bound := Set.ncard_mono sub
    rw [Set.ncard_union_eq dis] at bound
    exact (Nat.add_le_add_left (count S) _).trans bound
  have b : (W x y).ncard + (∑ d ∈ I, H d) ≤ (Lead y x).ncard := by
    have first := flipSize xy yx
    have moves : Set.MapsTo ((step 1).trans (step 2)) (U I) (layer y x 3) := by
      rintro f ⟨d,hd,hf⟩
      obtain ⟨mem,xd⟩ := Finset.mem_filter.mp hd
      have dx : ¬d ≤ x := fun le => yx ((h d mem).1.le.trans le)
      have ex : (step 1 f).val x = 2 := (exchange (i:=1) hf.1.1 hf.1.2 xy yx).1
      have ey : (step 1 f).val y = 1 := (exchange (i:=1) hf.1.1 hf.1.2 xy yx).2
      have ed : (step 1 f).val d = 3 := (step_after 1 f d (by rw [hf.2]; omega)).trans hf.2
      have ex' : (step 2 (step 1 f)).val x = 3 := (exchange (i:=2) ex ed xd dx).1
      have ey' : (step 2 (step 1 f)).val y = 1 := (step_lt 2 _ _ (by omega)).trans ey
      exact ⟨show (step 2 (step 1 f)).val y < (step 2 (step 1 f)).val x by omega,ex'⟩
    have t := Set.ncard_le_ncard_of_injOn _ moves
      ((step 1).trans (step 2)).injective.injOn
    have dis : Disjoint (W y x) (layer y x 3) :=
      Set.disjoint_left.mpr fun f h g => absurd (h.2.symm.trans g.2) (by decide)
    have sub : W y x ∪ layer y x 3 ⊆ Lead y x := by
      rintro f (hf|hf)
      · change f.val y < f.val x
        rw [hf.1, hf.2]; omega
      · exact hf.1
    have v := Set.ncard_mono sub
    rw [Set.ncard_union_eq dis] at v
    exact (Nat.add_le_add first ((count I).trans t)).trans v
  have per (d : P) (hd : d ∈ S) :
      w d * (W x y).ncard ≤ q * (2 * H d + 3 * (if ¬x ≤ d then H d else 0)) := by
    obtain ⟨yd,rd,k⟩ := h d hd
    have t := Nat.mul_le_mul_left (w d) (frontCap rd yd)
    change w d * (W x y).ncard ≤ w d * ((L d - 2) * H d) at t
    rw [← mul_assoc] at t
    rcases k with v|⟨xd,v⟩
    · apply (t.trans (Nat.mul_le_mul_right _ v)).trans
      rw [mul_comm 2 q, mul_assoc]
      exact Nat.mul_le_mul_left q (Nat.le_add_right _ _)
    · rw [if_pos xd]
      have z := t.trans (Nat.mul_le_mul_right _ v)
      rw [mul_comm 5 q,mul_assoc] at z
      rwa [show 2 * H d + 3 * H d = 5 * H d by omega]
  have all := Finset.sum_le_sum (s:=S) per
  rw [← Finset.sum_mul,← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,
      ← Finset.mul_sum,← Finset.sum_filter] at all
  have ww := (Nat.mul_le_mul_right _ big).trans all
  have k : (W x y).ncard ≤ 2 * (∑ d ∈ S, H d) + 3 * (∑ d ∈ I, H d) :=
    Nat.le_of_mul_le_mul_left ww pos
  omega
end MixedMarks.Weighted


namespace MixedMarks.Weighted
open Eighth
variable {P : Type} [PartialOrder P] [Finite P] {x y a c : P}

theorem toLead (x y : P) (ne : x ≠ y) (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (win : 2 * F.ncard < 3 * {f ∈ F | f x < f y}.ncard) :
    2 * (Lead y x).ncard < (Lead x y).ncard := by
  have eq : F = Subtype.val '' (Set.univ : Set (Word P)) := by
    ext f
    exact ⟨fun hf => ⟨⟨f,(full _).mp hf⟩,trivial,rfl⟩,by
      rintro ⟨g,_,rfl⟩
      exact (full _).mpr g.property⟩
  have card : F.ncard = Nat.card (Word P) := by
    rw [eq,Set.ncard_image_of_injective _ Subtype.val_injective,Set.ncard_univ]
  rw [lead_eq x y F full,card] at win
  have h := pairSum x y ne
  omega

/-- The only way y can still be missing at the fourth position,
after moving it to the second, reveals every point outside its upper set. -/
theorem outside (yx : ¬y ≤ x) (sy : L y ≤ 4)
    (later : ∃ b, y < b) (nonempty : 0 < (gap x y 4).ncard) :
    ∃ a c, x ≠ a ∧ x ≠ c ∧ a ≠ c ∧ ¬y ≤ a ∧ ¬y ≤ c ∧
      ∀ z, ¬y ≤ z → z = x ∨ z = a ∨ z = c := by
  classical
  obtain ⟨f,hf⟩ := (Set.ncard_pos (Set.toFinite _)).mp nonempty
  obtain ⟨b,hb⟩ := later
  have high := hf.2 b hb
  have long := (rank f b).2
  obtain ⟨a,ha⟩ := place f 3 (by decide) (by omega)
  obtain ⟨c,hc⟩ := place f 4 (by decide) (by omega)
  have ex := hf.1.1
  have ey := hf.1.2
  have ax : x ≠ a := by intro e; subst a; omega
  have cx : x ≠ c := by intro e; subst c; omega
  have ac : a ≠ c := by intro e; subst c; omega
  have ya : ¬y ≤ a := by
    intro le
    have := hf.2 a (lt_of_le_of_ne le (by intro h; subst a; omega))
    omega
  have yc : ¬y ≤ c := by
    intro le
    have := hf.2 c (lt_of_le_of_ne le (by intro h; subst c; omega))
    omega
  refine ⟨a,c,ax,cx,ac,ya,yc,?_⟩
  let J : Set P := {y,x,a,c}
  have bound := Set.ncard_add_ncard_compl (Set.Ioi y)
  unfold L at sy
  have sz : J.ncard = 4 := by
    have h1 : y ∉ ({x,a,c} : Set P) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (rfl|rfl|rfl) <;> exact absurd le_rfl (by assumption)
    have h2 : x ∉ ({a,c} : Set P) := by simp [ax,cx]
    rw [show J = insert y {x,a,c} from rfl,Set.ncard_insert_of_notMem h1,
      Set.ncard_insert_of_notMem h2,Set.ncard_pair ac]
  have sub : J ⊆ (Set.Ioi y)ᶜ := by
    intro z hz
    rcases (show z=y ∨ z=x ∨ z=a ∨ z=c from hz) with rfl|rfl|rfl|rfl
    · exact lt_irrefl _
    · exact fun h => yx (le_of_lt h)
    · exact fun h => ya (le_of_lt h)
    · exact fun h => yc (le_of_lt h)
  have eq := Set.eq_of_subset_of_ncard_le sub (by omega)
  intro z hz
  have mem : z ∈ J := by rw [eq]; exact fun h => hz (le_of_lt h)
  exact (show z=y ∨ z=x ∨ z=a ∨ z=c from mem).resolve_left (fun e => hz e.ge)

/-- If a is below the other outside point, placing a before y
is exactly the excess over words starting with x,y. -/
theorem chainPair (base : ∀ z, x ≤ z ∨ y ≤ z)
    (xy : ¬x ≤ y) (yx : ¬y ≤ x) (hy : ∀ z, ¬z < y)
    (sy : Nat.card P ≤ (Set.Ioi y).ncard + 4)
    (win : 2 * (Lead y x).ncard < (Lead x y).ncard)
    (xa : x ≠ a) (ya : ¬ y ≤ a) (ac : a ≤ c)
    (rest : ∀ z, ¬y ≤ z → z=x ∨ z=a ∨ z=c)
    (F : Set (P →o ℕ)) (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P)) :
    Balanced F a y := by
  have xlt : x < a := lt_of_le_of_ne ((base a).resolve_right ya) xa
  have eq : Lead a y = Lead x y \ W x y := by
    ext f
    constructor
    · intro h
      have ay : f.val a < f.val y := h
      have xbefore := strictly f xlt
      exact ⟨show f.val x < f.val y by omega,fun w => by
        have := w.1; have := w.2; omega⟩
    · rintro ⟨h,w⟩
      have ex := starts base h
      have ylate : 2 < f.val y := by
        have p : f.val x < f.val y := h
        by_contra! nh
        exact w ⟨ex,by omega⟩
      obtain ⟨d,hd⟩ := place f 2 (by decide) (by have := (rank f y).2; omega)
      have yd : ¬y ≤ d := fun le => (not_le_of_gt ylate) ((f.val.monotone le).trans_eq hd)
      change f.val a < f.val y
      rcases rest d yd with h|h|h
      · rw [h] at hd; omega
      · rw [h] at hd; omega
      · rw [h] at hd
        have := f.val.monotone ac
        omega
  have sub : W x y ⊆ Lead x y := by
    intro f h
    change f.val x < f.val y
    rw [h.1,h.2]; decide
  have rev : W y x ⊆ Lead y x := by
    intro f h
    change f.val y < f.val x
    rw [h.1,h.2]; decide
  have first := (flipSize xy yx).trans (Set.ncard_mono rev)
  have ex := Set.ncard_sdiff_add_ncard_of_subset sub
  rw [← eq] at ex
  have lim := cap base hy sy
  have gg (k : ℕ) : (gap x y k).ncard ≤ (W x y).ncard :=
    Set.ncard_mono (fun _ h => h.1)
  have g := gg 3
  have h := gg 4
  have ne : a ≠ y := fun e => ya e.ge
  have u := pairSum a y ne
  have v := pairSum x y (fun e => xy e.le)
  exact fraction ne (by omega) (by omega) F full
end MixedMarks.Weighted


namespace MixedMarks.Weighted
open Eighth
variable {P : Type} [PartialOrder P] [Finite P]

def Test (x y : P) : Prop :=
  (∃ b, y < b ∧ ¬x ≤ b ∧ ready x y b ∧
    (L b ≤ 8 ∨ (L b ≤ 9 ∧ ∃ c, b ≠ c ∧ y < c ∧ ready x y c ∧ L c ≤ 11))) ∨ Score x y

theorem strong (x y : P)
    (hx : ∀ z, ¬ z < x) (hy : ∀ z, ¬ z < y) (ne : x ≠ y) (base : ∀ z, x ≤ z ∨ y ≤ z)
    (yl : L y ≤ 4) (test : Test x y)
    (F : Set (P →o ℕ)) (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (winF : 2 * F.ncard < 3 * {f ∈ F | f x < f y}.ncard) :
    ∃ a c, Balanced F a c := by
  classical
  have win := toLead x y ne F full winF
  have xy : ¬x ≤ y := fun h => hy x (lt_of_le_of_ne h ne)
  have yx : ¬y ≤ x := fun h => hx y (lt_of_le_of_ne h ne.symm)
  have sy : Nat.card P ≤ (Set.Ioi y).ncard + 4 := by unfold L at yl; omega
  have lim := cap base hy sy
  have low : (W x y).ncard ≤ (Lead y x).ncard := by
    refine (flipSize xy yx).trans (Set.ncard_mono ?_)
    intro f h
    change f.val y < f.val x
    rw [h.1,h.2]; decide
  have g3 : (gap x y 3).ncard ≤ (W x y).ncard := Set.ncard_mono (fun _ h => h.1)
  have later : ∃ b, y < b := by
    rcases test with ⟨b,yb,_⟩|⟨S,w,q,pos,big,h⟩
    · exact ⟨b,yb⟩
    obtain ⟨b,hb,_⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt (pos.trans_le big))
    exact ⟨b,(h b hb).1⟩
  obtain ⟨a,c,xa,xc,acn,ya,yc,rest⟩ := outside yx yl later (by omega)
  by_cases ac : a ≤ c
  · exact ⟨a,y,chainPair base xy yx hy sy win xa ya ac rest F full⟩
  by_cases ca : c ≤ a
  · exact ⟨c,y,chainPair base xy yx hy sy win xc yc ca
      (fun z h => (rest z h).imp_right Or.symm) F full⟩
  refine ⟨a,c,?_⟩
  have ay : ¬a ≤ y := fun h => hy a (lt_of_le_of_ne h (fun e => ya e.ge))
  have cy : ¬c ≤ y := fun h => hy c (lt_of_le_of_ne h (fun e => yc e.ge))
  have eq : (two x y a c).ncard = (two x y c a).ncard :=
    Nat.le_antisymm (orderSwap ac ca) (orderSwap ca ac)
  have left := leading xy yx ya ay yc cy
  have right := leading xy yx yc cy ya ay
  have gap4 : (gap x y 4).ncard ≤ (two x y a c).ncard + (two x y c a).ncard := by
    obtain ⟨b,yb⟩ := later
    exact gapPair yb rest
  have q := pairSum a c acn
  have r := pairSum x y ne
  rcases test with ⟨b,yb,xb,hb,k⟩|sc
  · have bx : ¬b ≤ x := fun h => yx (le_trans yb.le h)
    have reverse := extra xy yx xb bx
    rcases k with bl|⟨bl,d,bd,yd,hd,dl⟩
    · have ht : Nat.card P ≤ (Set.Ioi b).ncard + 8 := by unfold L at bl; omega
      have w := boundW hb yb ht
      have u := freeSlots (x:=x) yb
      have t := frontBound hb yb ya yc ht
      have s := frontBound hb yb yc ya ht
      exact fraction acn (by omega) (by omega) F full
    · have t := twoSlots (x:=x) yb yd bd
      unfold L at bl dl
      have p := packTwo hb hd bd (by intro f _; have := finish f b; omega)
        (by intro f _; have := finish f d; omega)
      have g : (gap x y 4).ncard ≤ (lateTwo x y b d).ncard :=
        Set.ncard_mono (fun _ h => ⟨h.1,h.2 b yb,h.2 d yd⟩)
      omega
  · have cost := budget xy yx sc
    have inc (i j : P) : (two x y i j).ncard ≤ (ahead x y i j).ncard := by
      apply Set.ncard_mono
      exact fun _ h => ⟨h.1,by rw [h.2]; decide⟩
    have p := inc a c
    have s := inc c a
    exact fraction acn (by omega) (by omega) F full
end MixedMarks.Weighted

namespace MixedMarks.Weighted
variable {P : Type} [PartialOrder P] [Finite P] {x y : P}

/-- Mark a label, sweep its position back to the first unprotected rank
and record its old position. The output label can be any predecessor
of the mark. Keeping the old position still makes the map injective. -/
theorem sweepCount (U V : Set (Word P)) (S : Set P) (i k : ℕ)
    (bounds : ∀ f ∈ U, ∀ z ∈ S, i < f.val z ∧ f.val z ≤ k)
    (target : ∀ f ∈ U, ∀ z ∈ S, ∀ g : Word P,
      (∀ d, f.val d ≤ i → g.val d = f.val d) →
      (∀ d, g.val d ≤ i → g.val d = f.val d) →
      (∃ a ≤ z, g.val a = i+1) → g ∈ V) :
    S.ncard * U.ncard ≤ (k-i) * V.ncard := by
  let φ : P × Word P → ℕ × Word P := fun ⟨z,f⟩ =>
    (f.val z, advance P (i+1) (f.val z) f)
  have into : Set.MapsTo φ (S ×ˢ U) (Set.Ioc i k ×ˢ V) := by
    rintro ⟨z,f⟩ ⟨hz,hf⟩
    obtain ⟨lo,hi⟩ := bounds f hf z hz
    let d := f.val z - (i+1)
    let g := sweep (i+1) d f
    refine ⟨⟨lo,hi⟩,target f hf z hz g ?_ ?_ ?_⟩
    · exact fun a ha => before _ _ _ _ (by omega)
    · intro a ha
      have e := before_symm (i+1) d g a (by omega)
      rw [show (sweep (i+1) d).symm g = f from Equiv.symm_apply_apply _ _] at e
      exact e.symm
    · exact transport (i+1) d (by omega) f z (by unfold d; omega)
  have one : Set.InjOn φ (S ×ˢ U) := by
    rintro ⟨z,f⟩ _ ⟨a,g⟩ _ e
    have h : f.val z = g.val a := congrArg Prod.fst e
    have j : advance P (i+1) (f.val z) f = advance P (i+1) (g.val a) g :=
      congrArg Prod.snd e
    rw [h] at j
    have fg := (advance P _ _).injective j
    subst g
    rw [inj f h]
  have le := Set.ncard_le_ncard_of_injOn _ into one
    ((Set.finite_Ioc _ _).prod (Set.toFinite _))
  rwa [Set.ncard_prod,Set.ncard_prod,Set.ncard_Ioc_nat] at le

/-- A predecessor outside the upper cone is harmless if it is
already in the protected prefix by the end of rank i. -/
def marks (x y : P) (i k : ℕ) := {z | y < z ∧ L z ≤ k ∧
  ∀ a, a ≤ z → a = x ∨ y ≤ a ∨ L a ≤ i}

theorem rankLe (f : Word P) (z : P) : f.val z ≤ L z := by
  have h := finish f z
  unfold L
  omega

theorem gapStep (x y : P) (i k : ℕ) (hi : 2 ≤ i) :
    (k-i) * (gap x y (i+1)).ncard ≤
      (k-i-(marks x y i k).ncard) * (gap x y i).ncard := by
  have h : (marks x y i k).ncard * (gap x y i).ncard ≤
      (k-i) * (gap x y i \ gap x y (i+1)).ncard := by
    apply sweepCount
    · intro f hf z hz
      exact ⟨hf.2 z hz.1,(rankLe f z).trans hz.2.1⟩
    · rintro f ⟨⟨fx,fy⟩,hg⟩ z ⟨_,_,ok⟩ g keep back ⟨a,az,atA⟩
      have gx : g.val x = 1 := (keep x (by omega)).trans fx
      have gy : g.val y = 2 := (keep y (by omega)).trans fy
      refine ⟨⟨⟨gx,gy⟩,?_⟩,?_⟩
      · intro d yd
        by_contra! le
        exact (hg d yd).not_ge ((back d le) ▸ le)
      · intro t
        rcases ok a az with rfl|ya|early
        · omega
        · have lt : y < a := lt_of_le_of_ne ya (by rintro rfl; omega)
          exact (t.2 a lt).ne atA.symm
        · have := (rankLe g a).trans early
          omega
  have sub : gap x y (i+1) ⊆ gap x y i :=
    fun _ hf => ⟨hf.1,fun d hd => Nat.lt_of_succ_lt (hf.2 d hd)⟩
  have eq := congrArg ((k-i) * ·) (Set.ncard_sdiff_add_ncard_of_subset sub)
  rw [Nat.mul_add] at eq
  rw [Nat.sub_mul (k-i) (marks x y i k).ncard]
  omega

def privateSet (x y : P) (r : ℕ) := {z | ¬x ≤ z ∧ z ≠ y ∧ L z ≤ r}

/-- On the other side, moving a private label to position two
forces a word beginning with y but without x in position two. -/
theorem reverseStep (base : ∀ a, x ≤ a ∨ y ≤ a) (xy : ¬x ≤ y) (yx : ¬y ≤ x) (r : ℕ) :
    (r-1) * (W x y).ncard ≤ (r-1-(privateSet x y r).ncard) * (Lead y x).ncard := by
  have base' : ∀ a, y ≤ a ∨ x ≤ a := fun a => (base a).symm
  have h : (privateSet x y r).ncard * (Lead y x).ncard ≤
      (r-1) * (Lead y x \ W y x).ncard := by
    apply sweepCount
    · intro f hf z hz
      have fy := starts base' hf
      have lt := strictly f (lt_of_le_of_ne ((base z).resolve_left hz.1) hz.2.1.symm)
      exact ⟨by omega,(rankLe f z).trans hz.2.2⟩
    · rintro f hf z hz g keep _ ⟨a,az,ga⟩
      have gy : g.val y = 1 := (keep y (starts base' hf).le).trans (starts base' hf)
      constructor
      · change g.val y < g.val x
        have ne := (inj g).ne (show y ≠ x from fun e => xy e.ge)
        have := (rank g x).1
        omega
      · intro t
        exact hz.1 ((inj g (t.2.trans ga.symm)).le.trans az)
  have sub : W y x ⊆ Lead y x := by
    intro f hf
    change f.val y < f.val x
    rw [hf.1,hf.2]
    decide
  have eq := congrArg ((r-1) * ·) (Set.ncard_sdiff_add_ncard_of_subset sub)
  rw [Nat.mul_add] at eq
  refine (Nat.mul_le_mul_left _ (flipSize xy yx)).trans ?_
  rw [Nat.sub_mul (r-1) (privateSet x y r).ncard]
  omega
end MixedMarks.Weighted

namespace MixedMarks.Weighted
variable {P : Type} [PartialOrder P] [Finite P] {x y : P}

/-- A finite certificate. Each rank can use its own cutoff. The
integer scale q lets one clear all denominators at once. -/
def Profile (x y : P) : Prop :=
  ∃ (p : ℕ → ℕ) (q r : ℕ), 0 < q ∧ 1 < r ∧
    p 2 * (r-1-(privateSet x y r).ncard) ≤ 2*q*(r-1) ∧
    ∀ i, 2 ≤ i → i ≤ L y → ∃ k, i < k ∧
      q*(k-i) + p (i+1)*(k-i-(marks x y i k).ncard) ≤ p i*(k-i)

end MixedMarks.Weighted

namespace MixedMarks.Weighted.Arrival
variable {P : Type} [PartialOrder P] [Finite P] {x y z : P} {i : ℕ}

/-- Reverse the sweep. At each stage the marked label or a successor
reaches the far end of the interval. -/
theorem right (i d : ℕ) (f : Word P) (z : P) (hz : f.val z = i)
    (hi : i+d ≤ Nat.card P) :
    ∃ b, z ≤ b ∧ ((sweep i d).symm f).val b = i+d := by
  induction d generalizing i f z with
  | zero => exact ⟨z,le_rfl,hz⟩
  | succ d ih =>
    obtain ⟨a,ha⟩ := place f (i+1) (by omega) (by omega)
    have t : ∃ b, z ≤ b ∧ (step i f).val b = i+1 := by
      by_cases za : z ≤ a
      · have nf : ¬Free i f := by
          rintro ⟨u,v,hu,hv,uv,_⟩
          apply uv
          rwa [inj f (hu.trans hz.symm), inj f (hv.trans ha.symm)]
        exact ⟨a,za,show (move i f).val a = i+1 by rw [fixed nf,ha]⟩
      · have az : ¬a ≤ z := fun h => by have := f.val.monotone h; omega
        exact ⟨z,le_rfl,(exchange hz ha za az).1⟩
    obtain ⟨b,zb,e⟩ := t
    obtain ⟨c,bc,g⟩ := ih (i+1) _ _ e (by omega)
    exact ⟨c,zb.trans bc,g.trans (by omega)⟩

def seen (x y z : P) (i : ℕ) := {f ∈ layer x y i | f.val z < i}
def waiting (x y z : P) (i : ℕ) := {f ∈ layer x y i | i < f.val z}
def arrives (x y z : P) (i : ℕ) := {f ∈ waiting x y z i | f.val z = i+1}

/-- Recording a successor of z recovers the chosen endpoint, then
the inverse permutation recovers the word. -/
theorem first (x y z : P) (i : ℕ) :
    (Nat.card P-i) * (arrives x y z i).ncard ≤
      (Set.Ici z).ncard * (waiting x y z i).ncard := by
  classical
  let A := Set.Ioc i (Nat.card P) ×ˢ arrives x y z i
  let g (v : ℕ × Word P) := (sweep (i+1) (v.1-(i+1))).symm v.2
  have ok (v : ℕ × Word P) (hv : v ∈ A) :
      ∃ b, z ≤ b ∧ (g v).val b = v.1 := by
    obtain ⟨lo,hi⟩ := hv.1
    obtain ⟨b,hb,e⟩ := right (i+1) (v.1-(i+1)) v.2 z hv.2.2 (by omega)
    exact ⟨b,hb,e.trans (by omega)⟩
  let b (v : ℕ × Word P) := if h : v ∈ A then (ok v h).choose else z
  have prop (v) (hv : v ∈ A) : z ≤ b v ∧ (g v).val (b v) = v.1 := by
    simp only [b,dif_pos hv]; exact (ok v hv).choose_spec
  let φ := fun v => (b v,g v)
  have into : Set.MapsTo φ A (Set.Ici z ×ˢ waiting x y z i) := by
    intro v hv
    have e : v.2.val y = i := hv.2.1.1.2
    have a : v.2.val x < v.2.val y := hv.2.1.1.1
    have ey : (g v).val y = i := (before_symm _ _ _ _ (by omega)).trans e
    have ex : (g v).val x = v.2.val x := before_symm _ _ _ _ (by omega)
    refine ⟨(prop v hv).1,⟨show (g v).val x < (g v).val y by omega,ey⟩,?_⟩
    change i < (g v).val z
    by_contra! early
    have eq := before (i+1) (v.1-(i+1)) (g v) z (by omega)
    rw [show sweep (i+1) (v.1-(i+1)) (g v) = v.2 from Equiv.apply_symm_apply _ _] at eq
    have e' : v.2.val z = i+1 := hv.2.2
    omega
  have one : Set.InjOn φ A := by
    intro v hv w hw e
    have a : b v = b w := congrArg Prod.fst e
    have c : g v = g w := congrArg Prod.snd e
    have t := (prop v hv).2
    rw [a,c,(prop w hw).2] at t
    apply Prod.ext t.symm
    unfold g at c
    rw [t] at c
    exact (sweep _ _).symm.injective c
  have h := Set.ncard_le_ncard_of_injOn _ into one
  unfold A at h
  rwa [Set.ncard_prod,Set.ncard_prod,Set.ncard_Ioc_nat] at h

end MixedMarks.Weighted.Arrival

namespace MixedMarks.Weighted.Arrival
variable {P : Type} [PartialOrder P] [Finite P] {x y z : P} {i : ℕ}

def stays (y : P) (U : Set (Word P)) (i : ℕ) :=
  {f ∈ U | ∀ a, y < a → i+1 < f.val a}

noncomputable def H (x y : P) (i k : ℕ) := k-i-(marks x y i k).ncard

theorem onward (k : ℕ) (U : Set (Word P)) (sub : U ⊆ layer x y i)
    (closed : ∀ f ∈ U, ∀ g : Word P,
      (∀ a, f.val a ≤ i → g.val a = f.val a) →
      (∀ a, g.val a ≤ i → g.val a = f.val a) → g ∈ U) :
    (k-i)*(stays y U i).ncard ≤ H x y i k*U.ncard := by
  have b : (marks x y i k).ncard*U.ncard ≤
      (k-i)*(U \ stays y U i).ncard := by
    apply sweepCount
    · intro f hf a ha
      have lt := strictly f ha.1
      rw [(sub hf).2] at lt
      exact ⟨lt,(rankLe f a).trans ha.2.1⟩
    · rintro f hf w ⟨_,_,ok⟩ g keep back ⟨a,ha,e⟩
      have hu := sub (closed f hf g keep back)
      have gy : g.val y = i := hu.2
      have gx : g.val x < g.val y := hu.1
      refine ⟨closed f hf g keep back,?_⟩
      intro t
      rcases ok a ha with rfl|ya|early
      · omega
      · have h : y < a := lt_of_le_of_ne ya (by rintro rfl; omega)
        exact (t.2 a h).ne e.symm
      · have := (rankLe g a).trans early
        omega
  have sub' : stays y U i ⊆ U := fun _ hf => hf.1
  have e := congrArg ((k-i)* ·) (Set.ncard_sdiff_add_ncard_of_subset sub')
  rw [Nat.mul_add] at e
  unfold H
  rw [Nat.sub_mul (k-i) (marks x y i k).ncard]
  omega

theorem back (base : ∀ a, x ≤ a ∨ y ≤ a) (hy : ∀ a, ¬a < y)
    (lo : 2 ≤ i) {f : Word P} (hf : f ∈ layer x y (i+1)) :
    step i f ∈ stays y (layer x y i) i ∧ ∀ a, f.val a = i → (step i f).val a = i+1 := by
  have fx := starts base hf.1
  have fy : f.val y = i+1 := hf.2
  obtain ⟨b,hb⟩ := place f i (by omega) (by have := (rank f y).2;omega)
  have by' : ¬b ≤ y := fun h => hy b (lt_of_le_of_ne h (by rintro rfl;omega))
  have yb : ¬y ≤ b := fun h => by have := f.val.monotone h;omega
  obtain ⟨eb,ey⟩ := exchange hb fy by' yb
  change (step i f).val y = i at ey
  have ex : (step i f).val x = 1 := (step_lt i f x (by omega)).trans fx
  refine ⟨⟨⟨show (step i f).val x < (step i f).val y by omega,ey⟩,?_⟩,?_⟩
  · intro a ha
    have lt := strictly f ha
    rw [step_after _ _ _ (by omega)]
    omega
  · intro a ha
    rw [inj f (ha.trans hb.symm)]
    exact eb

theorem steps (k : ℕ) (base : ∀ a, x ≤ a ∨ y ≤ a) (hy : ∀ a, ¬a < y)
    (yz : ¬y ≤ z) (lo : 2 ≤ i) :
    (k-i)*(seen x y z (i+1)).ncard ≤
      H x y i k*(seen x y z i).ncard + (k-i)*(arrives x y z i).ncard ∧
    (k-i)*((waiting x y z (i+1)).ncard+(arrives x y z i).ncard) ≤
      H x y i k*(waiting x y z i).ncard := by
  constructor
  · have bound := onward k (x:=x) (y:=y) (i:=i) (seen x y z i) (fun _ h => h.1) (by
      rintro f ⟨⟨fx,fy⟩,fz⟩ g keep _
      change f.val x < f.val y at fx
      have gx := keep x (by omega)
      have gy := keep y fy.le
      have gz := keep z fz.le
      exact ⟨⟨show g.val x < g.val y by omega,gy.trans fy⟩,by omega⟩)
    have into : Set.MapsTo (step i) (seen x y z (i+1))
        (stays y (seen x y z i) i ∪ arrives x y z i) := by
      rintro f ⟨hf,hz⟩
      obtain ⟨⟨g,u⟩,mov⟩ := back base hy lo hf
      rcases (Nat.le_of_lt_succ hz).eq_or_lt with e|e
      · exact Or.inr ⟨⟨g,(mov z e).symm ▸ Nat.lt_succ_self i⟩,mov z e⟩
      · exact Or.inl ⟨⟨g,(step_lt _ _ _ e).symm ▸ e⟩,u⟩
    have a := (Set.ncard_le_ncard_of_injOn _ into (step i).injective.injOn).trans
      (Set.ncard_union_le _ _)
    exact (Nat.mul_le_mul_left _ a).trans ((Nat.mul_add _ _ _).le.trans
      (Nat.add_le_add_right bound _))
  · let V := stays y (waiting x y z i) i
    have bound := onward k (x:=x) (y:=y) (i:=i) (waiting x y z i) (fun _ h => h.1) (by
      rintro f ⟨⟨fx,fy⟩,fz⟩ g keep restore
      change f.val x < f.val y at fx
      have gx := keep x (by omega)
      have gy := keep y fy.le
      refine ⟨⟨show g.val x < g.val y by omega,gy.trans fy⟩,?_⟩
      by_contra! lt
      have := restore z lt
      omega)
    have sub : arrives x y z i ⊆ V := by
      rintro f ⟨u,e⟩
      refine ⟨u,?_⟩
      intro a ya
      have lt := strictly f ya
      have fy := u.1.2
      have ne : f.val a ≠ f.val z := (inj f).ne (fun h => yz (h ▸ ya.le))
      omega
    have into : Set.MapsTo (step i) (waiting x y z (i+1)) (V \ arrives x y z i) := by
      rintro f ⟨hf,hz⟩
      obtain ⟨⟨g,u⟩,_⟩ := back base hy lo hf
      have e := step_after i f z hz
      exact ⟨⟨⟨g,by omega⟩,u⟩,fun h => hz.ne (h.2.symm.trans e)⟩
    have a := Set.ncard_le_ncard_of_injOn _ into (step i).injective.injOn
    exact (Nat.mul_le_mul_left _ ((Nat.add_le_add_right a _).trans
      (Set.ncard_sdiff_add_ncard_of_subset sub).le)).trans bound

end MixedMarks.Weighted.Arrival

namespace MixedMarks.Weighted.Arrival
variable {P : Type} [PartialOrder P] [Finite P] {x y z : P} {i : ℕ}

noncomputable def rate (x y z : P) (i k : ℕ) :=
  if (Set.Iic z).ncard ≤ i then min (if k ≤ Nat.card P then (Set.Ici z).ncard else k-i) (H x y i k) else 0

theorem costCap (k : ℕ) (base : ∀ a, x ≤ a ∨ y ≤ a) (hy : ∀ a, ¬a < y)
    (yz : ¬y ≤ z) (lo : 2 ≤ i) :
    (k-i)*(arrives x y z i).ncard ≤ rate x y z i k*(waiting x y z i).ncard := by
  unfold rate
  split
  · by_cases h : (if k ≤ Nat.card P then (Set.Ici z).ncard else k-i) ≤ H x y i k
    · rw [min_eq_left h]
      split
      · rename_i kn
        exact (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right kn i)).trans (first _ _ _ _)
      · exact Nat.mul_le_mul_left _ (Set.ncard_mono fun _ e => e.1)
    · rw [min_eq_right (le_of_not_ge h)]
      exact (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)).trans (steps k base hy yz lo).2
  · rename_i lt
    have em : arrives x y z i = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro f hf
      have fy : f.val y = i := hf.1.1.2
      have fz : f.val z = i+1 := hf.2
      have b : (insert y (Set.Iic z)).ncard ≤ (Set.Icc 1 (i+1)).ncard := by
        refine Set.ncard_le_ncard_of_injOn f.val ?_ (inj f).injOn
        rintro a (rfl|h)
        · exact ⟨(rank f _).1,by omega⟩
        · exact ⟨(rank f _).1,(f.val.monotone h).trans fz.le⟩
      rw [Set.ncard_insert_of_notMem (show y ∉ Set.Iic z from yz),Set.ncard_Icc_nat] at b
      omega
    simp [em]

theorem bill {D A B A' B' C h c q s u t v : ℕ}
    (pos : 0 < D) (p : D*A' ≤ h*A + D*C) (r : D*(B'+C) ≤ h*B)
    (m : D*C ≤ c*B) (vt : v ≤ t)
    (a : q*D+h*t ≤ D*s) (b : h*v+c*(t-v) ≤ D*(u+2*q)) :
    q*A+t*A'+v*B' ≤ s*A+u*B+2*q*B := by
  apply Nat.le_of_mul_le_mul_left _ pos
  have mt := Nat.mul_le_mul_left (t-v) m
  have adjust : t = (t-v)+v := (Nat.sub_add_cancel vt).symm
  have e := congrArg (· * (D*C)) adjust
  linarith only [mt,e,Nat.mul_le_mul_left t p,Nat.mul_le_mul_left v r,
    Nat.mul_le_mul_right A a,Nat.mul_le_mul_right B b]

def Test (x y z : P) : Prop :=
  ∃ (s u : ℕ → ℕ) (q r : ℕ), 0 < q ∧ 1 < r ∧
    u 2*(r-1-(privateSet x y r).ncard) ≤ 2*q*(r-1) ∧
    (x = z → s 2 ≤ u 2) ∧ (2 ≤ L y → q ≤ s (L y)) ∧
    ∀ i, 2 ≤ i → i < L y → ∃ k, i < k ∧
      let D := k-i
      u (i+1) ≤ s (i+1) ∧ q*D+H x y i k*s (i+1) ≤ D*s i ∧
      H x y i k*u (i+1)+rate x y z i k*(s (i+1)-u (i+1)) ≤ D*(u i+2*q)
end MixedMarks.Weighted.Arrival

namespace MixedMarks.Weighted.Arrival
variable {P : Type} [PartialOrder P] [Finite P] {x y z : P} {i : ℕ}

def wins (y z : P) (i : ℕ) := {f ∈ Lead z y | i ≤ f.val y}
def misses (x y z : P) (i : ℕ) := {f ∈ Lead x y | f.val y < f.val z ∧ i ≤ f.val y}

theorem splitWin (xz : x ≤ z) (i : ℕ) :
    (wins y z i).ncard = (seen x y z i).ncard+(wins y z (i+1)).ncard := by
  have split : wins y z i = seen x y z i ∪ wins y z (i+1) := by
    ext f
    change f.val z < f.val y ∧ i ≤ f.val y ↔
      ((f.val x < f.val y ∧ f.val y = i) ∧ f.val z < i) ∨
      f.val z < f.val y ∧ i+1 ≤ f.val y
    have := f.val.monotone xz
    omega
  rw [split,Set.ncard_union_eq]
  exact Set.disjoint_left.mpr (fun f h g => by have := h.1.2;have := g.2;omega)

theorem splitMiss (x y z : P) (i : ℕ) :
    (misses x y z i).ncard = (waiting x y z i).ncard+(misses x y z (i+1)).ncard := by
  have split : misses x y z i = waiting x y z i ∪ misses x y z (i+1) := by
    ext f
    change f.val x < f.val y ∧ f.val y < f.val z ∧ i ≤ f.val y ↔
      ((f.val x < f.val y ∧ f.val y = i) ∧ i < f.val z) ∨
      f.val x < f.val y ∧ f.val y < f.val z ∧ i+1 ≤ f.val y
    omega
  rw [split,Set.ncard_union_eq]
  exact Set.disjoint_left.mpr (fun f h g => by have := h.1.2;have := g.2.2;omega)

/-- A structural test preventing a selected label z from beating y
in strictly more than two thirds of linear extensions. -/
theorem exclude (base : ∀ a, x ≤ a ∨ y ≤ a)
    (hy : ∀ a, ¬a < y)
    (xz : x ≤ z) (yz : ¬y ≤ z) (cert : Test x y z) :
    (Lead z y).ncard ≤ 2*(Lead y z).ncard := by
  obtain ⟨s,u,q,r,pos,hr,init,start,last,prices⟩ := cert
  have yx : ¬y ≤ x := fun h => yz (h.trans xz)
  have xy : ¬x ≤ y := fun h => hy x (lt_of_le_of_ne h (fun e => yx e.ge))
  have bd (t i : ℕ) (lo : 2 ≤ i) (hi : L y < i+t) :
      q*(wins y z i).ncard ≤ s i*(seen x y z i).ncard +
        u i*(waiting x y z i).ncard + 2*q*(misses x y z i).ncard := by
    have vanish (j : ℕ) (hj : L y < j) : wins y z j = ∅ :=
      Set.eq_empty_of_forall_notMem (fun f hf => hj.not_ge (hf.2.trans (rankLe f y)))
    induction t generalizing i with
    | zero => simp [vanish i (by omega)]
    | succ t ih =>
      by_cases le : i ≤ L y
      · rw [splitWin xz,splitMiss,mul_add,mul_add]
        rcases le.eq_or_lt with e|lt
        · subst i
          rw [vanish (L y+1) (by omega),Set.ncard_empty,mul_zero,add_zero]
          exact (Nat.mul_le_mul_right _ (last lo)).trans (by omega)
        have ih' := ih (i+1) (by omega) (by omega)
        obtain ⟨k,ik,c,d,e⟩ := prices i lo lt
        obtain ⟨a,b⟩ := steps k base hy yz lo
        have h := bill (Nat.sub_pos_of_lt ik) a b (costCap k base hy yz lo) c d e
        omega
      · simp [vanish i (by omega)]
  have win2 : Lead z y ⊆ wins y z 2 := by
    intro f hf
    have lt : f.val z < f.val y := hf
    have := (rank f z).1
    exact ⟨hf,by omega⟩
  have cover : seen x y z 2 ∪ waiting x y z 2 ⊆ W x y := by
    rintro f (h|h) <;> exact ⟨starts base h.1.1,h.1.2⟩
  have disjoint : Disjoint (seen x y z 2) (waiting x y z 2) :=
    Set.disjoint_left.mpr fun f h g => h.2.not_ge g.2.le
  have cnt := Set.ncard_mono cover
  rw [Set.ncard_union_eq disjoint] at cnt
  have smaller : s 2*(seen x y z 2).ncard ≤ u 2*(seen x y z 2).ncard := by
    rcases xz.eq_or_lt with e|e
    · exact Nat.mul_le_mul_right _ (start e)
    · have zero : seen x y z 2 = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro f ⟨_,lt⟩
        have := (rank f x).1
        have := strictly f e
        omega
      simp [zero]
  have rev : u 2*((seen x y z 2).ncard+(waiting x y z 2).ncard) ≤ 2*q*(Lead y x).ncard := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.sub_pos_of_lt hr)
    rw [Nat.mul_left_comm (r-1) (u 2),Nat.mul_left_comm (r-1) (2*q)]
    have b := Nat.mul_le_mul_left (u 2) ((Nat.mul_le_mul_left (r-1)
      cnt).trans (reverseStep base xy yx r))
    have g := Nat.mul_le_mul_right (Lead y x).ncard init
    rw [Nat.mul_assoc,Nat.mul_assoc] at g
    exact b.trans g
  have inc : misses x y z 2 ∪ Lead y x ⊆ Lead y z := by
    rintro f (h|h)
    · exact h.2.1
    · exact lt_of_lt_of_le (show f.val y < f.val x from h) (f.val.monotone xz)
  have dis : Disjoint (misses x y z 2) (Lead y x) :=
    Set.disjoint_left.mpr (fun f h g => (show f.val x < f.val y from h.1).not_ge
      (show f.val y < f.val x from g).le)
  have cmp := Set.ncard_mono inc
  rw [Set.ncard_union_eq dis] at cmp
  have b := (Nat.mul_le_mul_left q (Set.ncard_mono win2)).trans (bd (L y) 2 le_rfl (by omega))
  rw [mul_add] at rev
  apply Nat.le_of_mul_le_mul_left _ pos
  have top := Nat.mul_le_mul_left (2*q) cmp
  rw [mul_add] at top
  rw [← mul_assoc,mul_comm q 2]
  omega
omit [Finite P] in
/-- Taking the selected label to be the first minimum itself recovers
the one-state rank profile using identical prices in both states. -/
theorem recover (cert : Profile x y) : Test x y x := by
  obtain ⟨p,q,r,hq,hr,init,steps⟩ := cert
  refine ⟨p,p,q,r,hq,hr,init,fun _ => le_rfl,?_,?_⟩
  · intro l
    obtain ⟨k,ik,h⟩ := steps (L y) l le_rfl
    exact Nat.le_of_mul_le_mul_right ((Nat.le_add_right _ _).trans h) (Nat.sub_pos_of_lt ik)
  · intro i lo hi
    obtain ⟨k,ik,h⟩ := steps i lo hi.le
    rw [mul_comm (p (i+1)),mul_comm (p i)] at h
    refine ⟨k,ik,le_rfl,h,?_⟩
    rw [Nat.sub_self,mul_zero,add_zero]
    exact ((Nat.le_add_left _ _).trans h).trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))

theorem viaProfile (base : ∀ a, x ≤ a ∨ y ≤ a) (hy : ∀ a, ¬a < y)
    (yx : ¬y ≤ x) (cert : Profile x y) :
    (Lead x y).ncard ≤ 2*(Lead y x).ncard :=
  exclude base hy le_rfl yx (recover cert)
end MixedMarks.Weighted.Arrival

namespace MixedMarks.Weighted
variable {P : Type} [PartialOrder P] [Finite P] {x y : P}

theorem profileBound (base : ∀ a, x ≤ a ∨ y ≤ a)
    (hx : ∀ a, ¬a < x) (hy : ∀ a, ¬a < y) (ne : x ≠ y) (cert : Profile x y) :
    (Lead x y).ncard ≤ 2*(Lead y x).ncard :=
  Arrival.viaProfile base hy (fun h => hx y (lt_of_le_of_ne h ne.symm)) cert
end MixedMarks.Weighted

/- If w has no successor ready after the two minima, the remaining
branches can be handled using their own successors. Count three
positions for each front and a fourth for each adjacent pair.
When one branch strongly beats its sibling, the prefix bound forces
a balanced comparison between that branch and w. -/
namespace MixedMarks.Weighted.Fork
open Eighth
variable {P : Type} [PartialOrder P] [Finite P] {x y a c : P}

/-- The four labels are x below the incomparable a, c and the other
minimum y. Each additional label needs y and at least one of a, c. -/
structure Shape (x y a c : P) : Prop where
  xy : ¬ x ≤ y
  yx : ¬ y ≤ x
  xa : x < a
  xc : x < c
  ya : ¬ y ≤ a
  yc : ¬ y ≤ c
  ac : ¬ a ≤ c
  ca : ¬ c ≤ a
  rest : ∀ z, z = x ∨ z = y ∨ z = a ∨ z = c ∨ (y < z ∧ (a ≤ z ∨ c ≤ z))

omit [Finite P] in
theorem Shape.rev (h : Shape x y a c) : Shape x y c a := by
  refine ⟨h.xy,h.yx,h.xc,h.xa,h.yc,h.ya,h.ca,h.ac,fun z => ?_⟩
  rcases h.rest z with u|u|u|u|⟨v,hz⟩
  · exact .inl u
  · exact .inr (.inl u)
  · exact .inr (.inr (.inr (.inl u)))
  · exact .inr (.inr (.inl u))
  · exact .inr (.inr (.inr (.inr ⟨v,hz.symm⟩)))

omit [Finite P] in
theorem Shape.ay (h : Shape x y a c) : ¬a ≤ y := fun ay => h.xy (h.xa.le.trans ay)

omit [Finite P] in
theorem Shape.base (h : Shape x y a c) (z : P) : x ≤ z ∨ y ≤ z := by
  rcases h.rest z with rfl|rfl|rfl|rfl|⟨v,_⟩
  · exact Or.inl le_rfl
  · exact Or.inr le_rfl
  · exact Or.inl h.xa.le
  · exact Or.inl h.xc.le
  · exact Or.inr v.le

omit [Finite P] in
theorem Shape.hy (h : Shape x y a c) (z : P) : ¬z < y := by
  intro v
  exact (h.base z).elim (fun t => h.xy (t.trans v.le)) v.not_ge

omit [Finite P] in
theorem Shape.restY (h : Shape x y a c) (z : P) (hz : ¬ y ≤ z) :
    z = x ∨ z = a ∨ z = c := by
  rcases h.rest z with e|e|e|e|⟨v,_⟩
  · exact .inl e
  · exact (hz e.ge).elim
  · exact .inr (.inl e)
  · exact .inr (.inr e)
  · exact (hz v.le).elim

theorem Shape.capY (h : Shape x y a c) : Nat.card P ≤ (Set.Ioi y).ncard + 4 := by
  have sub : (Set.Ioi y)ᶜ ⊆ ({x,y,a,c} : Set P) := by
    intro z hz
    rcases h.rest z with v|v|v|v|⟨u,_⟩
    · exact .inl v
    · exact .inr (.inl v)
    · exact .inr (.inr (.inl v))
    · exact .inr (.inr (.inr v))
    · exact (hz u).elim
  have z := Set.ncard_add_ncard_compl (Set.Ioi y)
  have t := Set.ncard_mono sub
  have h1 := Set.ncard_insert_le x ({y,a,c} : Set P)
  have h2 := Set.ncard_insert_le y ({a,c} : Set P)
  have h3 := Set.ncard_insert_le a ({c} : Set P)
  rw [Set.ncard_singleton] at h3
  omega

theorem reverse (h : Shape x y a c) : (Lead y x).ncard ≤ (W x y).ncard := by
  refine le_trans (b:=(W y x).ncard) (Set.ncard_mono ?_) (flipSize h.yx h.xy)
  intro f hf
  have fy := starts (x:=y) (y:=x) (fun z => (h.base z).symm) hf
  have t : f.val y < f.val x := hf
  obtain ⟨z,hz⟩ := place f 2 (by decide) (by have := rank f x; omega)
  have le : x ≤ z := by
    rcases h.rest z with u|u|u|u|⟨_,v⟩
    · exact u.ge
    · rw [u,fy] at hz; omega
    · rw [u]; exact h.xa.le
    · rw [u]; exact h.xc.le
    · exact v.elim h.xa.le.trans h.xc.le.trans
  have := f.val.monotone le
  exact ⟨fy,by omega⟩

theorem big (h : Shape x y a c) {f : Word P} (hf : f ∈ W x y) :
    2 < f.val a := by
  have ux := strictly f h.xa
  have ne : f.val a ≠ f.val y := (inj f).ne (fun e => h.ya e.ge)
  rw [hf.1] at ux
  rw [hf.2] at ne
  omega

theorem partition (h : Shape x y a c) :
    (W x y).ncard ≤ (ahead x y a c).ncard + (ahead x y c a).ncard := by
  have sub : W x y ⊆ ahead x y a c ∪ ahead x y c a := by
    intro f hf
    have l := big h hf
    have r := big h.rev hf
    have ne := (inj f).ne (show a ≠ c from fun e => h.ac e.le)
    obtain ⟨z,hz⟩ := place f 3 (by decide) (by have := rank f a; omega)
    have u : f.val a ≤ 3 ∨ f.val c ≤ 3 := by
      rcases h.rest z with e|e|e|e|⟨_,v⟩
      · rw [e,hf.1] at hz; omega
      · rw [e,hf.2] at hz; omega
      · rw [e] at hz; omega
      · rw [e] at hz; omega
      · rw [← hz]
        exact v.imp (fun w => f.val.monotone w) (fun w => f.val.monotone w)
    rcases u with p|p
    · exact .inl ⟨⟨hf,by omega⟩,by omega⟩
    · exact .inr ⟨⟨hf,by omega⟩,by omega⟩
  have p := Set.ncard_mono sub
  have q := Set.ncard_union_add_ncard_inter (ahead x y a c) (ahead x y c a)
  omega

theorem total (h : Shape x y a c) (later : ∃ z, y < z) :
    Nat.card (Word P) ≤ 3*((ahead x y a c).ncard + (ahead x y c a).ncard) +
      2*(two x y a c).ncard := by
  obtain ⟨z,hz⟩ := later
  have f := cap h.base h.hy h.capY
  have g := gapPair hz h.restY
  have e := orderSwap h.ca h.ac (x:=x) (y:=y)
  have u := pairSum x y (fun t => h.xy t.le)
  have v := reverse h
  have t := partition h
  have j : (gap x y 3).ncard ≤ (W x y).ncard := Set.ncard_mono (fun _ p => p.1)
  omega


end MixedMarks.Weighted.Fork

namespace MixedMarks.Weighted.Fork
open Eighth
variable {P : Type} [PartialOrder P] [Finite P] {x y a c : P}

theorem delay (h : Shape x y a c) :
    (ahead x y a c).ncard + 2*(two x y a c).ncard ≤ (Lead a y).ncard := by
  let A := {f ∈ Lead a y | f.val y = 3}
  let B := {f ∈ Lead a y | f.val y = 4}
  let D := two x y a c ∪ two x y c a
  have ma : Set.MapsTo (step 2) (ahead x y a c) A := by
    intro f hf
    have e := exchange (i:=2) hf.1.1.2 hf.1.2 h.ya h.ay
    exact ⟨show (move 2 f).val a < (move 2 f).val y by rw [e.1,e.2];decide,e.1⟩
  have mb : Set.MapsTo ((step 2).trans (step 3)) D B := by
    rintro f (hf|hf)
    · have e := exchange (i:=2) hf.1.1.2 hf.1.2 h.ya h.ay
      have ec : (step 2 f).val c = 4 := (step_after 2 f c (by rw [hf.2];decide)).trans hf.2
      have ey : (step 2 f).val y = 3 := e.1
      have u := exchange (i:=3) ey ec h.yc h.rev.ay
      have ea : (step 2 f).val a = 2 := e.2
      have v := (step_lt 3 (step 2 f) a (by omega)).trans ea
      have z : (step 3 (step 2 f)).val y = 4 := u.1
      exact ⟨show (step 3 (step 2 f)).val a < (step 3 (step 2 f)).val y by omega,z⟩
    · have e := exchange (i:=2) hf.1.1.2 hf.1.2 h.yc h.rev.ay
      have ea : (step 2 f).val a = 4 := (step_after 2 f a (by rw [hf.2];decide)).trans hf.2
      have ey : (step 2 f).val y = 3 := e.1
      have u := exchange (i:=3) ey ea h.ya h.ay
      exact ⟨show (move 3 (step 2 f)).val a < (move 3 (step 2 f)).val y by
        rw [u.1,u.2]; decide,u.1⟩
  have left := Set.ncard_le_ncard_of_injOn _ ma (step 2).injective.injOn
  have right := Set.ncard_le_ncard_of_injOn _ mb ((step 2).trans (step 3)).injective.injOn
  have ds : Disjoint (two x y a c) (two x y c a) :=
    Set.disjoint_left.mpr (fun _ hf hg => absurd (hf.1.2.symm.trans hg.2) (by decide))
  have du : Disjoint A B := Set.disjoint_left.mpr
    (fun _ hf hg => absurd (hf.2.symm.trans hg.2) (by decide))
  have t : A.ncard + B.ncard ≤ (Lead a y).ncard := by
    rw [← Set.ncard_union_eq du]
    exact Set.ncard_mono (by rintro f (hf|hf) <;> exact hf.1)
  unfold D at right
  rw [Set.ncard_union_eq ds] at right
  have symm := orderSwap (x:=x) (y:=y) h.ac h.ca
  omega

theorem upper (h : Shape x y a c) :
    (Lead a y).ncard ≤ 2*(Lead y a).ncard := by
  have l := cap h.base h.hy h.capY
  have t : W x y ⊆ Lead x y := by
    intro f hf
    exact show f.val x < f.val y by rw [hf.1,hf.2]; decide
  have u : Lead a y ⊆ (Lead x y \ W x y) := by
    intro f hf
    have e := strictly f h.xa
    have v : f.val a < f.val y := hf
    exact ⟨show f.val x < f.val y by omega,fun w => by
      have g := big h w
      rw [w.2] at v
      omega⟩
  have r : W x y ⊆ Lead y a := by
    intro f w
    exact show f.val y < f.val a by rw [w.2]; exact big h w
  have q := Set.ncard_mono r
  have j := Set.ncard_mono u
  have k := Set.ncard_sdiff_add_ncard_of_subset t
  have p : (gap x y 3).ncard ≤ (W x y).ncard := Set.ncard_mono fun _ f => f.1
  have g : (gap x y 4).ncard ≤ (W x y).ncard := Set.ncard_mono fun _ f => f.1
  omega

/-- A bound on a single prefix excludes a strong preference or certifies
the next comparison. -/
theorem test (h : Shape x y a c) (later : ∃ z, y < z)
    (small : (ahead x y a c).ncard ≤ 3*(two x y a c).ncard)
    (F : Set (P →o ℕ)) (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (win : 2*(Lead c a).ncard < (Lead a c).ncard) : Balanced F a y := by
  have n := total h later
  have m := delay h
  have u := upper h
  have v := leading (x:=x) (y:=y) h.xy h.yx h.yc h.rev.ay h.ya h.ay
  have eq := orderSwap (x:=x) (y:=y) h.ac h.ca
  have p := pairSum a c (fun e => h.ac e.le)
  have q := pairSum a y (fun e => h.ay e.le)
  exact fraction (fun e => h.ay e.le) u (by omega) F full


/-- A rank cutoff after the three-letter prefix x, y, a. -/
def Ready (x y a c : P) : Prop :=
  ∃ (k : ℕ) (S : Set P), 3 < k ∧ k-3 ≤ 3*S.ncard ∧
    ∀ z ∈ S, c ≤ z ∧ L z ≤ k ∧ ∀ b, b ≤ z → b=x ∨ b=y ∨ b=a ∨ c ≤ b

theorem enough (h : Shape x y a c) (r : Ready x y a c) :
    (ahead x y a c).ncard ≤ 3*(two x y a c).ncard := by
  obtain ⟨k,S,hk,hs,v⟩ := r
  have t : S.ncard * (ahead x y a c).ncard ≤ (k-3)*(two x y a c).ncard := by
    apply sweepCount
    · intro f hf z hz
      have w := v z hz
      exact ⟨hf.2.trans_le (f.val.monotone w.1),(rankLe f z).trans w.2.1⟩
    · intro f hf z hz g keep _ hg
      obtain ⟨b,bz,gb⟩ := hg
      have gx : g.val x = 1 := (keep x (by rw [hf.1.1.1];decide)).trans hf.1.1.1
      have gy : g.val y = 2 := (keep y (by rw [hf.1.1.2];decide)).trans hf.1.1.2
      have ga : g.val a = 3 := (keep a hf.1.2.le).trans hf.1.2
      have w : g ∈ W x y := ⟨gx,gy⟩
      refine ⟨⟨w,ga⟩,?_⟩
      rcases (v z hz).2.2 b bz with eq|eq|eq|cb
      · rw [eq,gx] at gb; omega
      · rw [eq,gy] at gb; omega
      · rw [eq,ga] at gb; omega
      · have u := g.val.monotone cb
        have n := (inj g).ne (show c ≠ a from fun e => h.ca e.le)
        have j := big h.rev w
        omega
  have z := Nat.mul_le_mul_right (two x y a c).ncard hs
  apply Nat.le_of_mul_le_mul_left _ (show 0 < S.ncard by omega)
  rw [← mul_assoc,mul_comm S.ncard 3]
  exact t.trans z

omit [Finite P] in
theorem byRank (h : Shape x y a c) (hc : L c ≤ 6) :
    Ready x y a c := by
  refine ⟨6,{c},by decide,by rw [Set.ncard_singleton],?_⟩
  intro z hz
  have eq : z = c := hz
  subst z
  refine ⟨le_rfl,hc,fun b bc => ?_⟩
  rcases h.rest b with u|u|u|u|⟨yb,_⟩
  · exact .inl u
  · exact .inr (.inl u)
  · exact .inr (.inr (.inl u))
  · exact .inr (.inr (.inr u.ge))
  · exact (h.yc (yb.le.trans bc)).elim

theorem branches (h : Shape x y a c) (later : ∃ z, y < z)
    (rc : Ready x y a c) (ra : Ready x y c a)
    (F : Set (P →o ℕ)) (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P)) :
    Balanced F a c ∨ Balanced F a y ∨ Balanced F c y := by
  by_cases u : (Lead a c).ncard ≤ 2*(Lead c a).ncard
  · by_cases v : (Lead c a).ncard ≤ 2*(Lead a c).ncard
    · exact .inl (fraction (fun e => h.ac e.le) u v F full)
    · exact .inr (.inr (test h.rev later (enough h.rev ra) F full (by omega)))
  · exact .inr (.inl (test h later (enough h rc) F full (by omega)))

theorem ranks (h : Shape x y a c) (later : ∃ z, y < z)
    (ra : L a ≤ 6) (rc : L c ≤ 6)
    (F : Set (P →o ℕ)) (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P)) :
    Balanced F a c ∨ Balanced F a y ∨ Balanced F c y :=
  branches h later (byRank h rc) (byRank h.rev ra) F full
end MixedMarks.Weighted.Fork

namespace MixedMarks.Weighted.Fork
open Eighth
variable {P : Type} [PartialOrder P] [Finite P] {x y : P}

/-- A further case of the two-minimum reduction. No successor of y is
ready immediately after x,y. If the other side has only early labels,
then either the minima are not strongly oriented as proposed or the
order has a balanced pair. -/
theorem window (hx : ∀ z, ¬z < x) (hy : ∀ z, ¬z < y) (ne : x ≠ y)
    (base : ∀ z, x ≤ z ∨ y ≤ z) (sy : L y ≤ 4) (later : ∃ z, y < z)
    (none : ∀ b, ¬(y < b ∧ ∀ z, z < b → z=x ∨ z=y))
    (early : ∀ z, ¬y ≤ z → L z ≤ 6)
    (F : Set (P →o ℕ)) (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (winF : 2*F.ncard < 3*{f ∈ F | f x < f y}.ncard) :
    ∃ z t, Balanced F z t := by
  classical
  have win := toLead x y ne F full winF
  have xy : ¬x ≤ y := fun h => hy x (lt_of_le_of_ne h ne)
  have yx : ¬y ≤ x := fun h => hx y (lt_of_le_of_ne h ne.symm)
  have bound : Nat.card P ≤ (Set.Ioi y).ncard + 4 := by unfold L at sy; omega
  have r := cap base hy bound
  have g : (gap x y 3).ncard ≤ (W x y).ncard := Set.ncard_mono (fun _ h => h.1)
  have v : (W x y).ncard ≤ (Lead y x).ncard := by
    refine (flipSize xy yx).trans (Set.ncard_mono ?_)
    intro f h
    exact show f.val y < f.val x by rw [h.1,h.2];decide
  obtain ⟨a,c,xa,xc,_,ya,yc,rest⟩ := outside yx sy later (by omega)
  by_cases ac : a ≤ c
  · exact ⟨a,y,chainPair base xy yx hy bound win xa ya ac rest F full⟩
  by_cases ca : c ≤ a
  · exact ⟨c,y,chainPair base xy yx hy bound win xc yc ca
      (fun z h => (rest z h).imp_right Or.symm) F full⟩
  have h : Shape x y a c := by
    refine ⟨xy,yx,lt_of_le_of_ne ((base a).resolve_right ya) xa,
      lt_of_le_of_ne ((base c).resolve_right yc) xc,ya,yc,ac,ca,?_⟩
    intro z
    by_cases yz : y ≤ z
    · rcases yz.eq_or_lt with e|lt
      · exact .inr (.inl e.symm)
      refine .inr (.inr (.inr (.inr ⟨lt,?_⟩)))
      obtain ⟨b,hb,m⟩ := (Set.Ioc y z).toFinite.exists_minimal ⟨z,lt,le_rfl⟩
      by_contra no
      apply none b
      refine ⟨hb.1,fun t tb => ?_⟩
      by_cases yt : y ≤ t
      · rcases yt.eq_or_lt with e|u
        · exact .inr e.symm
        exact (tb.not_ge (m ⟨u,tb.le.trans hb.2⟩ tb.le)).elim
      rcases rest t yt with u|u|u
      · exact .inl u
      · exact (no (.inl (u.ge.trans (tb.le.trans hb.2)))).elim
      · exact (no (.inr (u.ge.trans (tb.le.trans hb.2)))).elim
    · rcases rest z yz with u|u|u
      · exact .inl u
      · exact .inr (.inr (.inl u))
      · exact .inr (.inr (.inr (.inl u)))
  rcases ranks h later (early a ya) (early c yc) F full with p|p|p
  · exact ⟨a,c,p⟩
  · exact ⟨a,y,p⟩
  · exact ⟨c,y,p⟩

end MixedMarks.Weighted.Fork

theorem OMA.solution : OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H2_R1_H1_R1.H4 := by
  intro P i j x y two hx hy ne
  dsimp only
  intro window F full win
  have base : ∀ a : P, x ≤ a ∨ y ≤ a := by
    let M := {m : P | ∀ z, ¬z < m}
    have sub : ({x,y} : Set P) ⊆ M := by
      intro v hv
      rcases (show v=x ∨ v=y from hv) with rfl|rfl <;> assumption
    have eq : ({x,y} : Set P) = M :=
      Set.eq_of_subset_of_ncard_le sub (by rw [Set.ncard_pair ne];exact two.le)
    intro a
    obtain ⟨m,ma,hm⟩ := (Set.Iic a).toFinite.exists_minimal ⟨a,le_rfl⟩
    change m ≤ a at ma
    have mm : m ∈ M := fun z h => h.not_ge (hm (h.le.trans ma) h.le)
    rw [← eq] at mm
    rcases (show m=x ∨ m=y from mm) with h|h
    · exact .inl (h ▸ ma)
    exact .inr (h ▸ ma)
  rcases window with ⟨sy,test⟩|cert
  case inr =>
    exact False.elim ((MixedMarks.Weighted.toLead x y ne F full win).not_ge
      (MixedMarks.Weighted.profileBound base hx hy ne cert))
  rcases test with ⟨later,none,early⟩ | test
  · exact MixedMarks.Weighted.Fork.window hx hy ne base sy later none early F full win
  refine MixedMarks.Weighted.strong x y hx hy ne base sy ?_ F full win
  rcases test with ⟨b,⟨yb,hb⟩,xb,k⟩|⟨S,v,q,l,r,g⟩
  · left
    refine ⟨b,yb,xb,hb,?_⟩
    rcases k with h|⟨h,c,bc,⟨yc,hc⟩,cl⟩
    · exact .inl h
    exact .inr ⟨h,c,bc,yc,hc,cl⟩
  right
  refine ⟨S,v,q,l,r,?_⟩
  intro d hd
  obtain ⟨⟨yd,rd⟩,weight⟩ := g d hd
  exact ⟨yd,rd,weight⟩
