import OMAReductions.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H2_R1_H2_R1

-- Credit: @markjspivey-xwisee
/- Conditional marked extensions. The choice of legal marks can
vary from word to word. The fixed-rank turn identifies both input ranks,
so all source marks share the same target bound. One missing condition
costs at most the count of a single inverted comparison. Four such
tests give a balanced pair, without assuming any strong preference.
This adapts our H1 transport using the adjacent involutions of Ayyer,
Klee and Schilling (arXiv:1205.7074). -/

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

noncomputable def turn (j k : ℕ) : Equiv.Perm (Word P) :=
  let s : Equiv.Perm (Word P) := sweep (j+1) (k-(j+1))
  (s.trans (step j)).trans s.symm

/-- The first of x and y stays at rank j but changes identity. The
output mark remains at the input rank k and lies above x. -/
theorem atPrefix (x y : P) (hxy : ¬x ≤ y) (hyx : ¬y ≤ x)
    (f : Word P) (h : f.val x < f.val y)
    (z : P) (hyz : y ≤ z) (cone : ∀ a, a ≤ z → f.val a ≤ f.val x ∨ y ≤ a) :
    let g := turn (f.val x) (f.val z) f
    g.val y = f.val x ∧ g.val y < g.val x ∧ ∃ t, x ≤ t ∧ g.val t = f.val z := by
  let j := f.val x
  let d := f.val z - (j+1)
  let s : Equiv.Perm (Word P) := sweep (j+1) d
  let v := s f
  let w := step j v
  let g := s.symm w
  have hj : f.val x = j := rfl
  have hk : f.val z = j+1+d := by
    have := f.val.monotone hyz
    dsimp [d]
    omega
  have ex : v.val x = j := before (j+1) d f x (by omega)
  have ey : v.val y = j+1 := by
    obtain ⟨a,ha,ea⟩ := transport (j+1) d (by omega) f z hk
    change v.val a = j+1 at ea
    rcases cone a ha with ax|ya
    · have e : v.val a = f.val a := before (j+1) d f a (by omega)
      omega
    · have hv := v.val.monotone ya
      by_contra hn
      have e : (s.symm v).val y = v.val y := before_symm (j+1) d v y (by omega)
      rw [show s.symm v = f from Equiv.symm_apply_apply _ _] at e
      omega
  have ew : w.val x = j+1 ∧ w.val y = j := exchange ex ey hxy hyx
  have gy : g.val y = j := (before_symm (j+1) d w y (by omega)).trans ew.2
  have gx : j < g.val x := by
    by_contra hn
    have e : (s g).val x = g.val x := before (j+1) d g x (by omega)
    rw [show s g = w from Equiv.apply_symm_apply _ _] at e
    omega
  obtain ⟨t,ht⟩ := place g _ (rank f z).1 (rank f z).2
  obtain ⟨b,hb,eb⟩ := transport (j+1) d (by omega) g t (ht.trans hk)
  change (s g).val b = j+1 at eb
  rw [show s g = w from Equiv.apply_symm_apply _ _] at eb
  have eq := inj w (eb.trans ew.1.symm)
  exact ⟨gy,gy.trans_lt gx,t,eq ▸ hb,ht⟩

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

theorem undo_after (i d : ℕ) (f : Word P) (z : P) (hz : i+d < f.val z) :
    ((sweep i d).symm f).val z = f.val z := by
  let g : Word P := (sweep i d).symm f
  obtain ⟨a,ha⟩ := place g (f.val z) (rank f z).1 (rank f z).2
  have e : (sweep i d g).val a = f.val z := (sweep_after i d g a (ha ▸ hz)).trans ha
  rw [show sweep i d g = f from Equiv.apply_symm_apply _ _] at e
  exact (inj f e) ▸ ha

/-- A strict successor of the source mark lies beyond the marked rank.
Every exchange fixes it, so it cannot be the output mark. -/
theorem excludes (f : Word P) (x z t : P) (hz : f.val x < f.val z)
    (ht : (turn (f.val x) (f.val z) f).val t = f.val z) : ¬ z < t := by
  intro h
  have h₁ := f.val.monotone h.le
  have h₂ : f.val z ≠ f.val t := fun e => h.ne (inj f e)
  let i := f.val x + 1
  let d := f.val z - i
  have e : i+d = f.val z := by dsimp [d,i]; omega
  let g := sweep i d f
  let w := step (f.val x) g
  have eg : g.val t = f.val t := sweep_after i d f t (by omega)
  have ew : w.val t = f.val t := (step_after _ g t (by omega)).trans eg
  have out : ((sweep i d).symm w).val t = f.val t :=
    (undo_after i d w t (by omega)).trans ew
  exact h₂ (ht.symm.trans out)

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

/-- Across all permitted marks, a single shared bound. A predecessor of z
can be in the fixed prefix of the particular word, or above y.
Both the allowed words and the reason for inclusion may vary by mark. -/
theorem pointwise (x y : P) (hxy : ¬x ≤ y) (hyx : ¬y ≤ x)
    (S T : Set P) (miss : y ∉ T)
    (keep : ∀ z ∈ S, ∀ t, x ≤ t → ¬z < t → t ∈ T)
    (r : ℕ) (late : ∀ z : P, z ∈ S ∨ z ∉ T → r ≤ (Set.Ioi z).ncard)
    (F : Set (P →o ℕ)) (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (A : Set ((P →o ℕ) × P))
    (valid : ∀ q ∈ A, (q.1 ∈ F ∧ q.1 x < q.1 y) ∧ q.2 ∈ S)
    (good : ∀ q ∈ A, y ≤ q.2 ∧ ∀ a, a ≤ q.2 → q.1 a ≤ q.1 x ∨ y ≤ a) :
    A.ncard + {f ∈ F | f y < f x}.ncard * r ≤ {f ∈ F | f y < f x}.ncard * T.ncard := by
  classical
  let G := {f ∈ F | f y < f x}
  let B := G ×ˢ T
  let E := {q ∈ B | q.1 q.2 + r ≤ Nat.card P}
  have maps (p : (P →o ℕ) × P) (hp : p ∈ A) :
      ∃ q ∈ E, q.1 y = p.1 x ∧ q.1 q.2 = p.1 p.2 ∧
        q.1 = (turn (p.1 x) (p.1 p.2) (P := P) ⟨p.1,(full _).mp (valid p hp).1.1⟩).val := by
    let f : Word P := ⟨p.1,(full _).mp (valid p hp).1.1⟩
    let g := turn (p.1 x) (p.1 p.2) f
    have hz := good p hp
    obtain ⟨he,hl,t,ht,ek⟩ := atPrefix x y hxy hyx f (valid p hp).1.2 p.2 hz.1 hz.2
    have high : f.val x < f.val p.2 := lt_of_lt_of_le (valid p hp).1.2 (f.val.monotone hz.1)
    have ok := keep p.2 (valid p hp).2 t ht (excludes f x p.2 t high ek)
    have lim : g.val t + r ≤ Nat.card P := by
      have b := finish f p.2
      have h := late p.2 (.inl (valid p hp).2)
      have eq : g.val t = f.val p.2 := ek
      omega
    exact ⟨(g.val,t),⟨⟨⟨(full _).mpr g.property,hl⟩,ok⟩,lim⟩,he,ek,rfl⟩
  choose q hq he hk ht using maps
  let φ := fun p => if hp : p ∈ A then q p hp else p
  have onA (p) (hp : p ∈ A) : φ p = q p hp := dif_pos hp
  have one : Set.InjOn φ A := by
    intro p hp r hr eq
    rw [onA p hp,onA r hr] at eq
    have j : p.1 x = r.1 x := by rw [← he p hp,eq,he r hr]
    have k : p.1 p.2 = r.1 r.2 := by rw [← hk p hp,eq,hk r hr]
    let f : Word P := ⟨p.1,(full _).mp (valid p hp).1.1⟩
    let g : Word P := ⟨r.1,(full _).mp (valid r hr).1.1⟩
    have fg : f = g := by
      apply (turn (r.1 x) (r.1 r.2)).injective
      apply Subtype.ext
      have l : (q p hp).1 = (turn (p.1 x) (p.1 p.2) f).val := ht p hp
      rw [j,k] at l
      exact l.symm.trans ((congrArg Prod.fst eq).trans (ht r hr))
    have ef : p.1 = r.1 := congrArg Subtype.val fg
    rw [ef] at k
    exact Prod.ext ef (inj g k)
  have fin : F.Finite := by
    rw [show F = {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)} from Set.ext full]
    exact linExt_finite
  have gf : G.Finite := fin.sep _
  have small : B.Finite := gf.prod (Set.toFinite _)
  have sub : E ⊆ B := fun _ h => h.1
  have into : A.ncard ≤ E.ncard :=
    Set.ncard_le_ncard_of_injOn φ (fun p hp => onA p hp ▸ hq p hp) one (small.subset sub)
  let I := Set.Icc (Nat.card P - r + 1) (Nat.card P)
  have hr : r ≤ Nat.card P :=
    (late y (.inr miss)).trans (Set.ncard_le_card _)
  have ic : I.ncard = r := by
    dsimp [I]
    rw [Set.ncard_Icc_nat]
    omega
  let label := fun q : (P →o ℕ) × P => (q.1,q.1 q.2)
  have cover : G ×ˢ I ⊆ label '' (B \ E) := by
    rintro ⟨g,k⟩ ⟨hg,hk⟩
    have hl : Nat.card P - r + 1 ≤ k := hk.1
    have hu : k ≤ Nat.card P := hk.2
    have hg' : g ∈ F := hg.1
    let w : Word P := ⟨g,(full _).mp hg'⟩
    obtain ⟨t,ht⟩ := place w k (by omega) hu
    have above : t ∈ T := by
      by_contra hn
      have := late t (.inr hn)
      have e := finish w t
      omega
    have eq : g t = k := ht
    refine ⟨(g,t),⟨⟨hg,above⟩,?_⟩,Prod.ext rfl eq⟩
    intro h
    have e : g t + r ≤ Nat.card P := h.2
    omega
  have rem := (Set.ncard_le_ncard cover (small.sdiff.image label)).trans
    (Set.ncard_image_le small.sdiff)
  rw [Set.ncard_prod,ic] at rem
  have size := Set.ncard_sdiff_add_ncard B E small (small.subset sub)
  rw [Set.union_eq_self_of_subset_right sub] at size
  have final : A.ncard + G.ncard * r ≤ B.ncard := by omega
  dsimp only [B,G] at final
  rw [Set.ncard_prod] at final
  exact final

end MixedMarks

namespace MixedMarks
open OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3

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

variable {P : Type} [PartialOrder P]

/-- Each lost word has a witness to an inversion. -/
theorem charge (F : Set (P →o ℕ)) (fin : F.Finite) (x y : P) (B : Finset P) :
    {f ∈ F | f x < f y}.ncard ≤
      {f ∈ F | f x < f y ∧ ∀ b ∈ B, f b ≤ f x}.ncard +
        ∑ b ∈ B, {f ∈ F | f x < f b}.ncard := by
  classical
  induction B using Finset.induction_on with
  | empty => simp
  | @insert a B ha ih =>
    let D := {f ∈ F | f x < f y ∧ ∀ b ∈ insert a B, f b ≤ f x}
    let E := {f ∈ F | f x < f a}
    have sub : {f ∈ F | f x < f y ∧ ∀ b ∈ B, f b ≤ f x} ⊆ D ∪ E := by
      rintro f ⟨hf,hxy,hb⟩
      by_cases k : f a ≤ f x
      · left
        exact ⟨hf,hxy,fun b h => (Finset.mem_insert.mp h).elim (fun e => e.symm ▸ k) (hb b)⟩
      · exact Or.inr ⟨hf,lt_of_not_ge k⟩
    have fd : D.Finite := fin.sep _
    have fe : E.Finite := fin.sep _
    have lim := Set.ncard_le_ncard sub (fd.union fe)
    have add := Set.ncard_union_add_ncard_inter D E fd fe
    rw [Finset.sum_insert ha]
    change _ ≤ D.ncard + (E.ncard + _)
    omega

variable [Finite P]

/-- Use S together with one family B of sets of earlier labels.
The penalty for each witness is an ordinary ordered-pair count.
No assumption about strong preferences is needed. -/
theorem mixedCount (x y : P) (hxy : ¬x ≤ y) (hyx : ¬y ≤ x)
    (S : Finset P) (B : P → Finset P) (T : Set P) (miss : y ∉ T)
    (cone : ∀ z ∈ S, y ≤ z ∧ ∀ a, a ≤ z → a ≤ x ∨ y ≤ a ∨ ∃ b ∈ B z, a ≤ b)
    (keep : ∀ z ∈ S, ∀ t, x ≤ t → ¬z < t → t ∈ T)
    (r : ℕ) (late : ∀ z : P, z ∈ S ∨ z ∉ T → r ≤ (Set.Ioi z).ncard)
    (F : Set (P →o ℕ)) (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P)) :
    let C (u v : P) := {f ∈ F | f u < f v}.ncard
    (∑ z ∈ S, {f ∈ F | f x < f y ∧ ∀ b ∈ B z, f b ≤ f x}.ncard) +
       C y x * r ≤ C y x * T.ncard ∧
    S.card * C x y + C y x * r ≤
      C y x * T.ncard + ∑ z ∈ S, ∑ b ∈ B z, C x b := by
  classical
  let U := fun z => {f ∈ F | f x < f y ∧ ∀ b ∈ B z, f b ≤ f x}
  let A := {q : (P →o ℕ) × P | q.2 ∈ S ∧ q.1 ∈ U q.2}
  have fin : F.Finite := by
    rw [show F = {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)} from Set.ext full]
    exact linExt_finite
  have valid : ∀ q ∈ A, (q.1 ∈ F ∧ q.1 x < q.1 y) ∧ q.2 ∈ (S : Set P) :=
    fun q h => ⟨⟨h.2.1,h.2.2.1⟩,h.1⟩
  have good : ∀ q ∈ A, y ≤ q.2 ∧ ∀ a, a ≤ q.2 → q.1 a ≤ q.1 x ∨ y ≤ a := by
    intro q h
    obtain ⟨hy,ok⟩ := cone q.2 h.1
    refine ⟨hy,?_⟩
    intro a ha
    rcases ok a ha with l|l|⟨b,hb,ab⟩
    · exact Or.inl (q.1.monotone l)
    · exact Or.inr l
    · exact Or.inl ((q.1.monotone ab).trans (h.2.2.2 b hb))
  have v := pointwise x y hxy hyx S T miss keep r late F full A valid good
  rw [show A.ncard = _ from fiberSize S U (fun _ => fin.sep _)] at v
  refine ⟨v,?_⟩
  have h := Finset.sum_le_sum (s := S) (fun z _ => charge F fin x y (B z))
  rw [Finset.sum_add_distrib, Finset.sum_const, show ∀ a b : ℕ, a • b = a*b from fun _ _ => rfl] at h
  dsimp only [U] at v
  dsimp only
  omega

end MixedMarks

namespace MixedMarks
open OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3
variable {P : Type} [PartialOrder P] [Finite P]

/-- Score every available mark twice, subtracting one for each required witness.
A witness need only have probability at most 1/3 of following x. -/
theorem force (x y : P) (hxy : ¬x ≤ y) (hyx : ¬y ≤ x)
    (S : Finset P) (B : P → Finset P) (T : Set P) (miss : y ∉ T)
    (cone : ∀ z ∈ S, y ≤ z ∧ ∀ a, a ≤ z → a ≤ x ∨ y ≤ a ∨ ∃ b ∈ B z, a ≤ b)
    (keep : ∀ z ∈ S, ∀ t, x ≤ t → ¬z < t → t ∈ T)
    (r : ℕ) (late : ∀ z : P, z ∈ S ∨ z ∉ T → r ≤ (Set.Ioi z).ncard)
    (F : Set (P →o ℕ)) (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (early : ∀ z ∈ S, ∀ b ∈ B z, 3 * {f ∈ F | f x < f b}.ncard ≤ F.ncard)
    (live : S.Nonempty)
    (enough : T.ncard - r + (∑ z ∈ S, (B z).card) ≤ 2 * S.card) :
    3 * {f ∈ F | f x < f y}.ncard ≤ 2 * F.ncard := by
  classical
  let C := fun i j => {f ∈ F | f i < f j}.ncard
  have fin : F.Finite := by
    rw [show F = {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)} from Set.ext full]
    exact linExt_finite
  have pair : C x y + C y x ≤ F.ncard := by
    let X := {f ∈ F | f x < f y}
    let Y := {f ∈ F | f y < f x}
    have sub : X ∪ Y ⊆ F := by rintro f (a|a) <;> exact a.1
    have dis : Disjoint X Y := Set.disjoint_left.mpr fun _ a b => not_lt_of_ge a.2.le b.2
    have h := Set.ncard_le_ncard sub fin
    rw [Set.ncard_union_eq dis (fin.sep _) (fin.sep _)] at h
    exact h
  have bills : 3 * (∑ z ∈ S, ∑ b ∈ B z, C x b) ≤ (∑ z ∈ S, (B z).card) * F.ncard := by
    rw [Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_le_sum ?_
    intro z hz
    rw [Finset.mul_sum]
    have h := Finset.sum_le_sum (s := B z) (fun b hb => early z hz b hb)
    rw [Finset.sum_const,show ∀ a b : ℕ, a • b = a*b from fun _ _ => rfl] at h
    exact h
  have m : S.card * C x y + C y x * r ≤ C y x * T.ncard + ∑ z ∈ S, ∑ b ∈ B z, C x b :=
    (mixedCount x y hxy hyx S B T miss cone keep r late F full).2
  change 3 * C x y ≤ 2 * F.ncard
  by_contra! w
  have v : 3 * C y x ≤ F.ncard := by omega
  have k := Nat.mul_le_mul_right (T.ncard - r) v
  have add := Nat.mul_le_mul_left (C y x) (show T.ncard ≤ T.ncard - r + r by omega)
  rw [Nat.mul_add] at add
  have size := Nat.mul_le_mul_right F.ncard enough
  have huge := Nat.mul_lt_mul_of_pos_left w (Finset.card_pos.mpr live)
  rw [Nat.add_mul] at size
  rw [← Nat.mul_assoc,← Nat.mul_assoc, Nat.mul_comm S.card 3, Nat.mul_comm S.card 2] at huge
  rw [Nat.mul_assoc 3, Nat.mul_assoc 2] at huge
  rw [Nat.mul_assoc 3, Nat.mul_comm F.ncard] at k
  rw [Nat.mul_assoc 2] at size
  omega

end MixedMarks

namespace MixedMarks
open OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3
variable {P : Type} [PartialOrder P] [Finite P]

/-- All marks that need a witness may use b. Taking the witness equal
to x permits a test with no earlier comparison. -/
def Rule (x y b : P) : Prop :=
  ¬x ≤ y ∧ ¬y ≤ x ∧ ∃ (S T : Finset P) (B : P → Finset P),
    y ∉ T ∧ S.Nonempty ∧
    (∀ z ∈ S, y ≤ z ∧ ∀ a, a ≤ z → a ≤ x ∨ y ≤ a ∨ ∃ c ∈ B z, a ≤ c) ∧
    (∀ z ∈ S, ∀ t, x ≤ t → ¬z < t → t ∈ T) ∧
    (∀ z ∈ S, ∀ c ∈ B z, c = b) ∧
    T.card + (∑ z ∈ S, (B z).card) ≤ 2 * S.card

theorem useRule {x y b : P} (a : Rule x y b)
    (F : Set (P →o ℕ)) (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (h : 3 * {f ∈ F | f x < f b}.ncard ≤ F.ncard) :
    3 * {f ∈ F | f x < f y}.ncard ≤ 2 * F.ncard := by
  obtain ⟨hxy,hyx,S,T,B,miss,live,good,keep,unique,large⟩ := a
  refine force x y hxy hyx S B T miss good keep 0 (fun _ _ => Nat.zero_le _) F full ?_ live ?_
  · intro z hz c hc
    rw [unique z hz c hc]
    exact h
  · simpa only [Set.ncard_coe_finset,Nat.sub_zero] using large

def Balanced (F : Set (P →o ℕ)) (x y : P) :=
  ({f ∈ F | f x < f y}.ncard / F.ncard : ℚ) ∈ Set.Icc (1/3) (2/3)

theorem cross (x y u v : P)
    (a : Rule x u x) (b : Rule y v y) (c : Rule x y u) (d : Rule y x v)
    (F : Set (P →o ℕ)) (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P)) :
    Balanced F x u ∨ Balanced F y v ∨ Balanced F x y := by
  have fin : F.Finite := by
    rw [show F = {f : P →o ℕ | Set.range f = Set.Icc 1 (Nat.card P)} from Set.ext full]
    exact linExt_finite
  have pos : (0 : ℚ) < F.ncard := by
    have r : 0 < F.ncard := (Set.ncard_pos fin).mpr (by
      rw [show F = {f : P →o ℕ | Set.range f = Set.Icc 1 (Nat.card P)} from Set.ext full]
      exact linExt_nonempty P)
    exact_mod_cast r
  let C (i j : P) := {f ∈ F | f i < f j}.ncard
  have diag (i : P) : 3 * C i i ≤ F.ncard := by
    simp [C]
  have good (i j : P) (l : F.ncard ≤ 3 * C i j) (r : 3 * C i j ≤ 2 * F.ncard) :
      Balanced F i j := by
    change 1/3 ≤ (C i j : ℚ)/F.ncard ∧ (C i j : ℚ)/F.ncard ≤ 2/3
    constructor
    · apply (le_div_iff₀ pos).mpr
      have h : (F.ncard : ℚ) ≤ 3 * (C i j : ℚ) := by exact_mod_cast l
      linarith
    · apply (div_le_iff₀ pos).mpr
      have h : 3 * (C i j : ℚ) ≤ 2 * (F.ncard : ℚ) := by exact_mod_cast r
      linarith
  have left : 3 * C x u ≤ 2 * F.ncard := useRule a F full (diag x)
  have right : 3 * C y v ≤ 2 * F.ncard := useRule b F full (diag y)
  by_cases l : F.ncard ≤ 3 * C x u
  · exact Or.inl (good x u l left)
  by_cases r : F.ncard ≤ 3 * C y v
  · exact Or.inr (Or.inl (good y v r right))
  have q : 3 * C x y ≤ 2 * F.ncard := useRule c F full (le_of_not_ge l)
  have q' : 3 * C y x ≤ 2 * F.ncard := useRule d F full (le_of_not_ge r)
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
      have ne : f x ≠ f y := fun h => c.1 (linExt_injective (σ := f) ((full f).mp hf) h).le
      exact (lt_or_gt_of_ne ne).imp (fun h => ⟨hf,h⟩) (fun h => ⟨hf,h⟩)
  exact Or.inr (Or.inr (good x y (by omega) q))
end MixedMarks



/- A permutation that preserves all comparisons after adding one
strong comparison has to fix every point.
Credit @markjspivey-xwisee, with Codex assistance. Apache-2.0. -/
namespace Robust
open OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3
variable {P : Type} [PartialOrder P] [Finite P]

def Rigid (P : Type) [PartialOrder P] (R : P → P → Prop) : Prop :=
  ∀ c d, R c d → ∀ e : Equiv.Perm P,
    (∀ u v, u ≤ v → e u ≤ e v ∨ e u ≤ c ∧ d ≤ e v) → ∀ x, e x = x

omit [PartialOrder P] in
theorem increasingId (R : P → P → Prop) (ir : ∀ a, ¬ R a a)
    (tr : ∀ a b c, R a b → R b c → R a c) (all : ∀ a b, a ≠ b → R a b ∨ R b a)
    (e : Equiv.Perm P) (back : ∀ a b, R (e a) (e b) → R a b) (x : P) :
    e x = x := by
  let L (i : P) := {j : P | R j i}
  have grow (i j : P) (ij : R i j) : (L i).ncard < (L j).ncard := by
    exact Set.ncard_lt_ncard ⟨fun k h => tr _ _ _ h ij,fun h => ir i (h ij)⟩ (Set.toFinite _)
  have same : (L x).ncard = (L (e x)).ncard := by
    refine Set.ncard_congr (fun a _ => e a) ?_ (fun _ _ _ _ h => e.injective h) ?_
    · intro a ax
      have ne : e a ≠ e x := by
        intro h
        have q := e.injective h
        subst a
        exact ir _ ax
      exact (all _ _ ne).resolve_right (fun h => ir a (tr _ _ _ ax (back _ _ h)))
    · intro b h
      obtain ⟨a,rfl⟩ := e.surjective b
      exact ⟨a,back _ _ h,rfl⟩
  by_contra hn
  rcases all _ _ hn with h|h
  · exact (grow _ _ h).ne same.symm
  exact (grow _ _ h).ne same

theorem rigid (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (fin : F.Finite) (R : P → P → Prop)
    (defR : ∀ a b, R a b ↔ 2 * F.ncard < 3 * {f ∈ F | f a < f b}.ncard)
    (ir : ∀ a, ¬ R a a) (tr : ∀ a b c, R a b → R b c → R a c)
    (all : ∀ a b, a ≠ b → R a b ∨ R b a) : Rigid P R := by
  classical
  intro c d cd e ok
  refine increasingId R ir tr all e ?_
  intro a b strong
  have ne : a ≠ b := by rintro rfl; exact ir _ strong
  refine (all _ _ ne).resolve_right ?_
  intro rev
  let A := {f ∈ F | f c < f d}
  let B := {f ∈ F | f (e a) < f (e b)}
  let C := {f ∈ F | f a < f b}
  let D := {f ∈ F | f b < f a}
  let φ : (P →o ℕ) → (P →o ℕ) := fun f =>
    if h : f c < f d then
      ⟨fun u => f (e u),by
        intro u v uv
        rcases ok _ _ uv with le|⟨l,r⟩
        · exact f.monotone le
        exact (f.monotone l).trans (h.le.trans (f.monotone r))⟩
    else f
  have act (f : P →o ℕ) (h : f ∈ A) (u : P) : φ f u = f (e u) := by
    unfold φ
    rw [dif_pos h.2]
    rfl
  have image : Set.MapsTo φ (A ∩ B) C := by
    intro f hf
    refine ⟨(full _).mpr ?_,by rw [act f hf.1,act f hf.1]; exact hf.2.2⟩
    rw [← (full f).mp hf.1.1]
    ext n
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨e u,(act f hf.1 u).symm⟩
    · rintro ⟨u,rfl⟩
      obtain ⟨v,rfl⟩ := e.surjective u
      exact ⟨v,act f hf.1 v⟩
  have one : Set.InjOn φ (A ∩ B) := by
    intro f hf g hg eq
    ext u
    obtain ⟨v,rfl⟩ := e.surjective u
    rw [← act f hf.1,← act g hg.1,eq]
  have low := Set.ncard_le_ncard_of_injOn φ image one (fin.sep _)
  have sub : A ∪ B ⊆ F := by rintro _ (h|h) <;> exact h.1
  have sub' : C ∪ D ⊆ F := by rintro _ (h|h) <;> exact h.1
  have dis : Disjoint C D := Set.disjoint_left.mpr fun _ h k => not_lt_of_ge h.2.le k.2
  have ab := Set.ncard_union_add_ncard_inter A B (fin.sep _) (fin.sep _)
  have up := Set.ncard_le_ncard sub fin
  have upper := Set.ncard_le_ncard sub' fin
  rw [Set.ncard_union_eq dis (fin.sep _) (fin.sep _)] at upper
  have h1 : 2 * F.ncard < 3 * A.ncard := (defR _ _).mp cd
  have h2 : 2 * F.ncard < 3 * B.ncard := (defR _ _).mp strong
  have h3 : 2 * F.ncard < 3 * D.ncard := (defR _ _).mp rev
  omega
end Robust

namespace Robust
open OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3
open MixedMarks

variable {P : Type} [PartialOrder P] [Finite P]

def Limits (P : Type) [PartialOrder P] (R : P → P → Prop) : Prop :=
  ∀ x y, R x y → ¬x ≤ y → ¬y ≤ x →
  ∀ (S : Finset P) (B : P → Finset P) (T : Finset P) (r : ℕ),
    S.Nonempty → y ∉ T →
    (∀ z ∈ S, y ≤ z ∧ ∀ a, a ≤ z → a ≤ x ∨ y ≤ a ∨ ∃ b ∈ B z, a ≤ b) →
    (∀ z ∈ S, ∀ t, x ≤ t → ¬z < t → t ∈ T) →
    (∀ z, z ∈ S ∨ z ∉ T → r ≤ (Set.Ioi z).ncard) →
    (∀ z ∈ S, ∀ b ∈ B z, R b x) →
    2 * S.card + r < T.card + ∑ z ∈ S, (B z).card

/-- A strong direction leaves strictly more available places than
the total cost of the marks, including the excluded final ranks. -/
theorem cost (F : Set (P →o ℕ)) (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P)) :
    Limits P (fun x y => 2 * F.ncard < 3 * {f ∈ F | f x < f y}.ncard) := by
  classical
  intro x y win hxy hyx S B T r live miss cone keep late early
  have cap : r ≤ T.card := by
    let U := {t : P | t ∉ T}
    obtain ⟨v,_,hv,mx⟩ := (Set.toFinite U).exists_le_maximal (show y ∈ U from miss)
    apply (late v (.inr hv)).trans
    rw [← Set.ncard_coe_finset T]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    intro t ht
    by_contra out
    exact (show v < t from ht).not_ge (mx out (le_of_lt ht))
  have fin : F.Finite := by
    rw [show F = {f : P →o ℕ | Set.range f = Set.Icc 1 (Nat.card P)} from Set.ext full]
    exact linExt_finite
  by_contra! bad
  apply not_le.mpr win
  refine MixedMarks.force x y hxy hyx S B (T : Set P) miss cone keep r late F full ?_ live ?_
  · intro z hz b hb
    have h := early z hz b hb
    let A := {f ∈ F | f b < f x}
    let D := {f ∈ F | f x < f b}
    have sub : A ∪ D ⊆ F := by rintro f (a|a) <;> exact a.1
    have dis : Disjoint A D := Set.disjoint_left.mpr fun _ a d => not_lt_of_ge a.2.le d.2
    have k := Set.ncard_le_ncard sub fin
    rw [Set.ncard_union_eq dis (fin.sep _) (fin.sep _)] at k
    change 2 * F.ncard < 3 * A.ncard at h
    change 3 * D.ncard ≤ F.ncard
    omega
  · rw [Set.ncard_coe_finset]
    omega

end Robust

namespace Robust
open OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3
open MixedMarks
variable {P : Type} [PartialOrder P]
-- Rank reversal, adapted from our earlier MinimumFrontier.reverseTimes
-- and reverse_count in the two-minimum proof (PR #300652).
noncomputable def flipRank (f : P →o ℕ) : Pᵒᵈ →o ℕ :=
  ⟨fun x => Nat.card P + 1 - f (OrderDual.ofDual x),
   fun _ _ h => Nat.sub_le_sub_left (f.monotone h) _⟩

theorem flip_full {f : P →o ℕ} (h : Set.range f = Set.Icc 1 (Nat.card P)) :
    Set.range (flipRank f) = Set.Icc 1 (Nat.card Pᵒᵈ) := by
  have hd : Nat.card Pᵒᵈ = Nat.card P := rfl
  rw [hd]
  ext k
  constructor
  · rintro ⟨x,rfl⟩
    have hx := linExt_mem_Icc (σ := f) h (OrderDual.ofDual x)
    rw [Set.mem_Icc] at hx ⊢
    change 1 ≤ Nat.card P + 1 - f (OrderDual.ofDual x) ∧
      Nat.card P + 1 - f (OrderDual.ofDual x) ≤ Nat.card P
    omega
  · rw [Set.mem_Icc]
    rintro ⟨l,u⟩
    have hm : Nat.card P + 1 - k ∈ Set.range f := by rw [h,Set.mem_Icc]; omega
    obtain ⟨x,hx⟩ := hm
    refine ⟨OrderDual.toDual x,?_⟩
    change Nat.card P + 1 - f x = k
    omega

theorem flip_twice {f : P →o ℕ} (h : Set.range f = Set.Icc 1 (Nat.card P)) :
    flipRank (flipRank f) = f := by
  ext x
  change Nat.card P + 1 - (Nat.card P + 1 - f x) = f x
  have hx := (linExt_mem_Icc (σ := f) h x).2
  omega

theorem flip_order {f : P →o ℕ} (h : Set.range f = Set.Icc 1 (Nat.card P)) (a b : P) :
    flipRank f (OrderDual.toDual a) < flipRank f (OrderDual.toDual b) ↔ f b < f a := by
  change Nat.card P + 1 - f a < Nat.card P + 1 - f b ↔ _
  have ha := (linExt_mem_Icc (σ := f) h a).2
  have hb := (linExt_mem_Icc (σ := f) h b).2
  omega

theorem flip_count (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P)) (x y : P) :
    {f ∈ F | f x < f y}.ncard =
    {g : Pᵒᵈ →o ℕ | Set.range g = Set.Icc 1 (Nat.card Pᵒᵈ) ∧
      g (OrderDual.toDual y) < g (OrderDual.toDual x)}.ncard := by
  refine Set.ncard_congr (fun f _ => flipRank f) ?_ ?_ ?_
  · intro f hf
    have h := (full _).mp hf.1
    exact ⟨flip_full h, (flip_order h y x).mpr hf.2⟩
  · intro f g hf hg he
    exact (flip_twice ((full f).mp hf.1)).symm.trans
      ((congrArg flipRank he).trans (flip_twice ((full g).mp hg.1)))
  · rintro g ⟨hg,hb⟩
    have hm := (full (flipRank g)).mpr (flip_full hg)
    refine ⟨flipRank g,⟨hm,?_⟩,flip_twice hg⟩
    exact (flip_order hg (OrderDual.toDual x) (OrderDual.toDual y)).mpr hb

theorem noStrongTriangle (x y z : P) (F : Set (P →o ℕ)) (fin : F.Finite)
    (h₁ : 2 * F.ncard < 3 * {f ∈ F | f x < f y}.ncard)
    (h₂ : 2 * F.ncard < 3 * {f ∈ F | f y < f z}.ncard) :
    3 * {f ∈ F | f z < f x}.ncard ≤ 2 * F.ncard := by
  let A := {f ∈ F | f x < f y}
  let B := {f ∈ F | f y < f z}
  let C := {f ∈ F | f z < f x}
  have sub : A ∪ B ⊆ F := by rintro f (a|a) <;> exact a.1
  have sub' : A ∩ B ∪ C ⊆ F := by
    rintro f (a|a)
    · exact a.1.1
    · exact a.1
  have dis : Disjoint (A ∩ B) C := by
    refine Set.disjoint_left.mpr ?_
    intro f p q
    exact (not_lt_of_ge (lt_trans p.1.2 p.2.2).le) q.2
  have h₃ := Set.ncard_le_ncard sub fin
  have h₄ := Set.ncard_le_ncard sub' fin
  have fa : A.Finite := fin.sep _
  rw [Set.ncard_union_eq dis (fa.inter_of_left _) (fin.sep _)] at h₄
  have eq := Set.ncard_union_add_ncard_inter A B fa (fin.sep _)
  change 2 * F.ncard < 3 * A.ncard at h₁
  change 2 * F.ncard < 3 * B.ncard at h₂
  change 3 * C.ncard ≤ 2 * F.ncard
  omega

variable [Finite P]

omit [Finite P] in
theorem flippedTotal (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P)) :
    F.ncard = {g : Pᵒᵈ →o ℕ | Set.range g = Set.Icc 1 (Nat.card Pᵒᵈ)}.ncard := by
  refine Set.ncard_congr (fun f _ => flipRank f) ?_ ?_ ?_
  · exact fun f h => flip_full ((full f).mp h)
  · intro f g hf hg he
    exact (flip_twice ((full f).mp hf)).symm.trans
      ((congrArg flipRank he).trans (flip_twice ((full g).mp hg)))
  · intro g hg
    exact ⟨flipRank g,(full _).mpr (flip_full hg),flip_twice hg⟩

def Coherent (P : Type) [PartialOrder P] (F : Set (P →o ℕ)) (Test : (Q : Type) → [PartialOrder Q] → (Q → Q → Prop) → Prop) :=
  ∃ R : P → P → Prop, (∀ a, ¬ R a a) ∧
    (∀ a b c, R a b → R b c → R a c) ∧ (∀ a b, a ≠ b → R a b ∨ R b a) ∧
    (∀ a b, a < b → R a b) ∧ Rigid P R ∧
    (∀ a b, R a b ↔ 2*F.ncard < 3*{f ∈ F | f a < f b}.ncard) ∧ Test P R ∧
    Test Pᵒᵈ (fun a b => R (OrderDual.ofDual b) (OrderDual.ofDual a))

/-- In the absence of balance one strict total order must pass all the
upper and lower tests, including tests that depend on its own earlier points. -/
theorem globalLimits (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (no : ¬ ∃ a b, MixedMarks.Balanced F a b) : Coherent P F @Limits := by
  classical
  have eq : F = {f : P →o ℕ | Set.range f = Set.Icc 1 (Nat.card P)} := Set.ext full
  have fin : F.Finite := eq.symm ▸ linExt_finite
  have pos : 0 < F.ncard := (Set.ncard_pos fin).mpr (by rw [eq]; exact linExt_nonempty P)
  let C (x y : P) := {f ∈ F | f x < f y}.ncard
  let R (x y : P) := 2 * F.ncard < 3 * C x y
  have irr : ∀ i, ¬ R i i := by simp [R,C]
  have all (i j : P) (ne : i ≠ j) : R i j ∨ R j i := by
    have sum : C i j + C j i = F.ncard := by
      have dis : Disjoint {f ∈ F | f i < f j} {f ∈ F | f j < f i} :=
        Set.disjoint_left.mpr fun _ a b => not_lt_of_ge a.2.le b.2
      dsimp only [C]
      rw [← Set.ncard_union_eq dis (fin.sep _) (fin.sep _)]
      apply congrArg Set.ncard
      ext f
      constructor
      · rintro (h|h) <;> exact h.1
      · intro hf
        have e : f i ≠ f j := fun h => ne (linExt_injective (σ:=f) ((full _).mp hf) h)
        exact (lt_or_gt_of_ne e).imp (fun h => ⟨hf,h⟩) (fun h => ⟨hf,h⟩)
    by_contra! h
    apply no
    refine ⟨i,j,?_⟩
    dsimp only [R] at h
    have lo : F.ncard ≤ 3 * C i j := by omega
    have hi : 3 * C i j ≤ 2 * F.ncard := by omega
    have hn : (0 : ℚ) < F.ncard := by exact_mod_cast pos
    change 1/3 ≤ (C i j : ℚ) / F.ncard ∧ (C i j : ℚ) / F.ncard ≤ 2/3
    constructor
    · apply (le_div_iff₀ hn).mpr
      have hl : (F.ncard : ℚ) ≤ 3 * (C i j : ℚ) := by exact_mod_cast lo
      linarith
    · apply (div_le_iff₀ hn).mpr
      have hh : 3 * (C i j : ℚ) ≤ 2 * (F.ncard : ℚ) := by exact_mod_cast hi
      linarith
  have tr : ∀ a b c, R a b → R b c → R a c := by
    intro a b c ab bc
    have ne : a ≠ c := by
      intro e
      subst c
      have h' : Disjoint {f ∈ F | f a < f b} {f ∈ F | f b < f a} :=
        Set.disjoint_left.mpr fun _ u v => not_lt_of_ge u.2.le v.2
      have sub : {f ∈ F | f a < f b} ∪ {f ∈ F | f b < f a} ⊆ F := by
        rintro f (h|h) <;> exact h.1
      have sz := Set.ncard_le_ncard sub fin
      rw [Set.ncard_union_eq h' (fin.sep _) (fin.sep _)] at sz
      dsimp only [R,C] at ab bc
      omega
    exact (all a c ne).resolve_right (not_lt.mpr (noStrongTriangle _ _ _ F fin ab bc))
  refine ⟨R,irr,tr,all,?_,rigid F full fin R (fun _ _ => Iff.rfl) irr tr all,(fun _ _ => Iff.rfl),cost F full,?_⟩
  · intro a b lt
    have e : {f ∈ F | f a < f b} = F := by
      ext f
      refine ⟨fun h => h.1, fun hf => ⟨hf,lt_of_le_of_ne (f.monotone lt.le) ?_⟩⟩
      exact fun h => lt.ne (linExt_injective (σ:=f) ((full f).mp hf) h)
    dsimp only [R,C]
    rw [e]
    omega
  · let G := {g : Pᵒᵈ →o ℕ | Set.range g = Set.Icc 1 (Nat.card Pᵒᵈ)}
    have flip : (fun a b : Pᵒᵈ => R (OrderDual.ofDual b) (OrderDual.ofDual a)) =
        (fun a b : Pᵒᵈ => 2 * G.ncard < 3 * {g ∈ G | g a < g b}.ncard) := by
      funext a b
      dsimp only [R,C]
      rw [flip_count F full,flippedTotal F full]
      rfl
    rw [flip]
    exact cost G (fun _ => Iff.rfl)
end Robust



/- Removing one cover from an order with a nonidentity automorphism.
The larger order is allowed to have arbitrary height and width.
Credit @markjspivey-xwisee with Codex assistance. Apache-2.0. -/
namespace Robust
variable {P : Type} [PartialOrder P] [Finite P]

omit [Finite P] in
/-- A critical pair cannot be oriented backwards. The relabeling in
this direction exchanges the endpoints. -/
theorem critical (R : P → P → Prop) (rg : Rigid P R) {a b : P}
    (ne : a ≠ b) (ba : ¬b ≤ a) (lo : ∀ i, i < a → i ≤ b) (hi : ∀ j, b < j → a ≤ j) :
    ¬ R b a := by
  classical
  intro rev
  apply ne
  symm
  rw [← Equiv.swap_apply_left a b]
  apply rg b a rev (Equiv.swap a b)
  intro i j ij
  by_cases eq : i=j
  · subst j; exact .inl le_rfl
  have lt := lt_of_le_of_ne ij eq
  by_cases ia : i=a
  · subst i
    rw [Equiv.swap_apply_left]
    by_cases jb : j=b
    · subst j; rw [Equiv.swap_apply_right];exact .inr ⟨le_rfl,le_rfl⟩
    rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm eq) jb]
    exact .inr ⟨le_rfl,ij⟩
  by_cases jb : j=b
  · subst j
    rw [Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne ia eq]
    exact .inr ⟨ij,le_rfl⟩
  by_cases ib : i=b
  · subst i
    rw [Equiv.swap_apply_right]
    by_cases ja : j=a
    · subst j;rw [Equiv.swap_apply_left]
      exact False.elim (ba ij)
    rw [Equiv.swap_apply_of_ne_of_ne ja jb]
    exact .inl (hi _ lt)
  rw [Equiv.swap_apply_of_ne_of_ne ia ib]
  by_cases ja : j=a
  · subst j; rw [Equiv.swap_apply_left]; exact .inl (lo _ lt)
  rw [Equiv.swap_apply_of_ne_of_ne ja jb]
  exact .inl ij

/-- Suppose adding just one missing comparison to P yields Q, which
has a nonidentity order automorphism. Then P has a balanced pair. -/
theorem coverDeletion {Q : Type} [PartialOrder Q] (f : P ≃ Q) (a b : P)
    (missing : ¬a ≤ b)
    (added : ∀ i j, f i ≤ f j ↔ i ≤ j ∨ i=a ∧ j=b)
    (g : Q ≃o Q) (z : Q) (moved : g z ≠ z)
    (F : Set (P →o ℕ)) (full : ∀ w, w ∈ F ↔ Set.range w = Set.Icc 1 (Nat.card P)) :
    ∃ x y, MixedMarks.Balanced F x y := by
  by_contra no
  obtain ⟨R,_,_,all,_,rg,_⟩ := globalLimits F full no
  have ne : a ≠ b := fun h => missing h.le
  have ab : f a ≤ f b := (added _ _).mpr (.inr ⟨rfl,rfl⟩)
  have win : R a b := by
    refine (all a b ne).resolve_right (critical R rg ne (fun l => ne (f.injective (le_antisymm ab ((added _ _).mpr (.inl l))))) ?_ ?_)
    · intro i ia
      exact ((added i b).mp (((added i a).mpr (.inl ia.le)).trans ab)).resolve_right
        (fun h => ia.ne h.1)
    intro j bj
    exact ((added a j).mp (ab.trans ((added b j).mpr (.inl bj.le)))).resolve_right
      (fun h => bj.ne h.2.symm)
  let e : Equiv.Perm P := (f.trans g.toEquiv).trans f.symm
  have fe (i : P) : f (e i) = g (f i) := f.apply_symm_apply _
  have ok : ∀ i j, i ≤ j → e i ≤ e j ∨ e i ≤ a ∧ b ≤ e j := by
    intro i j ij
    have q : f (e i) ≤ f (e j) := by
      rw [fe,fe]
      exact g.monotone ((added _ _).mpr (.inl ij))
    exact ((added _ _).mp q).imp_right (fun h => ⟨h.1.le,h.2.ge⟩)
  obtain ⟨i,rfl⟩ := f.surjective z
  exact moved ((fe i).symm.trans (congrArg f (rg _ _ win e ok i)))
end Robust

theorem OMA.solution : OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H2_R1_H2_R1.H3 := by
  intro P i j F full
  exact ⟨fun x y u v a b c d => MixedMarks.cross x y u v a b c d F full,
    Robust.globalLimits F full⟩
