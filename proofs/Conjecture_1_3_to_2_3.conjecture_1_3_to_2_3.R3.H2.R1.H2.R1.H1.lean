import OMAReductions.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H2_R1_H2_R1

-- Credit: @markjspivey-xwisee
/- The adjacent involutions are the standard operators on linear extensions
(see Ayyer, Klee and Schilling, arXiv:1205.7074). We conjugate a single
exchange by a sweep ending at a marked rank. The mark is recoverable,
and the two possible sets of labels at that rank give the odds estimate.
The joint estimate below counts unions of predecessor sets. As a
corollary, amongMinima finds a balanced pair within any selected set
of at least two minima each due by three halves the size of that set.
The proof uses the counting conventions of our two-minimum work. -/

open OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3

namespace MarkedExtension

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
theorem mark (x y : P) (hxy : ¬x ≤ y) (hyx : ¬y ≤ x)
    (f : Word P) (h : f.val x < f.val y)
    (z : P) (hyz : y ≤ z) (cone : ∀ a, a ≤ z → a ≤ x ∨ y ≤ a) :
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
    · have := v.val.monotone ax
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

/-- Restrict the source marks to any safe set S. The target set T
may omit every common strict successor of S. If all source marks and
all points outside T finish early, discard the final r ranks as well. -/
theorem restricted (x y : P) (hxy : ¬x ≤ y) (hyx : ¬y ≤ x)
    (S T : Set P) (miss : y ∉ T)
    (good : ∀ z ∈ S, y ≤ z ∧ ∀ a, a ≤ z → a ≤ x ∨ y ≤ a)
    (keep : ∀ z ∈ S, ∀ t, x ≤ t → ¬z < t → t ∈ T)
    (r : ℕ) (late : ∀ z : P, z ∈ S ∨ z ∉ T → r ≤ (Set.Ioi z).ncard)
    (F : Set (P →o ℕ)) (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P)) :
    {f ∈ F | f x < f y}.ncard * S.ncard +
      {f ∈ F | f y < f x}.ncard * r ≤ {f ∈ F | f y < f x}.ncard * T.ncard := by
  classical
  let A := {f ∈ F | f x < f y} ×ˢ S
  let G := {f ∈ F | f y < f x}
  let B := G ×ˢ T
  let E := {q ∈ B | q.1 q.2 + r ≤ Nat.card P}
  have maps (p : (P →o ℕ) × P) (hp : p ∈ A) :
      ∃ q ∈ E, q.1 y = p.1 x ∧ q.1 q.2 = p.1 p.2 ∧
        q.1 = (turn (p.1 x) (p.1 p.2) (P := P) ⟨p.1,(full _).mp hp.1.1⟩).val := by
    let f : Word P := ⟨p.1,(full _).mp hp.1.1⟩
    let g := turn (p.1 x) (p.1 p.2) f
    have hz := good p.2 hp.2
    obtain ⟨he,hl,t,ht,ek⟩ := mark x y hxy hyx f hp.1.2 p.2 hz.1 hz.2
    have high : f.val x < f.val p.2 := lt_of_lt_of_le hp.1.2 (f.val.monotone hz.1)
    have ok := keep p.2 hp.2 t ht (excludes f x p.2 t high ek)
    have lim : g.val t + r ≤ Nat.card P := by
      have b := finish f p.2
      have h := late p.2 (.inl hp.2)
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
    let f : Word P := ⟨p.1,(full _).mp hp.1.1⟩
    let g : Word P := ⟨r.1,(full _).mp hr.1.1⟩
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
  dsimp only [A,B,G] at final
  rw [Set.ncard_prod,Set.ncard_prod] at final
  exact final

theorem clipped (x y : P) (hxy : ¬x ≤ y) (hyx : ¬y ≤ x)
    (r : ℕ) (late : ∀ z : P, (y ≤ z ∧ ∀ a, a ≤ z → a ≤ x ∨ y ≤ a) ∨ ¬x ≤ z →
       r ≤ (Set.Ioi z).ncard)
    (F : Set (P →o ℕ)) (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P)) :
    {f ∈ F | f x < f y}.ncard * {z | y ≤ z ∧ ∀ a, a ≤ z → a ≤ x ∨ y ≤ a}.ncard +
      {f ∈ F | f y < f x}.ncard * r ≤ {f ∈ F | f y < f x}.ncard * (Set.Ici x).ncard := by
  exact restricted x y hxy hyx _ (Set.Ici x) hxy
    (fun _ h => h) (fun _ _ _ h _ => h) r late F full

end MarkedExtension

namespace MarkedExtension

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

theorem dual_odds [Finite P] (x y : P) (hxy : ¬x ≤ y) (hyx : ¬y ≤ x)
    (s : ℕ) (late : ∀ z, (z ≤ x ∧ ∀ a, z ≤ a → y ≤ a ∨ a ≤ x) ∨ ¬z ≤ y →
      s ≤ (Set.Iio z).ncard)
    (F : Set (P →o ℕ)) (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P)) :
    {f ∈ F | f x < f y}.ncard * {z | z ≤ x ∧ ∀ a, z ≤ a → y ≤ a ∨ a ≤ x}.ncard +
      {f ∈ F | f y < f x}.ncard * s ≤
      {f ∈ F | f y < f x}.ncard * (Set.Iic y).ncard := by
  rw [flip_count F full x y, flip_count F full y x]
  exact clipped (OrderDual.toDual y) (OrderDual.toDual x) hxy hyx s late
    {g : Pᵒᵈ →o ℕ | Set.range g = Set.Icc 1 (Nat.card Pᵒᵈ)} (fun _ => Iff.rfl)

end MarkedExtension


namespace MarkedExtension
variable {P : Type} [PartialOrder P] [Finite P] {y : P}

instance wordFin : Finite (Word P) := Set.finite_coe_iff.mpr (linExt_finite (P := P))
def Lead (x y : P) := {f : Word P | f.val x < f.val y}
noncomputable def L (z : P) := Nat.card P - (Set.Ioi z).ncard
noncomputable def advance (P : Type) [PartialOrder P] [Finite P] (i r : ℕ) :
    Equiv.Perm (Word P) := sweep i (r-i)

theorem rankLe (f : Word P) (z : P) : f.val z ≤ L z := by
  have h := finish f z
  unfold L
  omega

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

def late (y : P) (d : ℕ) := {f : Word P | d < f.val y}

/-- Move a minimal y from its late position to any earlier position,
and record where it came from. -/
theorem tailCap (hy : ∀ a, ¬a < y) (d : ℕ) (le : d ≤ L y) :
    L y * (late y d).ncard + d * Nat.card (Word P) ≤ L y * Nat.card (Word P) := by
  let φ : ℕ × Word P → ℕ × Word P := fun ⟨i,f⟩ =>
    (f.val y,advance P i (f.val y) f)
  let U := Set.Ioc 0 d ×ˢ late y d
  have pos (a : ℕ × Word P) (ha : a ∈ U) : (φ a).2.val y = a.1 :=
    by
      have le : a.1 ≤ a.2.val y := ha.1.2.trans (Nat.le_of_lt ha.2)
      obtain ⟨z,zy,hz⟩ := transport a.1 (a.2.val y - a.1) ha.1.1 a.2 y
        (Nat.add_sub_of_le le).symm
      have e := zy.eq_or_lt.resolve_right (hy z)
      subst z
      exact hz
  have into : Set.MapsTo φ U (Set.Ioc d (L y) ×ˢ (late y d)ᶜ) := by
    intro a ha
    refine ⟨⟨ha.2,rankLe _ _⟩,?_⟩
    exact (not_lt.mpr ((pos a ha).le.trans ha.1.2))
  have one : Set.InjOn φ U := by
    rintro ⟨i,f⟩ hf ⟨j,g⟩ hg e
    have h : i = j := (pos _ hf).symm.trans ((congrArg (fun q : ℕ × Word P =>
      q.2.val y) e).trans (pos _ hg))
    have eq : f.val y = g.val y := congrArg Prod.fst e
    have u : advance P i (f.val y) f = advance P j (g.val y) g := congrArg Prod.snd e
    rw [h,eq] at u
    rw [h,(advance P _ _).injective u]
  have b := Set.ncard_le_ncard_of_injOn _ into one
    ((Set.finite_Ioc _ _).prod (Set.toFinite _))
  unfold U at b
  rw [Set.ncard_prod,Set.ncard_prod,Set.ncard_Ioc_nat,Set.ncard_Ioc_nat,
    Nat.sub_zero,Nat.sub_mul] at b
  have r := Set.ncard_add_ncard_compl (late y d)
  rw [← r, Nat.mul_add d, Nat.mul_add (L y)]
  have g := Nat.mul_le_mul_right (late y d)ᶜ.ncard le
  omega

variable {ι : Type}

def need (a : ι → P) (T : Finset ι) : Set P := {z | ∃ j ∈ T, z ≤ a j}

theorem beforeRank (f : Word P) (y : P) (a : ι → P) (T : Finset ι)
    (h : ∀ i ∈ T, f.val (a i) < f.val y) :
    (need a T).ncard < f.val y := by
  have sl : (need a T).ncard ≤ (Set.Icc 1 (f.val y - 1)).ncard := by
    refine Set.ncard_le_ncard_of_injOn f.val ?_ (inj f).injOn
    rintro z ⟨j,hj,zj⟩
    have lt := lt_of_le_of_lt (f.val.monotone zj) (h j hj)
    exact ⟨(rank f z).1, by omega⟩
  rw [Set.ncard_Icc_nat] at sl
  have := (rank f y).1
  omega

/-- For a finite list of labels, repetitions give integer weights.
Count every occurrence preceding y and regroup by prefix size. -/
theorem rearrange (y : P) (a : ι → P) (S : Finset ι) (d : ℕ → ℕ)
    (cost : ∀ j ∈ Finset.range S.card, ∀ T : Finset ι, T ⊆ S →
      j < T.card → d j ≤ (need a T).ncard) :
    (∑ z ∈ S, (Lead (a z) y).ncard) ≤
      ∑ j ∈ Finset.range S.card, (late y (d j)).ncard := by
  classical
  let F := (Set.univ : Set (Word P)).toFinite.toFinset
  have mem (f : Word P) : f ∈ F := by simp [F]
  have count (p : Word P → Prop) [DecidablePred p] :
      {f | p f}.ncard = ∑ f ∈ F, if p f then 1 else 0 := by
    have e : {f | p f} = (↑(F.filter p) : Set (Word P)) := by
      ext f
      simp [mem]
    rw [e,Set.ncard_coe_finset,Finset.card_filter]
  unfold Lead late
  simp_rw [count]
  rw [Finset.sum_comm,Finset.sum_comm (s:=Finset.range S.card)]
  apply Finset.sum_le_sum
  intro f _
  let T := S.filter (fun i => f.val (a i) < f.val y)
  rw [← Finset.card_filter,← Finset.card_filter]
  change T.card ≤ _
  have hsub := show T ⊆ S from Finset.filter_subset _ _
  have hle := Finset.card_le_card hsub
  have got := beforeRank f y a T (fun i hi => (Finset.mem_filter.mp hi).2)
  have incl : Finset.range T.card ⊆
      (Finset.range S.card).filter (fun j => d j < f.val y) := by
    intro j hj
    have h := Finset.mem_range.mp hj
    have z := Finset.mem_range.mpr (h.trans_le hle)
    exact Finset.mem_filter.mpr ⟨z,(cost j z T hsub h).trans_lt got⟩
  simpa only [Finset.card_range] using Finset.card_le_card incl

/-- If all selected labels beat a minimum with probability above two
thirds, the average number of predecessors needed per threshold
is strictly less than a third of that minimum's latest rank. -/
theorem joint (hy : ∀ a, ¬a < y) (a : ι → P) (S : Finset ι)
    (nonempty : S.Nonempty) (d : ℕ → ℕ)
    (bound : ∀ j ∈ Finset.range S.card, d j ≤ L y)
    (cost : ∀ j ∈ Finset.range S.card, ∀ T : Finset ι, T ⊆ S →
      j < T.card → d j ≤ (need a T).ncard)
    (win : ∀ i ∈ S, 2*Nat.card (Word P) < 3*(Lead (a i) y).ncard) :
    3*(∑ j ∈ Finset.range S.card, d j) < S.card * L y := by
  have pos : 0 < L y := by
    obtain ⟨i,hi⟩ := nonempty
    have b := win i hi
    obtain ⟨f,_⟩ := (Set.ncard_pos (Set.toFinite _)).mp
      (show 0 < (Lead (a i) y).ncard by omega)
    exact (rank f y).1.trans (rankLe f y)
  have total := Finset.sum_lt_sum_of_nonempty nonempty win
  rw [Finset.sum_const,Nat.nsmul_eq_mul,← Finset.mul_sum] at total
  have low := total.trans_le (Nat.mul_le_mul_left _ (rearrange y a S d cost))
  have top := Finset.sum_le_sum (s:=Finset.range S.card)
    (fun j hj => tailCap hy (d j) (bound j hj))
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,Finset.sum_const,
    Nat.nsmul_eq_mul,Finset.card_range] at top
  have v := Nat.mul_lt_mul_of_pos_left low pos
  rw [Nat.mul_left_comm (L y) 3, Nat.mul_left_comm (L y) S.card,
    Nat.mul_left_comm (L y) 2,← Nat.mul_assoc S.card 2, Nat.mul_comm S.card 2,
    Nat.mul_assoc] at v
  apply Nat.lt_of_mul_lt_mul_right (a:=Nat.card (Word P))
  rw [Nat.mul_assoc 3,Nat.mul_assoc S.card]
  omega

def JointTest (P : Type) [PartialOrder P] (R : P → P → Prop) :=
  (∀ y, (∀ z, ¬z < y) →
        let L := Nat.card P - (Set.Ioi y).ncard
        ∀ (S : Finset ℕ) (a : ℕ → P) (d : ℕ → ℕ), S.Nonempty →
        (∀ i ∈ S, R (a i) y) →
        (∀ j ∈ Finset.range S.card, d j ≤ L ∧ ∀ T : Finset ℕ, T ⊆ S → j < T.card →
          d j ≤ {z | ∃ i ∈ T, z ≤ a i}.ncard) →
        3*(∑ j ∈ Finset.range S.card, d j) < S.card*L)

theorem jointTestOfFull (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P)) :
    JointTest P (fun x y => 2*F.ncard < 3*{f ∈ F | f x < f y}.ncard) := by
  have eq : F = Subtype.val '' (Set.univ : Set (Word P)) := by
    ext f
    exact ⟨fun hf => ⟨⟨f,(full _).mp hf⟩,trivial,rfl⟩,by
      rintro ⟨g,_,rfl⟩
      exact (full _).mpr g.property⟩
  have card : F.ncard = Nat.card (Word P) := by
    rw [eq,Set.ncard_image_of_injective _ Subtype.val_injective,Set.ncard_univ]
  intro y hy
  dsimp only
  intro S a d so win cost
  apply joint hy a S so d (fun j hj => (cost j hj).1) (fun j hj => (cost j hj).2)
  intro i hi
  have h := win i hi
  rwa [card,lead_eq (a i) y F full] at h

theorem jointTestOfDual (F : Set (P →o ℕ))
    (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P)) :
    JointTest Pᵒᵈ (fun x y => 2*F.ncard < 3*{f ∈ F |
      f (OrderDual.ofDual y) < f (OrderDual.ofDual x)}.ncard) := by
  let G := {g : Pᵒᵈ →o ℕ | Set.range g = Set.Icc 1 (Nat.card Pᵒᵈ)}
  have eq : (fun x y : Pᵒᵈ => 2*F.ncard < 3*{f ∈ F |
      f (OrderDual.ofDual y) < f (OrderDual.ofDual x)}.ncard) =
      (fun x y => 2*G.ncard < 3*{f ∈ G | f x < f y}.ncard) := by
    funext x y
    rw [flip_count F full,flippedTotal F full]
    rfl
  rw [eq]
  exact jointTestOfFull G (fun _ => Iff.rfl)
end MarkedExtension

namespace MarkedExtension
variable {P : Type} [PartialOrder P] [Finite P]

def Balanced (F : Set (P →o ℕ)) (x y : P) :=
  ({f ∈ F | f x < f y}.ncard / F.ncard : ℚ) ∈ Set.Icc (1/3) (2/3)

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

theorem pairSum (z w : P) (ne : z ≠ w) :
    (Lead z w).ncard + (Lead w z).ncard = Nat.card (Word P) := by
  have d : Disjoint (Lead z w) (Lead w z) :=
    Set.disjoint_left.mpr fun f h g => (not_lt_of_ge (le_of_lt (show f.val z < f.val w from h))) g
  have eq : Lead z w ∪ Lead w z = Set.univ := by
    ext f
    exact iff_of_true (lt_or_gt_of_ne (show f.val z ≠ f.val w from fun e => ne (inj f e))) trivial
  rw [← Set.ncard_union_eq d,eq,Set.ncard_univ]

omit [Finite P] in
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

theorem twiceSum (k : ℕ) :
    2*(∑ j ∈ Finset.range k, (j+1)) = k*(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,Nat.mul_add,ih,Nat.mul_succ (k+1) (k+1),Nat.succ_mul k (k+1)]
    omega

omit [PartialOrder P] [Finite P] in
/-- Among a finite set totally oriented by strict two-thirds preferences,
one label comes after all others. Completeness is needed only in M. -/
theorem latest (M : Finset P) (R : P → P → Prop) (ne : M.Nonempty)
    (all : ∀ a ∈ M, ∀ b ∈ M, a ≠ b → R a b ∨ R b a)
    (cycle : ∀ a b c, R a b → R b c → ¬R c a) :
    ∃ y ∈ M, ∀ z ∈ M, z ≠ y → R z y := by
  classical
  induction M using Finset.induction_on with
  | empty => simp at ne
  | @insert a M ha ih =>
    by_cases nz : M.Nonempty
    · obtain ⟨y,hy,last⟩ := ih nz (fun x hx z hz =>
        all x (Finset.mem_insert_of_mem hx) z (Finset.mem_insert_of_mem hz))
      rcases all a (Finset.mem_insert_self _ _) y (Finset.mem_insert_of_mem hy)
        (fun h => ha (h.symm ▸ hy)) with ay|ya
      · refine ⟨y,Finset.mem_insert_of_mem hy,?_⟩
        intro z hz zy
        rcases Finset.mem_insert.mp hz with rfl|h
        · exact ay
        · exact last z h zy
      · refine ⟨a,Finset.mem_insert_self _ _,?_⟩
        intro z hz za
        rcases (all z hz a (Finset.mem_insert_self _ _) za) with h|h
        · exact h
        by_cases e : z=y
        · exact e.symm ▸ ya
        have hz' := (Finset.mem_insert.mp hz).resolve_left za
        exact (cycle _ _ _ (last z hz' e) ya h).elim
    · have em := Finset.not_nonempty_iff_eq_empty.mp nz
      subst M
      exact ⟨a,by simp,by simp⟩

/-- A simple sufficient condition with no bound on height or cardinality.
Take at least two minimal elements. If each is due by three halves the
size of the selected set, a balanced pair exists inside this set. -/
theorem amongMinima (M : Finset P) (size : 2 ≤ M.card)
    (minima : ∀ y ∈ M, ∀ z, ¬z < y)
    (due : ∀ y ∈ M, 2*L y ≤ 3*M.card)
    (F : Set (P →o ℕ)) (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P)) :
    ∃ x ∈ M, ∃ y ∈ M, x ≠ y ∧ Balanced F x y := by
  classical
  by_contra no
  have eq : F = Subtype.val '' (Set.univ : Set (Word P)) := by
    ext f
    exact ⟨fun hf => ⟨⟨f,(full _).mp hf⟩,trivial,rfl⟩,by
      rintro ⟨g,_,rfl⟩
      exact (full _).mpr g.property⟩
  have fin : F.Finite := eq.symm ▸ (Set.toFinite _).image _
  have card : F.ncard = Nat.card (Word P) := by
    rw [eq,Set.ncard_image_of_injective _ Subtype.val_injective,Set.ncard_univ]
  let R := fun x y : P => 2*F.ncard < 3*{f ∈ F | f x < f y}.ncard
  have all : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → R x y ∨ R y x := by
    intro x hx y hy xy
    by_contra! h
    apply no
    dsimp only [R] at h
    rw [lead_eq x y F full,lead_eq y x F full, card] at h
    have s := pairSum x y xy
    exact ⟨x,hx,y,hy,xy,fraction xy (by omega) (by omega) F full⟩
  obtain ⟨y,hy,last⟩ := latest M R (Finset.card_pos.mp (by omega)) all
    (fun a b c h k => not_lt_of_ge (noStrongTriangle a b c F fin h k))
  let S := M.erase y
  have ns : S.card + 1 = M.card := Finset.card_erase_add_one hy
  have cap : M.card ≤ L y := by
    have sub : (M : Set P) ⊆ (Set.Ioi y)ᶜ := fun z hz => minima z hz y
    have a := Set.ncard_mono sub
    rw [Set.ncard_coe_finset] at a
    have t := Set.ncard_add_ncard_compl (Set.Ioi y)
    unfold L
    omega
  have win (z) (hz : z ∈ S) : 2*Nat.card (Word P) < 3*(Lead z y).ncard := by
    obtain ⟨zy,h⟩ := Finset.mem_erase.mp hz
    have w := last z h zy
    dsimp only [R] at w
    rwa [lead_eq z y F full,card] at w
  have h := joint (minima y hy) id S (Finset.card_pos.mp (by omega))
    (fun j => j+1) (fun j hj => (Finset.mem_range.mp hj).trans (by omega))
    (by
      intro j hj T _ lt
      have sub : (T : Set P) ⊆ need id T := fun z hz => ⟨z,hz,le_rfl⟩
      have a := Set.ncard_mono sub
      rw [Set.ncard_coe_finset] at a
      exact Nat.le_trans lt a) win
  have b := Nat.mul_lt_mul_of_pos_left h (by decide : 0 < 2)
  rw [Nat.mul_left_comm 2 3, twiceSum, ns,Nat.mul_left_comm 2 S.card,
    Nat.mul_left_comm 3 S.card] at b
  exact (Nat.not_lt_of_ge (due y hy)) (Nat.lt_of_mul_lt_mul_left b)
end MarkedExtension

theorem OMA.solution : OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H2_R1_H2_R1.H1 := by
  intro P instF instP F full
  refine ⟨?_,MarkedExtension.jointTestOfFull F full,MarkedExtension.jointTestOfDual F full⟩
  intro x y hxy hyx r s hr hs
  exact ⟨MarkedExtension.clipped x y hxy hyx r hr F full,
    MarkedExtension.dual_odds x y hxy hyx s hs F full⟩
