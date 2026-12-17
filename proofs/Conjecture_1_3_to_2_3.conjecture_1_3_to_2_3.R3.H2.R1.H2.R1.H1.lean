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

/- Deleting the two minima leaves a common exterior order. The
earlier deadline has s legal slots and the other has r > s.
The rectangular sum identity below supplies both orders of insertion.
Our argument extends the two-minimum calculation in Lemma B.4.1 of
Heilman and GPT Astra 6.3, The 1/3–2/3 conjecture by early prefixes
and conditional insertion, hexagon:2612.02085v2, to arbitrary ideal
size. All results here are proved from the permitted ancestor import.
The public bound for one predecessor gives the unit mean threshold.
The structural test is applied in the poset and in its dual. -/
namespace MarkedExtension.Slots

def push (i x : ℕ) : ℕ := if i ≤ x then x + 1 else x
def pull (i x : ℕ) : ℕ := if i < x then x - 1 else x

theorem push_ne (i x : ℕ) : push i x ≠ i := by unfold push; split <;> omega
theorem pull_push (i x : ℕ) : pull i (push i x) = x := by
  unfold pull push; split_ifs <;> omega
theorem push_pull {i x : ℕ} (ne : x ≠ i) : push i (pull i x) = x := by
  unfold pull push; split_ifs <;> omega
theorem push_lt {x y : ℕ} (i : ℕ) : push i x < push i y ↔ x < y := by
  unfold push; split_ifs <;> omega
theorem push_inj (i : ℕ) : Function.Injective (push i) :=
  Function.LeftInverse.injective (pull_push i)
theorem pull_lt {i x y : ℕ} (hx : x ≠ i) (hy : y ≠ i) :
    pull i x < pull i y ↔ x < y := by
  rw [← push_lt i, push_pull hx, push_pull hy]
theorem pull_bounds {n i x : ℕ} (hi : 1 ≤ i ∧ i ≤ n) (hx : 1 ≤ x ∧ x ≤ n)
    (ne : x ≠ i) : 1 ≤ pull i x ∧ pull i x + 1 ≤ n := by
  unfold pull; split <;> omega
theorem cross {i x : ℕ} : i < push i x ↔ i ≤ x := by
  unfold push; split <;> omega
theorem pull_swap {i j x : ℕ} (_ne : i ≠ j) (_a : x ≠ i) (_b : x ≠ j) :
    pull (pull j i) (pull j x) = pull (pull i j) (pull i x) := by
  unfold pull; split_ifs <;> omega

variable {P : Type} [PartialOrder P] [Finite P] {b c : P}
def outside (b c z : P) := z ≠ b ∧ z ≠ c
noncomputable def tag (b c : P) (f : Word P) (z : P) : ℕ := by
  classical
  exact if outside b c z then pull (pull (f.val c) (f.val b)) (pull (f.val c) (f.val z)) else 0

theorem flip (ne : b ≠ c) (f : Word P) : tag b c f = tag c b f := by
  funext z
  by_cases h : outside b c z
  · have h' : outside c b z := ⟨h.2,h.1⟩
    simp only [tag, if_pos h, if_pos h']
    exact pull_swap ((inj f).ne ne) ((inj f).ne h.1) ((inj f).ne h.2)
  · have h' : ¬ outside c b z := fun a => h ⟨a.2,a.1⟩
    simp only [tag, if_neg h, if_neg h']

structure Frame (b c : P) (e : P → ℕ) : Prop where
  large : 2 ≤ Nat.card P
  zero : ∀ x, ¬ outside b c x → e x = 0
  lim : ∀ x, outside b c x → 1 ≤ e x ∧ e x + 2 ≤ Nat.card P
  unique : ∀ x y, outside b c x → outside b c y → e x = e y → x = y
  mono : ∀ x y, outside b c x → outside b c y → x < y → e x < e y

theorem strictly (f : Word P) {a b : P} (h : a < b) : f.val a < f.val b :=
  lt_of_le_of_ne (f.val.monotone h.le) (fun k => h.ne (inj f k))

theorem frame (ne : b ≠ c) (f : Word P) : Frame b c (tag b c f) := by
  have bc := (inj f).ne ne
  have i := pull_bounds (rank f c) (rank f b) bc
  have aux (z : P) (hz : outside b c z) :
      pull (f.val c) (f.val z) ≠ pull (f.val c) (f.val b) := by
    intro eq
    apply (inj f).ne hz.1
    simpa only [push_pull ((inj f).ne hz.2), push_pull bc] using congrArg (push (f.val c)) eq
  refine ⟨by omega,fun x hx => by simp [tag,hx],?_,?_,?_⟩
  · intro z hz
    have h := pull_bounds (rank f c) (rank f z) ((inj f).ne hz.2)
    simp only [tag,if_pos hz]
    have t := pull_bounds (n:=Nat.card P - 1) (i:=pull (f.val c) (f.val b))
      (x:=pull (f.val c) (f.val z)) (by omega) (by omega) (aux z hz)
    omega
  · intro x y hx hy eq
    simp only [tag, if_pos hx, if_pos hy] at eq
    have t := congrArg (push (pull (f.val c) (f.val b))) eq
    rw [push_pull (aux x hx),push_pull (aux y hy)] at t
    apply inj f
    simpa only [push_pull ((inj f).ne hx.2),push_pull ((inj f).ne hy.2)] using
      congrArg (push (f.val c)) t
  · intro x y hx hy lt
    simp only [tag,if_pos hx,if_pos hy]
    rw [pull_lt (aux x hx) (aux y hy),pull_lt ((inj f).ne hx.2) ((inj f).ne hy.2)]
    exact strictly f lt

noncomputable def cap (e : P → ℕ) (x : P) : ℕ := by
  classical
  exact Nat.findGreatest (fun i => ∀ z, x < z → i ≤ e z) (Nat.card P - 1)

theorem cap_iff {e : P → ℕ} {x : P} {i : ℕ} :
    i ≤ cap e x ↔ i + 1 ≤ Nat.card P ∧ ∀ z, x < z → i ≤ e z := by
  classical
  unfold cap
  constructor
  · intro h
    have hl := h.trans (Nat.findGreatest_le _)
    have ht := Nat.findGreatest_spec (P:=fun i => ∀ z, x < z → i ≤ e z)
      (Nat.zero_le (Nat.card P - 1)) (fun z _ => Nat.zero_le _)
    by_cases pos : 0 < Nat.card P
    · exact ⟨by omega,fun z hz => h.trans (ht z hz)⟩
    · have : Nonempty P := ⟨x⟩
      exact (pos Nat.card_pos).elim
  · intro h
    exact Nat.le_findGreatest (by omega) h.2

omit [Finite P] in
theorem above_out (hc : ∀ z, ¬ z < c) {z : P} (h : b < z) : outside b c z :=
  ⟨h.ne',fun eq => hc b (eq ▸ h)⟩

theorem cap_pos {e : P → ℕ} (w : Frame b c e) (hc : ∀ z, ¬ z < c) :
    1 ≤ cap e b :=
  cap_iff.mpr ⟨w.large,fun z hz => (w.lim z (above_out hc hz)).1⟩


variable {e : P → ℕ} {i j : ℕ}
noncomputable def fill (b c : P) (e : P → ℕ) (i j : ℕ) (x : P) : ℕ := by
  classical
  exact if x = c then j else push j (if x = b then i else push i (e x))

omit [Finite P] [PartialOrder P] in
theorem fb (ne : b ≠ c) : fill b c e i j b = push j i := by simp [fill,ne]
omit [Finite P] [PartialOrder P] in
theorem fc : fill b c e i j c = j := by simp [fill]
omit [Finite P] [PartialOrder P] in
theorem fo {x : P} (hx : outside b c x) :
    fill b c e i j x = push j (push i (e x)) := by simp [fill,hx.1,hx.2]

theorem build (ne : b ≠ c) (hb : ∀ z, ¬z < b) (hc : ∀ z, ¬z < c)
    (w : Frame b c e) (le : cap e b ≤ cap e c)
    (hi : 1 ≤ i ∧ i ≤ cap e b) (hj : 1 ≤ j ∧ j ≤ cap e c + 1) :
    ∃ f : Word P, (∀ z, f.val z = fill b c e i j z) ∧ tag b c f = e := by
  classical
  have cb := cap_iff.mp (le_refl (cap e c))
  have ca := cap_iff.mp hi.2
  have lim (x : P) : fill b c e i j x ∈ Set.Icc 1 (Nat.card P) := by
    by_cases xc : x = c
    · rw [xc,fc]; exact ⟨hj.1,by omega⟩
    by_cases xb : x = b
    · rw [xb,fb ne]
      change 1 ≤ push j i ∧ push j i ≤ Nat.card P
      unfold push; split <;> omega
    have hx : outside b c x := ⟨xb,xc⟩
    have hw := w.lim x hx
    rw [fo hx]
    change 1 ≤ _ ∧ _ ≤ Nat.card P
    unfold push; split_ifs <;> omega
  have outC (x : P) (h : x ≠ c) : fill b c e i j x ≠ j := by
    simp only [fill,if_neg h]; exact push_ne _ _
  have outB (x : P) (h : outside b c x) : fill b c e i j x ≠ push j i := by
    rw [fo h]; exact (push_inj j).ne (push_ne _ _)
  have one : Function.Injective (fill b c e i j) := by
    intro x y he
    by_cases xc : x = c
    · rw [xc,fc] at he
      exact xc.trans (by_contra fun h => outC y (Ne.symm h) he.symm)
    have yc : y ≠ c := by intro t; rw [t,fc] at he; exact outC x xc he
    by_cases xb : x = b
    · rw [xb,fb ne] at he
      exact xb.trans (by_contra fun h => outB y ⟨Ne.symm h,yc⟩ he.symm)
    have hx : outside b c x := ⟨xb,xc⟩
    have yb : y ≠ b := by intro t; rw [t,fb ne] at he; exact outB x hx he
    rw [fo hx,fo (show outside b c y from ⟨yb,yc⟩)] at he
    exact w.unique x y hx ⟨yb,yc⟩ (push_inj i (push_inj j he))
  have mono : Monotone (fill b c e i j) := by
    intro x y h
    rcases h.eq_or_lt with he|lt
    · rw [he]
    have hy : outside b c y := ⟨fun hy => hb x (hy ▸ lt),fun hy => hc x (hy ▸ lt)⟩
    rw [fo hy]
    apply le_of_lt
    by_cases xc : x = c
    · rw [xc,fc,cross]
      rw [xc] at lt
      have v := cb.2 y lt
      rw [push,if_pos (hi.2.trans (le.trans v))]
      omega
    by_cases xb : x = b
    · rw [xb,fb ne,push_lt,cross]; exact ca.2 y (xb ▸ lt)
    rw [fo (show outside b c x from ⟨xb,xc⟩),push_lt,push_lt]
    exact w.mono x y ⟨xb,xc⟩ hy lt
  have ran : Set.range (fill b c e i j) = Set.Icc 1 (Nat.card P) := by
    apply Set.eq_of_subset_of_ncard_le (Set.range_subset_iff.mpr lim)
    rw [Set.ncard_range_of_injective one,Set.ncard_Icc_nat]
    omega
  let f : Word P := ⟨⟨_,mono⟩,ran⟩
  refine ⟨f,fun _ => rfl,?_⟩
  funext z
  by_cases hz : outside b c z
  · simp only [tag,if_pos hz]
    change pull (pull (fill b c e i j c) (fill b c e i j b))
      (pull (fill b c e i j c) (fill b c e i j z)) = e z
    rw [fc,fb ne,fo hz,pull_push,pull_push,pull_push]
  · simp only [tag,if_neg hz,w.zero z hz]

theorem recover (ne : b ≠ c) (hb : ∀ z, ¬z < b) (hc : ∀ z, ¬z < c)
    (f : Word P) (hf : tag b c f = e) :
    let l := pull (f.val c) (f.val b)
    (1 ≤ l ∧ l ≤ cap e b) ∧ (1 ≤ f.val c ∧ f.val c ≤ cap e c + 1) ∧
    (∀ z, f.val z = fill b c e l (f.val c) z) := by
  let l := pull (f.val c) (f.val b)
  have bc := (inj f).ne ne
  have p := pull_bounds (rank f c) (rank f b) bc
  have fillEq (z : P) : f.val z = fill b c e l (f.val c) z := by
    by_cases zc : z = c
    · rw [zc,fc]
    by_cases zb : z = b
    · rw [zb,fb ne]; exact (push_pull bc).symm
    have hz : outside b c z := ⟨zb,zc⟩
    have aux : pull (f.val c) (f.val z) ≠ l := by
      intro he
      apply (inj f).ne zb
      unfold l at he
      simpa only [push_pull ((inj f).ne zc), push_pull bc] using congrArg (push (f.val c)) he
    rw [fo hz,← hf]
    simp only [tag,if_pos hz]
    rw [push_pull aux,push_pull ((inj f).ne zc)]
  refine ⟨⟨p.1,cap_iff.mpr ⟨p.2,?_⟩⟩,⟨(rank f c).1,?_⟩,fillEq⟩
  · intro z hz
    have g := strictly f hz
    rw [fillEq b,fillEq z,fb ne,fo (above_out hc hz),push_lt,cross] at g
    exact g
  · have t : f.val c - 1 ≤ cap e c := by
      apply cap_iff.mpr
      refine ⟨by have := rank f c; omega,fun z hz => ?_⟩
      have g := strictly f hz
      have ho := above_out hb hz
      have u := fillEq z
      rw [fo (show outside b c z from ⟨ho.2,ho.1⟩)] at u
      rw [u,cross] at g
      unfold push at g; split at g <;> omega
    omega


noncomputable def words (P : Type) [PartialOrder P] [Finite P] :=
  (Set.univ : Set (Word P)).toFinite.toFinset

theorem inWords (f : Word P) : f ∈ words P := by simp [words]

/-- The number of unnormalized comparisons is the sum over this rectangle.
The row index is the position of b after removing c, the column is the final
position of c. Both are numbered from one. -/
theorem grid (ne : b ≠ c) (hb : ∀ z, ¬z < b) (hc : ∀ z, ¬z < c)
    (w : Frame b c e) (le : cap e b ≤ cap e c)
    (F : (P → ℕ) → ℕ) [DecidableEq (P → ℕ)] :
    (∑ f ∈ words P with tag b c f = e, F f.val) =
      ∑ u ∈ Finset.range (cap e b), ∑ v ∈ Finset.range (cap e c + 1),
        F (fill b c e (u+1) (v+1)) := by
  classical
  let T := Finset.range (cap e b) ×ˢ Finset.range (cap e c + 1)
  have mk (a : ℕ × ℕ) (ha : a ∈ T) :
      ∃ f : Word P, (∀ z, f.val z = fill b c e (a.1+1) (a.2+1) z) ∧ tag b c f = e := by
    obtain ⟨h,g⟩ := Finset.mem_product.mp ha
    exact build ne hb hc w le ⟨Nat.succ_pos _,Finset.mem_range.mp h⟩
      ⟨Nat.succ_pos _,Finset.mem_range.mp g⟩
  choose back inv tagback using mk
  let pick := fun f : Word P => (pull (f.val c) (f.val b) - 1, f.val c - 1)
  have get (f : Word P) (hf : tag b c f = e) :
      pick f ∈ T ∧ (∀ z, f.val z = fill b c e ((pick f).1+1) ((pick f).2+1) z) := by
    have h := recover ne hb hc f hf
    dsimp only [pick]
    rw [Nat.sub_add_cancel h.1.1,Nat.sub_add_cancel h.2.1.1]
    exact ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_range.mpr (by omega)⟩,h.2.2⟩
  let U : ℕ × ℕ → ℕ := fun a => F (fill b c e (a.1+1) (a.2+1))
  suffices h : (∑ f ∈ words P with tag b c f = e, F f.val) = ∑ a ∈ T, U a by
    rw [h,Finset.sum_product]
  refine Finset.sum_bij' (fun f _ => pick f) back ?_ ?_ ?_ ?_ ?_
  · exact fun f hf => (get f (Finset.mem_filter.mp hf).2).1
  · exact fun a ha => Finset.mem_filter.mpr ⟨inWords _,tagback a ha⟩
  · intro f hf
    apply Subtype.ext
    apply DFunLike.ext
    intro z
    exact (inv _ _ z).trans ((get f (Finset.mem_filter.mp hf).2).2 z).symm
  · intro a ha
    dsimp only [pick]
    rw [inv a ha c,inv a ha b,fc,fb ne,pull_push]
    simp
  · intro f hf
    exact congrArg F (funext (get f (Finset.mem_filter.mp hf).2).2)

def rect (s r : ℕ) (G : ℕ → ℕ → ℕ) :=
  ∑ u ∈ Finset.range s, ∑ v ∈ Finset.range r, G (u+1) (v+1)

/-- Lift two numerical inequalities, one per deadline order, to all extensions. -/
theorem lift (ne : b ≠ c) (hb : ∀ z, ¬z < b) (hc : ∀ z, ¬z < c)
    (F G : (P → ℕ) → ℕ)
    (first : ∀ e, Frame b c e → cap e b ≤ cap e c →
      rect (cap e b) (cap e c+1) (fun i j => F (fill b c e i j)) ≤
      rect (cap e b) (cap e c+1) (fun i j => G (fill b c e i j)))
    (second : ∀ e, Frame c b e → cap e c ≤ cap e b →
      rect (cap e c) (cap e b+1) (fun i j => F (fill c b e i j)) ≤
      rect (cap e c) (cap e b+1) (fun i j => G (fill c b e i j))) :
    (∑ f ∈ words P, F f.val) ≤ ∑ f ∈ words P, G f.val := by
  classical
  have into (f : Word P) (h : f ∈ words P) : tag b c f ∈ (words P).image (tag b c) :=
    Finset.mem_image_of_mem _ h
  rw [← Finset.sum_fiberwise_of_maps_to into (fun f : Word P => F f.val),
      ← Finset.sum_fiberwise_of_maps_to into (fun f : Word P => G f.val)]
  apply Finset.sum_le_sum
  intro e he
  obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp he
  rcases le_total (cap (tag b c f) b) (cap (tag b c f) c) with h|h
  · rw [grid ne hb hc (frame ne f) h F,grid ne hb hc (frame ne f) h G]
    exact first _ (frame ne f) h
  · have eq : tag b c = tag c b := funext (flip ne)
    rw [eq] at h ⊢
    rw [grid ne.symm hc hb (frame ne.symm f) h F,grid ne.symm hc hb (frame ne.symm f) h G]
    exact second _ (frame ne.symm f) h

end MarkedExtension.Slots

namespace MarkedExtension.Slots
variable {s r d : ℕ}

set_option maxHeartbeats 1600000 in
theorem leftPoly (hs : 1 ≤ s) (hd : 1 ≤ d) :
    2*(27*d+8)*s*r ≤ 4*s*(r*(r+1)) + 54*d*(min d s*r) + (27*d+9)*(s*(s+1)) := by
  rcases le_total d s with h|h
  · rw [min_eq_left h]
    zify at hs hd h ⊢
    have h0 : 0 ≤ 4*(3*(d:ℤ)+1)*s - (3*(d:ℤ))^2 := by
      nlinarith [mul_nonneg (show 0 ≤ (d:ℤ) by omega) (sub_nonneg.mpr h)]
    have p := mul_nonneg h0 (sq_nonneg ((s:ℤ)-3*d))
    apply le_of_mul_le_mul_left _ (show (0:ℤ) < 4*s by omega)
    linarith only [p,sq_nonneg (2*(s:ℤ)*(2*(r:ℤ)-9*d-3)-9*d*(s-3*d))]
  · rw [min_eq_right h]
    zify at hs hd ⊢
    have small : 16*(r:ℤ) ≤ 4*r*(r+1)+(27*(d:ℤ)+9) := by
      nlinarith [sq_nonneg ((r:ℤ)-2)]
    linarith only [mul_le_mul_of_nonneg_left small (show 0 ≤ (s:ℤ) by omega),
      show 0 ≤ (27*(d:ℤ)+9)*(s:ℤ)^2 by positivity]

set_option maxHeartbeats 1600000 in
theorem rightPoly (hs : 1 ≤ s) (sr : s < r) (hd : 1 ≤ d) (W : ℕ)
    (hW : (if d < r then s*d+1 else s*r) ≤ W) :
    2*(27*d+8)*s*r+(27*d+9)*(s*(s+1)) ≤
    4*(r+1)*(s*(s+1))+54*d*W+(27*d+9)*(2*s*r) := by
  split at hW
  · zify at hs hd sr hW ⊢
    have t : 0 ≤ 5*(s:ℤ)^4-14*s^3+89*s^2+108*s-108 := by
      linarith only [sq_nonneg (2*(s:ℤ)^2-4*s),hs,sq_nonneg (s:ℤ),
        show (0:ℤ) ≤ (s:ℤ)^4 by positivity, show (0:ℤ) ≤ (s:ℤ)^3 by positivity]
    have u : 27*(d:ℤ)*s*(s+1) ≤ (s:ℤ)*(s+1)*(4*s+1)+54*d*(s*d+1) := by
      apply le_of_mul_le_mul_left _ (show (0:ℤ) < 8*s by omega)
      linarith only [t,sq_nonneg (12*(s:ℤ)*d-3*(s*(s+1)-2))]
    have v : (s:ℤ)+1 ≤ r := by omega
    linarith only [u, mul_le_mul_of_nonneg_left hW (show (0:ℤ) ≤ d by omega),
      mul_le_mul_of_nonneg_left v (show (0:ℤ) ≤ (4*s+6)*(s:ℤ) by positivity)]
  · zify at hs hd sr hW ⊢
    have v : (s:ℤ)+1 ≤ r := by omega
    linarith only [mul_le_mul_of_nonneg_left hW (show (0:ℤ) ≤ d by omega),
      mul_le_mul_of_nonneg_left v (show (0:ℤ) ≤ (27*d+9)*(s:ℤ) by positivity),
      mul_le_mul_of_nonneg_right hd (show (0:ℤ) ≤ (s:ℤ)*r by positivity),
      show (0:ℤ) ≤ (s:ℤ)*r by positivity,show (0:ℤ) ≤ (r+1)*(s:ℤ)*(s+1) by positivity]
end MarkedExtension.Slots

namespace MarkedExtension.Slots

variable {s r d : ℕ}
theorem small (d r : ℕ) :
    (∑ v ∈ Finset.range r, if v+1 ≤ d then 1 else 0) = min d r := by
  have e : (Finset.range r).filter (fun v => v+1 ≤ d) = Finset.range (min d r) := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_range,lt_min_iff]
    omega
  rw [← Finset.card_filter,e,Finset.card_range]

theorem rect_le {F G : ℕ → ℕ → ℕ}
    (h : ∀ i j, 1 ≤ i → i ≤ s → 1 ≤ j → j ≤ r → F i j ≤ G i j) :
    rect s r F ≤ rect s r G := by
  refine Finset.sum_le_sum (fun u hu => Finset.sum_le_sum (fun v hv => ?_))
  exact h _ _ (Nat.succ_pos _) (Finset.mem_range.mp hu) (Nat.succ_pos _) (Finset.mem_range.mp hv)

theorem even (s r k : ℕ) : rect s r (fun _ _ => k) = k*s*r := by
  simp [rect,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm]

theorem add (s r : ℕ) (F G : ℕ → ℕ → ℕ) :
    rect s r (fun i j => F i j + G i j) = rect s r F + rect s r G := by
  simp only [rect,Finset.sum_add_distrib]

theorem scale (s r k : ℕ) (F : ℕ → ℕ → ℕ) :
    rect s r (fun i j => k * F i j) = k * rect s r F := by
  simp only [rect,Finset.mul_sum]

theorem secondRank (s r : ℕ) : 2 * rect s r (fun _ j => j) = s * (r * (r+1)) := by
  simp only [rect,Finset.sum_const,Finset.card_range,Nat.nsmul_eq_mul]
  rw [Nat.mul_left_comm,twiceSum]

theorem firstRank (s r : ℕ) : 2 * rect s r (fun i _ => i) = r * (s * (s+1)) := by
  simp only [rect,Finset.sum_const,Finset.card_range,Nat.nsmul_eq_mul,← Finset.mul_sum]
  rw [Nat.mul_left_comm,twiceSum]

theorem low (s r d : ℕ) :
    rect s r (fun i _ => if i ≤ d then 1 else 0) = min d s*r := by
  simp only [rect,Finset.sum_const,Finset.card_range,Nat.nsmul_eq_mul,← Finset.mul_sum]
  rw [small,mul_comm]

theorem below (sr : s < r) :
    2 * rect s r (fun i j => if j ≤ i then 1 else 0) = s*(s+1) := by
  suffices h : rect s r (fun i j => if j ≤ i then 1 else 0) =
      ∑ u ∈ Finset.range s, (u+1) by rw [h,twiceSum]
  apply Finset.sum_congr rfl
  intro u hu
  have l := Finset.mem_range.mp hu
  rw [small,min_eq_left (by omega)]

theorem shifted (sr : s < r) :
    2 * rect s r (fun i j => push j i) = (r+1)*(s*(s+1)) := by
  have h (i j : ℕ) : push j i = i+(if j ≤ i then 1 else 0) := by
    unfold push; split <;> simp
  simp_rw [h]
  rw [add,Nat.mul_add,firstRank,below sr,Nat.add_mul,one_mul]

theorem opposite (sr : s < r) :
    2 * rect s r (fun i j => if push j i < j then 1 else 0) + s*(s+1) = 2*s*r := by
  have h (i j : ℕ) : (if push j i < j then 1 else 0) + (if j ≤ i then 1 else 0) = 1 := by
    unfold push; split_ifs <;> omega
  rw [← below sr,← Nat.mul_add,← add]
  simp_rw [h,even]
  simp [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm]

theorem crossed (hs : 1 ≤ s) (hd : 1 ≤ d) :
    (if d < r then s*d+1 else s*r) ≤
    rect s r (fun i j => if j ≤ push i d then 1 else 0) := by
  simp only [rect,small]
  split
  next dr =>
    have h (u : ℕ) : d + (if u+1 ≤ 1 then 1 else 0) ≤ min (push (u+1) d) r := by
      unfold push; split_ifs <;> omega
    have t := Finset.sum_le_sum (s:=Finset.range s) (fun u _ => h u)
    rw [Finset.sum_add_distrib,small,min_eq_left hs,Finset.sum_const,Finset.card_range,
      Nat.nsmul_eq_mul] at t
    exact t
  next dr =>
    rw [← Finset.card_range s,← Nat.nsmul_eq_mul,← Finset.sum_const,Finset.card_range]
    apply Finset.sum_le_sum
    intro u _
    unfold push; split <;> omega

end MarkedExtension.Slots

namespace MarkedExtension.Slots
variable {P : Type} [PartialOrder P] [Finite P] {a b c : P} {e : P → ℕ} {d s r : ℕ}

omit [Finite P] in
theorem size_bound (w : Frame b c e) (ba : ¬b ≤ a) (ca : ¬c ≤ a) :
    (Set.Iic a).ncard ≤ e a := by
  have ho (x : P) (h : x ≤ a) : outside b c x :=
    ⟨fun hx => ba (hx ▸ h),fun hx => ca (hx ▸ h)⟩
  have bound : (Set.Iic a).ncard ≤ (Set.Icc 1 (e a)).ncard := by
    refine Set.ncard_le_ncard_of_injOn e ?_ ?_ (Set.finite_Icc _ _)
    · intro x hx
      refine ⟨(w.lim x (ho x hx)).1,?_⟩
      rcases (show x ≤ a from hx).eq_or_lt with eq|lt
      · rw [eq]
      · exact (w.mono _ _ (ho x hx) (ho a le_rfl) lt).le
    · intro x hx y hy eq
      exact w.unique _ _ (ho x hx) (ho y hy) eq
  rwa [Set.ncard_Icc_nat, Nat.add_sub_cancel] at bound

set_option maxHeartbeats 1600000 in
omit [PartialOrder P] [Finite P] in
theorem caseLeft (hs : 1 ≤ s) (sr : s < r) (hd : 1 ≤ d) (ne : b ≠ c)
    (ha : outside b c a) (cost : d ≤ e a) :
    rect s r (fun _ _ => 2*(27*d+8)) ≤
    rect s r (fun i j => 8*fill b c e i j c +
      54*d*(if fill b c e i j b < fill b c e i j a then 1 else 0) +
      (54*d+18)*(if fill b c e i j c < fill b c e i j b then 1 else 0)) := by
  simp only [fc,fb ne,fo ha,push_lt,cross]
  apply le_trans (b:=rect s r (fun i j => 8*j + 54*d*(if i ≤ d then 1 else 0) +
    (54*d+18)*(if j ≤ i then 1 else 0)))
  · rw [even,add,add,scale,scale,scale,low]
    have h := leftPoly (r:=r) hs hd
    have g := secondRank s r
    have t := congrArg (fun k => (27*d+9)*k) (below sr)
    linarith only [h,g,t]
  · apply rect_le
    intro i j _ _ _ _
    apply Nat.add_le_add_right
    apply Nat.add_le_add_left
    apply Nat.mul_le_mul_left
    split_ifs <;> omega

set_option maxHeartbeats 1600000 in
omit [PartialOrder P] [Finite P] in
theorem caseRight (hs : 1 ≤ s) (sr : s < r) (hd : 1 ≤ d) (ne : b ≠ c)
    (ha : outside c b a) (cost : d ≤ e a) :
    rect s r (fun _ _ => 2*(27*d+8)) ≤
    rect s r (fun i j => 8*fill c b e i j c +
      54*d*(if fill c b e i j b < fill c b e i j a then 1 else 0) +
      (54*d+18)*(if fill c b e i j c < fill c b e i j b then 1 else 0)) := by
  simp only [fc,fb ne.symm,fo ha,cross]
  apply le_trans (b:=rect s r (fun i j => 8*push j i +
    54*d*(if j ≤ push i d then 1 else 0) + (54*d+18)*(if push j i < j then 1 else 0)))
  · rw [even,add,add,scale,scale,scale]
    have h := rightPoly hs sr hd _ (crossed hs hd)
    have g := shifted sr
    have t := congrArg (fun k => (27*d+9)*k) (opposite sr)
    linarith only [h,g,t]
  · apply rect_le
    intro i j _ _ _ _
    apply Nat.add_le_add_right
    apply Nat.add_le_add_left
    apply Nat.mul_le_mul_left
    have ple : push i d ≤ push i (e a) := by unfold push; split_ifs <;> omega
    split_ifs <;> omega

noncomputable def mass (c : P) := ∑ f ∈ words P, f.val c

theorem countWords : (words P).card = Nat.card (Word P) := by
  rw [words, ← Set.ncard_eq_toFinset_card,Set.ncard_univ]

theorem countLead (a b : P) :
    (∑ f ∈ words P, if f.val a < f.val b then 1 else 0) = (Lead a b).ncard := by
  have eq : Lead a b = (↑((words P).filter fun f => f.val a < f.val b) : Set (Word P)) := by
    ext f
    simp [inWords,Lead]
  rw [eq,Set.ncard_coe_finset,Finset.card_filter]

/- Cross-multiplied lower bound. No bias or mean-rank assumptions are made. -/
set_option maxHeartbeats 1600000 in
theorem estimate (ne : b ≠ c) (hb : ∀ z, ¬z < b) (hc : ∀ z, ¬z < c)
    (ba : ¬b ≤ a) (ca : ¬c ≤ a) (hd : 1 ≤ d) (size : d ≤ (Set.Iic a).ncard) :
    (27*d+8)*Nat.card (Word P) ≤ 4*mass c +
      27*d*(Lead b a).ncard+(27*d+9)*(Lead c b).ncard := by
  have ha : outside b c a := ⟨fun h => ba h.ge,fun h => ca h.ge⟩
  have t := lift ne hb hc (fun _ => 2*(27*d+8))
    (fun f => 8*f c + 54*d*(if f b < f a then 1 else 0) +
      (54*d+18)*(if f c < f b then 1 else 0))
    (fun _ w le => caseLeft (cap_pos w hc) (Nat.lt_succ_of_le le) hd ne ha
      (size.trans (size_bound w ba ca)))
    (fun _ w le => caseRight (cap_pos w hb) (Nat.lt_succ_of_le le) hd ne ⟨ha.2,ha.1⟩
      (size.trans (size_bound w ca ba)))
  rw [Finset.sum_const,Nat.nsmul_eq_mul,countWords,Finset.sum_add_distrib,
    Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,
    countLead,countLead] at t
  unfold mass
  linarith only [t]

end MarkedExtension.Slots

namespace MarkedExtension.Slots
variable {P : Type} [PartialOrder P] [Finite P] {x y : P}

def level (y : P) (i : ℕ) := {f : Word P | f.val y = i+1}

theorem fewer (hy : ∀ z, ¬z < y) {i j : ℕ} (h : i ≤ j) :
    (level y j).ncard ≤ (level y i).ncard := by
  apply Set.ncard_le_ncard_of_injOn (advance P (i+1) (j+1)) _ (Equiv.injective _).injOn
  intro f hf
  have pos : f.val y = j+1 := hf
  obtain ⟨z,zy,hz⟩ := transport (i+1) ((j+1)-(i+1)) (Nat.succ_pos _) f y (by omega)
  have e := zy.eq_or_lt.resolve_right (hy z)
  subst z
  exact hz

/-- Every initial segment satisfies the inequality, so any nonincreasing
mixture of point weights satisfies it too. -/
theorem partialSums (A B w : ℕ → ℕ) (n : ℕ)
    (mono : ∀ {i j}, i ≤ j → w j ≤ w i)
    (h : ∀ k ≤ n, (∑ i ∈ Finset.range k, A i) ≤ ∑ i ∈ Finset.range k, B i) :
    (∑ i ∈ Finset.range n, w i*A i) ≤ ∑ i ∈ Finset.range n, w i*B i := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    have g := ih (fun j => w j - w n) (fun {_ _} l => Nat.sub_le_sub_right (mono l) _)
      (fun k hk => h k (Nat.le_succ_of_le hk))
    have eq (H : ℕ → ℕ) :
        (∑ i ∈ Finset.range (n+1), w i*H i) =
        (∑ i ∈ Finset.range n, (w i-w n)*H i) + w n * ∑ i ∈ Finset.range (n+1), H i := by
      rw [Finset.sum_range_succ,Finset.sum_range_succ (f:=H),Nat.mul_add,← Nat.add_assoc,
        Finset.mul_sum,← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Nat.add_mul,Nat.sub_add_cancel (mono (Finset.mem_range.mp hi).le)]
    rw [eq A,eq B]
    exact Nat.add_le_add g (Nat.mul_le_mul_left _ (h _ le_rfl))

theorem layers (y : P) (A : ℕ → ℕ) :
    (∑ f ∈ words P, A (f.val y)) =
      ∑ i ∈ Finset.range (L y), (level y i).ncard * A (i+1) := by
  have maps (f : Word P) (_ : f ∈ words P) : f.val y - 1 ∈ Finset.range (L y) :=
    Finset.mem_range.mpr (by have := rankLe f y; have := rank f y; omega)
  rw [← Finset.sum_fiberwise_of_maps_to (g:=fun f : Word P => f.val y - 1) maps
    (fun f => A (f.val y))]
  apply Finset.sum_congr rfl
  intro i _
  let T := (words P).filter (fun f => f.val y - 1 = i)
  have eq : level y i = (T : Set (Word P)) := by
    ext f
    simp only [level,Set.mem_ofPred_eq,T,Finset.mem_coe,Finset.mem_filter,inWords,true_and]
    have := rank f y
    omega
  rw [eq,Set.ncard_coe_finset,← Nat.nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro f hf
  have h : f.val y - 1 = i := (Finset.mem_filter.mp hf).2
  have := rank f y
  rw [show f.val y = i+1 by omega]

theorem transfer (hy : ∀ z, ¬z < y) (A B : ℕ → ℕ)
    (h : ∀ k ≤ L y, (∑ i ∈ Finset.range k, A (i+1)) ≤ ∑ i ∈ Finset.range k, B (i+1)) :
    (∑ f ∈ words P, A (f.val y)) ≤ ∑ f ∈ words P, B (f.val y) := by
  rw [layers y A,layers y B]
  exact partialSums (fun i => A (i+1)) (fun i => B (i+1)) (fun i => (level y i).ncard)
    (L y) (fewer hy) h

theorem meanCap (hy : ∀ z, ¬z < y) :
    2*mass y ≤ (L y+1)*Nat.card (Word P) := by
  have t := transfer hy (fun i => 2*i) (fun _ => L y+1) (by
    intro k hk
    rw [← Finset.mul_sum,twiceSum,Finset.sum_const,Finset.card_range,Nat.nsmul_eq_mul]
    exact Nat.mul_le_mul_left _ (Nat.succ_le_succ hk))
  rw [← Finset.mul_sum,Finset.sum_const,countWords,Nat.nsmul_eq_mul,mul_comm (Nat.card _)] at t
  exact t

/-- The rank of a minimum exposed to a single competitor. -/
theorem exposure (hy : ∀ z, ¬z < y) (yx : ¬y ≤ x) (d : ℕ)
    (hd : d ≤ (Set.Iic x).ncard) :
    (6*d+1)*Nat.card (Word P) ≤ 2*mass y + 9*d*(Lead y x).ncard := by
  have t := transfer hy (fun _ => 6*d+1) (fun i => 2*i+9*d*(if i ≤ d then 1 else 0)) (by
    intro k _
    rw [Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_range,Finset.sum_add_distrib,
      ← Finset.mul_sum,← Finset.mul_sum,twiceSum,small]
    rcases le_total d k with h|h
    · rw [min_eq_left h]; zify; nlinarith [sq_nonneg ((k:ℤ)-3*d)]
    · rw [min_eq_right h]; nlinarith)
  rw [Finset.sum_const,Nat.nsmul_eq_mul,countWords,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.mul_sum,mul_comm (Nat.card _)] at t
  apply t.trans
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  rw [← countLead]
  apply Finset.sum_le_sum
  intro f _
  split
  next le =>
    have lt : f.val y < f.val x := by
      by_contra! ge
      have v : (Set.Iic x).ncard ≤ (Set.Icc 1 (f.val y - 1)).ncard := by
        apply Set.ncard_le_ncard_of_injOn f.val _ (inj f).injOn (Set.finite_Icc _ _)
        intro z hz
        have u := f.val.monotone (show z ≤ x from hz)
        have ne : f.val z ≠ f.val y := (inj f).ne (fun e => yx (e ▸ (show z ≤ x from hz)))
        exact ⟨(rank f z).1,by omega⟩
      rw [Set.ncard_Icc_nat] at v
      have := rank f y
      omega
    rw [if_pos lt]
  next => exact Nat.zero_le _

end MarkedExtension.Slots

namespace MarkedExtension.Slots
variable {P : Type} [PartialOrder P] [Finite P] {a b c : P} {d : ℕ}
def wins (a b : P) := 2*Nat.card (Word P) < 3*(Lead a b).ncard

theorem apart (h : wins a b) : ¬b ≤ a := by
  intro le
  have he : Lead a b = ∅ := Set.eq_empty_of_forall_notMem
    (fun f hf => not_lt_of_ge (f.val.monotone le) hf)
  simp [wins,he] at h

theorem close (h : wins a b) : 3*(Lead b a).ncard < Nat.card (Word P) := by
  have s := pairSum a b (fun he => apart h he.ge)
  unfold wins at h
  omega

theorem separate (h : wins a b) (g : wins b c) : ¬c ≤ a := by
  intro ca
  have sub : Lead a b ⊆ Lead c b := by
    intro f hf
    exact lt_of_le_of_lt (f.val.monotone ca) (show f.val a < f.val b from hf)
  have q := Set.ncard_mono sub
  have t := close g
  unfold wins at h
  omega

theorem chainMean (hb : ∀ z, ¬z < b) (hc : ∀ z, ¬z < c)
    (ab : wins a b) (bc : wins b c) (hd : 1 ≤ d) (size : d ≤ (Set.Iic a).ncard) :
    (9*d+5)*Nat.card (Word P) < 4*mass c := by
  have t := estimate (fun e => apart bc e.ge) hb hc (apart ab) (separate ab bc) hd size
  have x := Nat.mul_lt_mul_of_pos_left (close ab) (show 0 < 9*d by omega)
  have y := Nat.mul_lt_mul_of_pos_left (close bc) (show 0 < 9*d+3 by omega)
  linarith only [t,x,y]

theorem chainCap (hb : ∀ z, ¬z < b) (hc : ∀ z, ¬z < c)
    (ab : wins a b) (bc : wins b c) (hd : 1 ≤ d) (size : d ≤ (Set.Iic a).ncard) :
    9*d+3 < 2*L c := by
  have t := chainMean hb hc ab bc hd size
  have u := meanCap hc
  apply Nat.lt_of_mul_lt_mul_right (a:=Nat.card (Word P))
  linarith only [t,u]

theorem oneMean (hc : ∀ z, ¬z < c) (ac : wins a c) (hd : 1 ≤ d)
    (size : d ≤ (Set.Iic a).ncard) : (3*d+1)*Nat.card (Word P) < 2*mass c := by
  have t := exposure hc (apart ac) d size
  have h := Nat.mul_lt_mul_of_pos_left (close ac) (show 0 < 3*d by omega)
  linarith only [t,h]

def early (x : P) := 2*mass x ≤ 7*Nat.card (Word P)

theorem earlyOfCap (hc : ∀ z, ¬z < c) (h : L c ≤ 6) : early c := by
  apply (meanCap hc).trans
  exact Nat.mul_le_mul_right _ (by omega)

theorem onlyMinimum (hc : ∀ z, ¬z < c) (e : early c) (ac : wins a c) :
    ∀ z, ¬z < a := by
  intro z hz
  have p : ({z,a} : Set P) ⊆ Set.Iic a := by
    rintro u (rfl|h)
    · exact hz.le
    · exact (show u = a from h).le
  have r := Set.ncard_mono p
  rw [Set.ncard_pair hz.ne] at r
  have t := oneMean hc ac (d:=2) (by decide) r
  exact not_lt_of_ge e t

theorem alone (hb : ∀ z, ¬z < b) (hc : ∀ z, ¬z < c) (e : early c)
    (ab : wins a b) (bc : wins b c) : False := by
  have size := (Set.ncard_pos (Set.toFinite (Set.Iic a))).mpr
    (show (Set.Iic a).Nonempty from ⟨a,le_rfl⟩)
  have h := chainMean hb hc ab bc (d:=1) le_rfl size
  unfold early at e
  omega

variable {F : Set (P →o ℕ)}
theorem orient (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (ab : a ≠ b) (h : ¬Balanced F a b) : wins a b ∨ wins b a := by
  by_contra! d
  unfold wins at d
  have t := pairSum a b ab
  exact h (fraction ab (by omega) (by omega) F full)

/-- A balanced comparison within a fixed triple. Other points and their
ranks are unrestricted, including other minima. -/
theorem triple (ha : ∀ z, ¬z < a) (hb : ∀ z, ¬z < b) (hc : ∀ z, ¬z < c)
    (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) (ea : early a) (eb : early b) (ec : early c)
    (F : Set (P →o ℕ)) (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P)) :
    Balanced F a b ∨ Balanced F b c ∨ Balanced F c a := by
  by_contra! h
  rcases orient full ab h.1 with u|u
  · rcases orient full bc h.2.1 with v|v
    · exact alone hb hc ec u v
    rcases orient full ca h.2.2 with w|w
    · exact alone ha hb eb w u
    · exact alone hc hb eb w v
  · rcases orient full bc h.2.1 with v|v
    · rcases orient full ca h.2.2 with w|w
      · exact alone hc ha ea v w
      · exact alone ha hc ec u w
    · exact alone hb ha ea v u

theorem six (ha : ∀ z, ¬z < a) (hb : ∀ z, ¬z < b) (hc : ∀ z, ¬z < c)
    (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) (ea : L a ≤ 6) (eb : L b ≤ 6) (ec : L c ≤ 6)
    (F : Set (P →o ℕ)) (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P)) :
    Balanced F a b ∨ Balanced F b c ∨ Balanced F c a :=
  triple ha hb hc ab bc ca (earlyOfCap ha ea) (earlyOfCap hb eb) (earlyOfCap hc ec) F full

/-- A later minimum with mean rank at most 7/2 must be second in a
putative counterexample. This works even with more than two minima. -/
theorem second (hc : ∀ z, ¬z < c) (e : early c) (bc : wins b c)
    (F : Set (P →o ℕ)) (full : ∀ f, f ∈ F ↔ Set.range f = Set.Icc 1 (Nat.card P))
    (no : ∀ x y, ¬ Balanced F x y) (a : P) (ab : a ≠ b) (ac : a ≠ c) :
    wins c a := by
  rcases orient full ac (no a c) with h|h
  · rcases orient full ab (no a b) with g|g
    · exact (alone (onlyMinimum hc e bc) hc e g bc).elim
    · exact (alone (onlyMinimum hc e h) hc e g h).elim
  · exact h

end MarkedExtension.Slots

namespace MarkedExtension
variable {P : Type} [PartialOrder P] [Finite P]

def JointTest (P : Type) [PartialOrder P] (R : P → P → Prop) :=
  (∀ y, (∀ z, ¬z < y) →
        let L := Nat.card P - (Set.Ioi y).ncard
        (∀ a b, (∀ z, ¬z < b) → R a b → R b y → 9*(Set.Iic a).ncard+3 < 2*L) ∧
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
  refine ⟨?_,?_⟩
  · intro a b hb ab by'
    have pos := (Set.ncard_pos (Set.toFinite (Set.Iic a))).mpr
      (show (Set.Iic a).Nonempty from ⟨a,le_rfl⟩)
    rw [card,lead_eq a b F full] at ab
    rw [card,lead_eq b y F full] at by'
    exact Slots.chainCap hb hy (a:=a) ab by' pos le_rfl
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

theorem OMA.solution : OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R3_H2_R1_H2_R1.H1 := by
  intro P instF instP F full
  refine ⟨?_,MarkedExtension.jointTestOfFull F full,MarkedExtension.jointTestOfDual F full⟩
  intro x y hxy hyx r s hr hs
  exact ⟨MarkedExtension.clipped x y hxy hyx r hr F full,
    MarkedExtension.dual_odds x y hxy hyx s hs F full⟩
