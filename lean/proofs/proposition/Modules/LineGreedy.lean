import LineCore

section
open scoped Classical

namespace LineRatio.Greedy
variable {q d : ℕ}

def line (x : GKWPoint q d) (i : Fin d) :=
  {y : GKWPoint q d | ∀ j, j ≠ i → y j = x j}

theorem line_self (x : GKWPoint q d) (i : Fin d) : x ∈ line x i :=
  fun _ _ => rfl

theorem line_cube (x : GKWPoint q d) (i : Fin d) : gkwCube (line x i) 1 :=
  ⟨{i}, x, by simp, by simp [line]⟩

theorem line_eq {x y : GKWPoint q d} {i : Fin d} (h : y ∈ line x i) :
    line x i = line y i := by
  ext z
  exact ⟨fun hz j hj => (hz j hj).trans (h j hj).symm,
    fun hz j hj => (hz j hj).trans (h j hj)⟩

theorem line_size (x : GKWPoint q d) (i : Fin d) : (line x i).ncard = q := by
  let f : Fin q → GKWPoint q d := fun a => Function.update x i a
  have hi : Function.Injective f := by
    intro a b h
    simpa [f] using congrFun h i
  have he : line x i = Set.range f := by
    ext y
    constructor
    · intro hy
      refine ⟨y i, ?_⟩
      funext j
      by_cases hj : j = i
      · simp [f, hj]
      · simp [f, hj, hy j hj]
    · rintro ⟨a, rfl⟩ j hj
      simp [f, hj]
  rw [he, Set.ncard_range_of_injective hi]
  simp

def pool (q d : ℕ) :=
  Set.range (fun a : GKWPoint q d × Fin d => line a.1 a.2)

def avail (S : Set (GKWPoint q d)) :=
  {B ∈ pool q d | Disjoint B S}

theorem pool_lb (hq : 3 ≤ q) : q^d * d ≤ (pool q d).ncard * q := by
  let f : GKWPoint q d × Fin d → Set (GKWPoint q d) × Fin q :=
    fun a => (line a.1 a.2, a.1 a.2)
  have hi : Function.Injective f := by
    rintro ⟨x,i⟩ ⟨y,j⟩ he
    have hl : line x i = line y j := congrArg Prod.fst he
    have hv : x i = y j := congrArg Prod.snd he
    have hx := line_self x i
    rw [hl] at hx
    have hij : i = j := by
      by_contra h
      have ha (a : Fin q) : a = y i := by
        have ha : Function.update x i a ∈ line x i := by
          intro k hk
          simp [hk]
        rw [hl] at ha
        simpa using ha i h
      have bad := (ha ⟨0, by omega⟩).trans (ha ⟨1, by omega⟩).symm
      exact Nat.zero_ne_one (congrArg Fin.val bad)
    subst j
    refine Prod.ext ?_ rfl
    funext k
    by_cases hk : k = i
    · subst k
      exact hv
    · exact hx k hk
  have hs : Set.range f ⊆ pool q d ×ˢ (Set.univ : Set (Fin q)) := by
    rintro _ ⟨a, rfl⟩
    exact ⟨⟨a, rfl⟩, Set.mem_univ _⟩
  have hc := Set.ncard_le_ncard hs
  rw [Set.ncard_range_of_injective hi, Set.ncard_prod] at hc
  simpa [GKWPoint, Nat.card_eq_fintype_card] using hc

theorem avail_lb (hq : 3 ≤ q) {k : ℕ} (hk : 2*q^2*(k+1) ≤ q^d)
    (S : Set (GKWPoint q d)) (hs : S.ncard = q*k) :
    d*(k+1) ≤ (avail S).ncard := by
  let g : GKWPoint q d × Fin d → Set (GKWPoint q d) := fun a => line a.1 a.2
  let bad := g '' (S ×ˢ (Set.univ : Set (Fin d)))
  have hbad : bad.ncard ≤ q*k*d := by
    apply (Set.ncard_image_le (f := g) (s := S ×ˢ (Set.univ : Set (Fin d)))).trans
    simp [Set.ncard_prod, hs]
  have hs' : pool q d ⊆ avail S ∪ bad := by
    rintro _ ⟨⟨x, i⟩, rfl⟩
    by_cases h : Disjoint (line x i) S
    · exact Or.inl ⟨⟨(x, i), rfl⟩, h⟩
    · rw [Set.not_disjoint_iff] at h
      obtain ⟨y, hy, hys⟩ := h
      exact Or.inr ⟨(y,i), ⟨hys, Set.mem_univ _⟩, (line_eq hy).symm⟩
  have hp := (Set.ncard_le_ncard hs').trans (Set.ncard_union_le _ _)
  have hh := (pool_lb (d := d) hq).trans
    (Nat.mul_le_mul_right q (hp.trans (Nat.add_le_add (Nat.le_refl _) hbad)))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < q by omega)
  have hq' : q ≤ q^2 := by nlinarith
  have ht := Nat.mul_le_mul_right (d*(k+1)) hq'
  nlinarith only [ht, Nat.mul_le_mul_right d hk, hh, Nat.zero_le (q^2*d)]

end LineRatio.Greedy
end

section
open scoped Classical

namespace LineRatio.Greedy
variable {q d k : ℕ}

noncomputable def layer (q d k : ℕ) : Finset (Set (Set (GKWPoint q d))) :=
  Finset.univ.filter (fun P => P ∈ gkwPartitions q d {1} (⋃₀ P) ∧
    P.ncard = k ∧ (⋃₀ P).ncard = q*k)

theorem mem_layer {P : Set (Set (GKWPoint q d))} :
    P ∈ layer q d k ↔ P ∈ gkwPartitions q d {1} (⋃₀ P) ∧
      P.ncard = k ∧ (⋃₀ P).ncard = q*k := by
  simp [layer]

theorem fresh {P : Set (Set (GKWPoint q d))} {B : Set (GKWPoint q d)}
    (hb : B ∈ avail (⋃₀ P)) : B ∉ P := by
  rcases hb with ⟨⟨⟨x,i⟩, rfl⟩,hd⟩
  intro h
  exact Set.disjoint_left.mp hd (line_self x i) (Set.mem_sUnion.mpr ⟨_, h, line_self x i⟩)

theorem add_line {P : Set (Set (GKWPoint q d))} (hp : P ∈ layer q d k)
    {B : Set (GKWPoint q d)} (hb : B ∈ avail (⋃₀ P)) : insert B P ∈ layer q d (k+1) := by
  obtain ⟨⟨hc,hd,_⟩, hn, hs⟩ := mem_layer.mp hp
  have hnot := fresh hb
  rcases hb with ⟨⟨⟨x,i⟩, rfl⟩,hb⟩
  refine mem_layer.mpr ⟨⟨?_, ?_, rfl⟩, ?_, ?_⟩
  · rintro B (rfl | h)
    · exact ⟨1, rfl, line_cube x i⟩
    · exact hc B h
  · exact (Set.pairwise_insert_of_symm_of_notMem (r := Disjoint) hnot).mpr
      ⟨hd, fun B h => hb.mono_right (Set.subset_sUnion_of_mem h)⟩
  · rw [Set.ncard_insert_of_notMem hnot, hn]
  · rw [Set.sUnion_insert, Set.ncard_union_eq hb, line_size, hs]
    ring

def extendsOne (P Q : Set (Set (GKWPoint q d))) :=
  ∃ B ∈ Q, P = Q \ {B}

theorem layer_step (hq : 3 ≤ q) (hk : 2*q^2*(k+1) ≤ q^d) :
    (layer q d k).card * d ≤ (layer q d (k+1)).card := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
  rw [mul_assoc]
  apply Finset.card_mul_le_card_mul extendsOne
  · intro P hp
    apply (avail_lb hq hk (⋃₀ P) (mem_layer.mp hp).2.2).trans
    rw [← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard_of_injOn (fun B => insert B P)
    · intro B hb
      apply (Finset.mem_bipartiteAbove extendsOne).mpr
      refine ⟨add_line hp hb, B, Set.mem_insert _ _, ?_⟩
      have hnot := fresh hb
      ext C
      simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      grind
    · intro B hb C _ he
      change insert B P = insert C P at he
      have hi : B ∈ insert C P := by rw [← he]; exact Set.mem_insert _ _
      exact (Set.mem_insert_iff.mp hi).resolve_right (fresh hb)
  · intro Q hQ
    rw [show k.succ = Q.ncard from (mem_layer.mp hQ).2.1.symm, ← Set.ncard_coe_finset]
    let f := fun B : Set (GKWPoint q d) => Q \ {B}
    apply le_trans _ (Set.ncard_image_le (s := Q) (f := f))
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    intro P hp
    obtain ⟨B, hb, he⟩ := ((Finset.mem_bipartiteBelow extendsOne).mp hp).2
    exact ⟨B, hb, he.symm⟩

theorem layer_lb (hq : 3 ≤ q) (hk : 2*q^2*k ≤ q^d) :
    d^k ≤ (layer q d k).card := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact Finset.card_pos.mpr ⟨∅, mem_layer.mpr (by simp [gkwPartitions])⟩
  | succ k ih =>
    rw [pow_succ]
    exact (Nat.mul_le_mul_right d (ih ((Nat.mul_le_mul_left _ (Nat.le_succ k)).trans hk))).trans
      (layer_step hq hk)

end LineRatio.Greedy
end

section
open scoped Classical

namespace LineRatio

private theorem layer_bound {q d k : ℕ}
    (h : ∀ S : Set (GKWPoint q d), Z q d S ≤ W q d ^ S.ncard) :
    ((Greedy.layer q d k).card : ℝ) ≤ (2 : ℝ)^(q^d) * W q d ^ (q*k) := by
  let f (S : Set (GKWPoint q d)) :=
    if S.ncard = q*k then gkwPartitions q d {1} S else ∅
  have hsub : (Greedy.layer q d k : Set (Set (Set (GKWPoint q d)))) ⊆ ⋃ S, f S := by
    intro P hp
    obtain ⟨hc, _, hn⟩ := Greedy.mem_layer.mp hp
    refine Set.mem_iUnion.mpr ⟨⋃₀ P, ?_⟩
    simpa [f, hn] using hc
  have hle := (Set.ncard_le_ncard hsub).trans (Set.ncard_iUnion_le_of_fintype f)
  rw [Set.ncard_coe_finset] at hle
  have hw : 0 ≤ W q d := by unfold W Z; positivity
  calc
    _ ≤ ∑ S, ((f S).ncard : ℝ) := by exact_mod_cast hle
    _ ≤ ∑ _S : Set (GKWPoint q d), W q d ^ (q*k) := by
      apply Finset.sum_le_sum
      intro S _
      by_cases he : S.ncard = q*k
      · simpa [f, he, Z] using h S
      · simp only [f, ite_eq_right he, Set.ncard_empty, Nat.cast_zero]
        exact pow_nonneg hw _
    _ = _ := by simp [Fintype.card_set, GKWPoint]

theorem growth {q d : ℕ} (hq : 3 ≤ q) (_hd : 0 < d) (hd2 : 4*q^2 ≤ q^d)
    (h : ∀ S : Set (GKWPoint q d), Z q d S ≤ W q d ^ S.ncard) :
    (d : ℝ) ≤ (2 : ℝ)^(4*q^2) * W q d ^ q := by
  let k := q^d / (2*q^2)
  have hpos : 0 < 2*q^2 := by positivity
  have hk : 2*q^2*k ≤ q^d := Nat.mul_div_le _ _
  have hlt : q^d < (k+1)*(2*q^2) := by
    rw [← Nat.div_lt_iff_lt_mul hpos]
    exact Nat.lt_succ_self _
  have hk' : q^d ≤ 4*q^2*k := by nlinarith only [hlt, hd2]
  have hk0 : k ≠ 0 := by
    intro he
    rw [he, mul_zero] at hk'
    have hh : 0 < q^d := by positivity
    omega
  have hw : 0 ≤ W q d := by unfold W Z; positivity
  apply le_of_pow_le_pow_left₀ hk0 (by positivity)
  calc
    _ ≤ ((Greedy.layer q d k).card : ℝ) := by exact_mod_cast Greedy.layer_lb hq hk
    _ ≤ (2 : ℝ)^(q^d) * W q d ^ (q*k) := layer_bound h
    _ ≤ (2 : ℝ)^(4*q^2*k) * W q d ^ (q*k) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk') (pow_nonneg hw _)
    _ = _ := by rw [mul_pow, pow_mul, pow_mul (W q d)]

end LineRatio
end
