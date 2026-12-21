import LineCore

section
open scoped Classical
noncomputable section
namespace LineRatio.H

variable {q d : ℕ}

abbrev Code (q d : ℕ) := GKWPoint q d → Option (Fin d)

def stripe (x : GKWPoint q d) (i : Fin d) : Set (GKWPoint q d) :=
  {y | ∀ k, k ≠ i → y k = x k}

lemma sameStripe {x y : GKWPoint q d} {i : Fin d} (h : y ∈ stripe x i) :
    stripe y i = stripe x i := by
  ext z
  constructor
  · exact fun hz k hk => (hz k hk).trans (h k hk)
  · exact fun hz k hk => (hz k hk).trans (h k hk).symm

lemma stripe_dir (hq : 3 ≤ q) {x : GKWPoint q d} {i j : Fin d}
    (h : stripe x i = stripe x j) : i = j := by
  have : Nontrivial (Fin q) := ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,by simp⟩⟩
  obtain ⟨a,ha⟩ := exists_ne (x i)
  have hu : Function.update x i a ∈ stripe x i :=
    fun k hk => Function.update_of_ne hk _ _
  rw [h] at hu
  by_contra hn
  exact ha (by simpa using hu i hn)

def Valid (S : Set (GKWPoint q d)) (f : Code q d) : Prop :=
  (∀ x, x ∈ S ↔ f x ≠ none) ∧
    ∀ x i, f x = some i → ∀ y ∈ stripe x i, f y = some i

abbrev Labels (S : Set (GKWPoint q d)) := {f : Code q d // Valid S f}

def blocks (f : Code q d) : Set (Set (GKWPoint q d)) :=
  {B | ∃ x i, f x = some i ∧ stripe x i = B}

lemma blocks_valid {S : Set (GKWPoint q d)} {f : Code q d} (h : Valid S f) :
    blocks f ∈ gkwPartitions q d {1} S := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x,i,_,rfl⟩
    exact ⟨1,rfl,{i},x,by simp,by ext; simp [stripe]⟩
  · rintro _ ⟨x,i,hx,rfl⟩ _ ⟨y,j,hy,rfl⟩ hne
    rw [Set.disjoint_left]
    intro z hz hz'
    have he := Option.some.inj ((h.2 x i hx z hz).symm.trans (h.2 y j hy z hz'))
    subst j
    exact hne ((sameStripe hz).symm.trans (sameStripe hz'))
  · ext x
    rw [Set.mem_sUnion, h.1]
    constructor
    · rintro ⟨_,⟨y,i,hy,rfl⟩,hx⟩
      rw [h.2 y i hy x hx]
      simp
    · intro hx
      cases he : f x with
      | none => exact (hx he).elim
      | some i => exact ⟨stripe x i,⟨x,i,he,rfl⟩,fun _ _ => rfl⟩

lemma label_iff {S : Set (GKWPoint q d)} {f : Code q d} (h : Valid S f)
    (x : GKWPoint q d) (i : Fin d) (hq : 3 ≤ q) :
    f x = some i ↔ stripe x i ∈ blocks f := by
  refine ⟨fun he => ⟨x,i,he,rfl⟩, ?_⟩
  rintro ⟨y,j,hj,he⟩
  have hx : x ∈ stripe y j := by rw [he]; exact fun _ _ => rfl
  have he' := stripe_dir hq ((sameStripe hx).trans he)
  subst j
  exact h.2 y i hj x hx

lemma blocks_surj {S : Set (GKWPoint q d)} (hq : 3 ≤ q)
    (P : Set (Set (GKWPoint q d))) (hP : P ∈ gkwPartitions q d {1} S) :
    ∃ f : Code q d, Valid S f ∧ blocks f = P := by
  have hs : ∀ B ∈ P, ∃ x i, stripe x i = B := by
    intro B hB
    obtain ⟨r,hr,J,x,hJ,rfl⟩ := hP.1 B hB
    change r = 1 at hr
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (hJ.trans hr)
    exact ⟨x,i,by ext; simp [stripe]⟩
  have pick (x : GKWPoint q d) : ∃ a : Option (Fin d), ∀ i,
      a = some i ↔ stripe x i ∈ P := by
    by_cases he : ∃ j, stripe x j ∈ P
    · obtain ⟨j,hj⟩ := he
      refine ⟨some j, fun i => ⟨fun h => (Option.some.inj h) ▸ hj, fun hi => ?_⟩⟩
      congr 1
      apply stripe_dir (x := x) hq
      by_contra hne
      exact Set.disjoint_left.mp (hP.2.1 hj hi hne)
        (show x ∈ stripe x j from fun _ _ => rfl) (fun _ _ => rfl)
    · exact ⟨none,fun i => by simp [show stripe x i ∉ P from fun h => he ⟨i,h⟩]⟩
  choose f hf using pick
  refine ⟨f, ⟨?_, ?_⟩, ?_⟩
  · intro x
    rw [← hP.2.2, Set.mem_sUnion]
    constructor
    · rintro ⟨B,hB,hx⟩
      obtain ⟨y,i,rfl⟩ := hs B hB
      rw [(hf x i).mpr (by rwa [sameStripe hx])]
      simp
    · intro hx
      cases he : f x with
      | none => exact (hx he).elim
      | some i => exact ⟨_,(hf x i).mp he, fun _ _ => rfl⟩
  · intro x i hi y hy
    exact (hf y i).mpr (by rw [sameStripe hy]; exact (hf x i).mp hi)
  · ext B
    constructor
    · rintro ⟨x,i,hi,rfl⟩
      exact (hf x i).mp hi
    · intro hB
      obtain ⟨x,i,rfl⟩ := hs B hB
      exact ⟨x,i,(hf x i).mpr hB,rfl⟩

theorem Z_labels (hq : 3 ≤ q) (S : Set (GKWPoint q d)) :
    Z q d S = (Fintype.card (Labels S) : ℝ) := by
  have hb : Set.BijOn blocks {f | Valid S f} (gkwPartitions q d {1} S) := by
    refine ⟨fun _ h => blocks_valid h, ?_, fun P hp => blocks_surj hq P hp⟩
    intro f hf g hg he
    funext x
    have e (i : Fin d) : f x = some i ↔ g x = some i := by
      rw [label_iff hf x i hq, label_iff hg x i hq, he]
    cases h : f x with
    | some i => exact ((e i).mp h).symm
    | none =>
      cases h' : g x with
      | none => rfl
      | some i => exact (show none = some i from h.symm.trans ((e i).mpr h'))
  unfold Z
  rw [← hb.ncard_eq]
  exact congrArg Nat.cast (Set.fintypeCard_eq_ncard {f | Valid S f}).symm

end LineRatio.H
end
end

section
open scoped Classical
open Function
noncomputable section
namespace LineRatio.H

variable {q d : ℕ}

def slice (j : Fin d) (r : Fin q) (S : Set (GKWPoint q d)) : Set (GKWPoint q d) :=
  {x | update x j r ∈ S}

def vertical (j : Fin d) (f : Code q d) : Set (GKWPoint q d) := {x | f x = some j}

abbrev Tile (S : Set (GKWPoint q d)) (j : Fin d) (A : Set (GKWPoint q d)) :=
  {f : Code q d // Valid S f ∧ (∀ x r, f (update x j r) = f x) ∧ vertical j f = A}

variable {S A : Set (GKWPoint q d)} {j : Fin d}

def cut (f : Labels S) (j : Fin d) (r : Fin q) :
    Tile (slice j r S) j (vertical j f.val) := by
  refine ⟨fun x => f.val (update x j r), ⟨?_, ?_⟩, ?_, ?_⟩
  · exact fun x => f.property.1 _
  · intro x i hx y hy
    apply f.property.2 _ i hx
    intro k hk
    by_cases hj : k = j
    · simp [hj]
    · simpa [hj] using hy k hk
  · intro x t
    simp only [update_idem]
  · ext x
    constructor
    · intro hx
      apply f.property.2 (update x j r) j hx
      exact fun k hk => (update_of_ne hk _ _).symm
    · intro hx
      exact f.property.2 x j hx _ (fun k hk => update_of_ne hk _ _)

def splice (g : ∀ r : Fin q, Tile (slice j r S) j A) :
    {f : Labels S // vertical j f.val = A} := by
  refine ⟨⟨fun x => (g (x j)).val x, ?_, ?_⟩, ?_⟩
  · intro x
    simpa [slice] using (g (x j)).property.1.1 x
  · intro x i hx y hy
    by_cases hij : j = i
    · subst i
      have h : x ∈ A := (g (x j)).property.2.2 ▸
        (show x ∈ vertical j (g (x j)).val from hx)
      have h' : x ∈ vertical j (g (y j)).val := by rw [(g (y j)).property.2.2]; exact h
      exact (g (y j)).property.1.2 x j h' y hy
    · change (g (y j)).val y = some i
      rw [hy j hij]
      exact (g (x j)).property.1.2 x i hx y hy
  · ext x
    exact Set.ext_iff.mp (g (x j)).property.2.2 x

def sliceEquiv (S : Set (GKWPoint q d)) (j : Fin d) (A : Set (GKWPoint q d)) :
    {f : Labels S // vertical j f.val = A} ≃ (∀ r : Fin q, Tile (slice j r S) j A) where
  toFun f r := ⟨(cut f.val j r).val,(cut f.val j r).property.1,
    (cut f.val j r).property.2.1,(cut f.val j r).property.2.2.trans f.property⟩
  invFun := splice
  left_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    change f.val.val (update x j (x j)) = f.val.val x
    rw [update_eq_self]
  right_inv g := by
    funext r
    apply Subtype.ext
    funext x
    change (g (update x j r j)).val (update x j r) = (g r).val x
    rw [update_self]
    exact (g r).property.2.1 x r

def weight (S : Set (GKWPoint q d)) (j : Fin d) (A : Set (GKWPoint q d)) : ℝ :=
  Fintype.card (Tile S j A)

lemma Z_sum (hq : 3 ≤ q) (S : Set (GKWPoint q d)) (j : Fin d) :
    Z q d S = ∑ A, ∏ r, weight (slice j r S) j A := by
  rw [Z_labels hq, ← Fintype.card_congr (Equiv.sigmaFiberEquiv
    (fun f : Labels S => vertical j f.val)), Fintype.card_sigma, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro A _
  rw [Fintype.card_congr (sliceEquiv S j A), Fintype.card_pi, Nat.cast_prod]
  rfl

lemma Z_slice (hq : 3 ≤ q) (S : Set (GKWPoint q d)) (j : Fin d) (r : Fin q) :
    Z q d (slice j r S) = ∑ A, weight (slice j r S) j A ^ q := by
  have he (t : Fin q) : slice j t (slice j r S) = slice j r S := by
    ext x
    simp [slice]
  rw [Z_sum hq _ j]
  simp only [he, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end LineRatio.H
end
end

section
open scoped Classical
open Finset
noncomputable section
namespace LineRatio.H

variable {q : ℕ} {α : Type*} [Fintype α]

lemma prod_norm_le (hq : 0 < q) (B : α → Fin q → ℝ)
    (hB : ∀ x i, 0 ≤ B x i) (h : ∀ i, ∑ x, B x i ^ q ≤ 1) :
    ∑ x, ∏ i, B x i ≤ 1 := by
  have hq' : (q : ℝ) ≠ 0 := by positivity
  have hw : ∑ _ : Fin q, (q : ℝ)⁻¹ = 1 := by simp [hq']
  calc
    _ ≤ ∑ x, ∑ i, (q : ℝ)⁻¹ * B x i ^ q := by
      apply sum_le_sum
      intro x _
      have e (i : Fin q) := Real.pow_rpow_inv_natCast (hB x i) hq.ne'
      simpa only [e] using Real.geom_mean_le_arith_mean_weighted univ
        (fun _ : Fin q => (q : ℝ)⁻¹) (fun i => B x i ^ q)
        (fun _ _ => by positivity) hw (fun i _ => pow_nonneg (hB x i) q)
    _ = ∑ i, (q : ℝ)⁻¹ * ∑ x, B x i ^ q := by
      rw [sum_comm]
      simp only [mul_sum]
    _ ≤ ∑ _ : Fin q, (q : ℝ)⁻¹ := by
      apply sum_le_sum
      intro i _
      exact mul_le_of_le_one_right (by positivity) (h i)
    _ = 1 := hw

lemma prod_bound (hq : 0 < q) (B : α → Fin q → ℝ) (hB : ∀ x i, 0 ≤ B x i) :
    (∑ x, ∏ i, B x i) ^ q ≤ ∏ i, ∑ x, B x i ^ q := by
  let D (i : Fin q) := (∑ x, B x i ^ q) ^ (q : ℝ)⁻¹
  have hn (i : Fin q) : 0 ≤ ∑ x, B x i ^ q :=
    sum_nonneg fun x _ => pow_nonneg (hB x i) _
  have hd (i) : 0 ≤ D i := Real.rpow_nonneg (hn i) _
  have he (i) : D i ^ q = ∑ x, B x i ^ q := Real.rpow_inv_natCast_pow (hn i) hq.ne'
  have hc (x : α) (i : Fin q) : B x i / D i * D i = B x i := by
    by_cases e : D i = 0
    · have hle : B x i ≤ D i := by
        rw [← pow_le_pow_iff_left₀ (hB x i) (hd i) hq.ne', he]
        exact single_le_sum (f := fun y => B y i ^ q)
          (fun y _ => pow_nonneg (hB y i) _) (mem_univ x)
      simp [e, le_antisymm (hle.trans_eq e) (hB x i)]
    · exact div_mul_cancel₀ _ e
  have hm : ∑ x, ∏ i, B x i / D i ≤ 1 := by
    apply prod_norm_le hq (fun x i => B x i / D i) (fun x i => div_nonneg (hB x i) (hd i))
    intro i
    simp only [div_pow, ← sum_div, he]
    exact div_self_le_one _
  calc
    _ = ((∑ x, ∏ i, B x i / D i) * ∏ i, D i) ^ q := by
      simp only [sum_mul, ← prod_mul_distrib, hc]
    _ ≤ (∏ i, D i) ^ q := by
      have hd' := prod_nonneg (s := univ) (fun i _ => hd i)
      apply pow_le_pow_left₀ _ (mul_le_of_le_one_left hd' hm)
      exact mul_nonneg (sum_nonneg fun x _ =>
        prod_nonneg fun i _ => div_nonneg (hB x i) (hd i)) hd'
    _ = _ := by simp only [← prod_pow, he]

end LineRatio.H
end
end

section
open scoped Classical
open Function Finset
noncomputable section
namespace LineRatio

variable {q d : ℕ}

namespace H

lemma slice_card (S : Set (GKWPoint q d)) (j : Fin d) :
    ∑ r, (slice j r S).ncard = q * S.ncard := by
  let swap (p : Fin q × GKWPoint q d) := (p.2 j, update p.2 j p.1)
  have hi : Involutive swap := by
    rintro ⟨r,x⟩
    simp [swap, update_eq_self]
  let e : Equiv.Perm (Fin q × GKWPoint q d) := ⟨swap, swap, hi, hi⟩
  have c (T : Set (GKWPoint q d)) : T.ncard = ∑ x, if x ∈ T then 1 else 0 := by
    rw [Set.ncard_eq_toFinset_card', ← card_filter]
    congr 1
    ext x
    simp
  calc
    _ = ∑ p, if (e p).2 ∈ S then 1 else 0 := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro r _
      rw [c]
      rfl
    _ = ∑ p : Fin q × GKWPoint q d, if p.2 ∈ S then 1 else 0 :=
      Equiv.sum_comp e (fun p => if p.2 ∈ S then 1 else 0)
    _ = _ := by rw [Fintype.sum_prod_type]; simp [← c]

lemma slice_le (hq : 3 ≤ q) (S : Set (GKWPoint q d)) (j : Fin d) :
    Z q d S ^ q ≤ ∏ r, Z q d (slice j r S) := by
  rw [Z_sum hq _ j]
  simp_rw [Z_slice hq S j]
  exact prod_bound (by omega : 0 < q) (fun A r => weight (slice j r S) j A)
    (fun _ _ => Nat.cast_nonneg _)

lemma empty_le (hq : 3 ≤ q) : Z q d ∅ ≤ 1 := by
  rw [Z_labels hq, Nat.cast_le_one]
  apply Fintype.card_le_one_iff_subsingleton.mpr
  have h (f : Labels (∅ : Set (GKWPoint q d))) (x) : f.val x = none := by
    by_contra h
    exact (f.property.1 x).mpr h
  exact ⟨fun f g => Subtype.ext (funext fun x => (h f x).trans (h g x).symm)⟩

lemma depends_bound (hq : 3 ≤ q) (S : Set (GKWPoint q d)) (I : Finset (Fin d))
    (h : ∀ x y : GKWPoint q d, (∀ i ∈ I, x i = y i) → (x ∈ S ↔ y ∈ S)) :
    Z q d S ≤ W q d ^ S.ncard := by
  have hz (T : Set (GKWPoint q d)) : 0 ≤ Z q d T := Nat.cast_nonneg _
  have hw : 0 ≤ W q d := Real.rpow_nonneg (hz _) _
  induction I using Finset.induction_on generalizing S with
  | empty =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
    · rw [Set.ncard_empty, pow_zero]
      exact empty_le hq
    · have he : S = Set.univ := Set.eq_univ_of_forall fun y =>
        (h x y (by simp)).mp hx
      have hn : (Set.univ : Set (GKWPoint q d)).ncard = q ^ d := by
        simp [GKWPoint, Nat.card_eq_fintype_card]
      rw [he, hn, W, one_div, ← Nat.cast_pow, Real.rpow_inv_natCast_pow (hz _)
        (pow_ne_zero _ (by omega : q ≠ 0))]
  | @insert j I hj ih =>
    have hb (r : Fin q) : Z q d (slice j r S) ≤ W q d ^ (slice j r S).ncard := by
      apply ih
      intro x y hxy
      apply h (update x j r) (update y j r)
      intro i hi
      rcases mem_insert.mp hi with rfl | hiI
      · simp
      · have hne : i ≠ j := fun e => hj (e ▸ hiI)
        simpa [hne] using hxy i hiI
    apply (pow_le_pow_iff_left₀ (hz S) (pow_nonneg hw _) (by omega : q ≠ 0)).mp
    calc
      _ ≤ ∏ r, Z q d (slice j r S) := slice_le hq _ j
      _ ≤ ∏ r, W q d ^ (slice j r S).ncard :=
        prod_le_prod₀ (fun _ _ => hz _) (fun r _ => hb r)
      _ = _ := by rw [prod_pow_eq_pow_sum, slice_card, Nat.mul_comm, pow_mul]

end H

theorem holder (hq : 3 ≤ q) (_hd : 0 < d) (S : Set (GKWPoint q d)) :
    Z q d S ≤ (Z q d Set.univ) ^ ((S.ncard : ℝ) / (q:ℝ)^d) := by
  have h := H.depends_bound hq S univ fun x y hxy =>
    (funext fun i => hxy i (mem_univ i)) ▸ Iff.rfl
  have hz : 0 ≤ Z q d Set.univ := Nat.cast_nonneg _
  rw [W, ← Real.rpow_mul_natCast hz, one_div, mul_comm, ← div_eq_mul_inv] at h
  exact h

end LineRatio
end
end
