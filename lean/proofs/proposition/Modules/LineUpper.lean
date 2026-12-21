import LineCore

section
open scoped Classical

namespace LineRatio
noncomputable section

variable {q d : ℕ}

private def exceptional (P : Set (Set (GKWPoint q d))) :=
  P.toFinset.filter (fun B => ¬gkwCube B 1)

private theorem exceptional_mem {P : Set (Set (GKWPoint q d))} {B : Set (GKWPoint q d)} :
    B ∈ exceptional P ↔ B ∈ P ∧ ¬gkwCube B 1 := by
  simp [exceptional]

private theorem leftover {P : Set (Set (GKWPoint q d))}
    (hP : P ∈ gkwPartitions q d Set.univ Set.univ)
    {T : Finset (Set (GKWPoint q d))} (hT : exceptional P = T) :
    P \ (T : Set (Set (GKWPoint q d))) ∈
      gkwPartitions q d {1} (⋃₀ (T : Set (Set (GKWPoint q d))))ᶜ := by
  subst T
  refine ⟨?_, hP.2.1.mono Set.sdiff_subset, ?_⟩
  · rintro B ⟨hB, hn⟩
    exact ⟨1, rfl, Classical.byContradiction fun h => hn (exceptional_mem.mpr ⟨hB, h⟩)⟩
  ext x
  constructor
  · rintro ⟨B, ⟨hB, hn⟩, hx⟩ ⟨A, hA, hy⟩
    have hab : B ≠ A := by rintro rfl; exact hn hA
    exact Set.disjoint_left.mp (hP.2.1 hB (exceptional_mem.mp hA).1 hab) hx hy
  · intro hn
    have hx : x ∈ ⋃₀ P := hP.2.2.symm ▸ Set.mem_univ x
    obtain ⟨B, hB, hb⟩ := hx
    exact ⟨B, ⟨hB, fun h => hn ⟨B, h, hb⟩⟩, hb⟩

private theorem sUnion_size {α : Type} [Finite α] (T : Finset (Set α))
    (h : (T : Set (Set α)).Pairwise Disjoint) :
    (⋃₀ (T : Set (Set α))).ncard = ∑ B ∈ T, B.ncard := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert B T hb ih =>
    rw [Finset.coe_insert] at h
    have hd : Disjoint B (⋃₀ (T : Set (Set α))) := by
      apply Set.disjoint_left.mpr
      rintro x hx ⟨A, hA, ha⟩
      have hne : B ≠ A := by rintro rfl; exact hb hA
      exact Set.disjoint_left.mp (h (Set.mem_insert B _) (Set.mem_insert_of_mem _ hA) hne) hx ha
    rw [Finset.coe_insert, Set.sUnion_insert, Set.ncard_union_eq hd,
      Finset.sum_insert hb, ih (h.mono (Set.subset_insert _ _))]

private theorem weight_fiber (h : ∀ S : Set (GKWPoint q d), Z q d S ≤ W q d ^ S.ncard)
    (hp : 0 < W q d) (T : Finset (Set (GKWPoint q d))) :
    (((gkwPartitions q d Set.univ Set.univ).toFinset.filter
      (fun P => exceptional P = T)).card : ℝ) ≤
      W q d ^ (q^d) * ∏ B ∈ T, (W q d)⁻¹ ^ B.ncard := by
  let A := (gkwPartitions q d Set.univ Set.univ).toFinset.filter (fun P => exceptional P = T)
  let U : Set (Set (GKWPoint q d)) := ↑T
  have mem {P} (hP : P ∈ A) :
      P ∈ gkwPartitions q d Set.univ Set.univ ∧ exceptional P = T :=
    ⟨Set.mem_toFinset.mp (Finset.mem_filter.mp hP).1, (Finset.mem_filter.mp hP).2⟩
  have sub {P} (hP : P ∈ A) : U ⊆ P := by
    intro B hb
    exact (exceptional_mem.mp (show B ∈ exceptional P from (mem hP).2.symm ▸
      (show B ∈ T from hb))).1
  change (A.card : ℝ) ≤ _
  by_cases ha : A.Nonempty
  · obtain ⟨P, hP⟩ := ha
    have size : (⋃₀ U)ᶜ.ncard + (∑ B ∈ T, B.ncard) = q ^ d := by
      rw [← sUnion_size T ((mem hP).1.2.1.mono (sub hP))]
      change (⋃₀ U)ᶜ.ncard + (⋃₀ U).ncard = _
      rw [Set.ncard_compl_add_ncard]
      simp [Nat.card_eq_fintype_card, GKWPoint]
    calc
      (A.card : ℝ) ≤ Z q d (⋃₀ U)ᶜ := by
        unfold Z
        rw [Set.ncard_eq_toFinset_card']
        apply Nat.cast_le.mpr
        apply Finset.card_le_card_of_injOn (fun P => P \ U)
        · exact fun Q hQ => Set.mem_toFinset.mpr (leftover (mem hQ).1 (mem hQ).2)
        · intro Q hQ R hR he
          exact (Set.sdiff_union_of_subset (sub hQ)).symm.trans
            ((congrArg (· ∪ U) he).trans (Set.sdiff_union_of_subset (sub hR)))
      _ ≤ W q d ^ (⋃₀ U)ᶜ.ncard := h _
      _ = _ := by
        rw [Finset.prod_pow_eq_pow_sum, inv_pow, ← size, pow_add,
          mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hp.ne'), mul_one]
  · rw [Finset.not_nonempty_iff_eq_empty.mp ha, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (pow_nonneg hp.le _) (Finset.prod_nonneg fun _ _ => by positivity)

theorem weighted {q d : ℕ} (_hq : 3 ≤ q) (_hd : 0 < d)
    (h : ∀ S : Set (GKWPoint q d), Z q d S ≤ W q d ^ S.ncard) (hp : 0 < W q d) :
    gkwF q d Set.univ ≤ W q d ^ (q^d) *
      ∏ B ∈ (Finset.univ : Finset (Set (GKWPoint q d))).filter
        (fun B => ∃ r : ℕ, r ≠ 1 ∧ gkwCube B r), (1 + (W q d)⁻¹ ^ B.ncard) := by
  let E := (Finset.univ : Finset (Set (GKWPoint q d))).filter
    (fun B => ∃ r : ℕ, r ≠ 1 ∧ gkwCube B r)
  have hm : ((gkwPartitions q d Set.univ Set.univ).toFinset :
      Set (Set (Set (GKWPoint q d)))).MapsTo (exceptional (q := q) (d := d))
      (E.powerset : Set (Finset (Set (GKWPoint q d)))) := by
    intro P hP
    apply Finset.mem_powerset.mpr
    intro B hb
    obtain ⟨hB, hn⟩ := exceptional_mem.mp hb
    obtain ⟨r, _, hr⟩ := (Set.mem_toFinset.mp hP).1 B hB
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, fun he => hn (he ▸ hr), hr⟩
  unfold gkwF
  rw [Set.ncard_eq_toFinset_card', Finset.card_eq_sum_card_fiberwise hm,
    Nat.cast_sum, Finset.prod_one_add, Finset.mul_sum]
  exact Finset.sum_le_sum fun T _ => weight_fiber h hp T

end
end LineRatio
end

section
namespace LineRatio
open scoped Classical
variable {q d r : ℕ}

theorem size_of_face {B : Set (GKWPoint q d)} (h : gkwCube B r) :
    B.ncard = q ^ r ∧ r ≤ d := by
  obtain ⟨S,a,rfl,rfl⟩ := h
  let e : (S → Fin q) → GKWPoint q d := fun u i => if hi : i ∈ S then u ⟨i,hi⟩ else a i
  have inj : Function.Injective e := by
    intro u v eq
    funext i
    simpa [e,i.property] using congrFun eq i.val
  have ran : {x : GKWPoint q d | ∀ i, i ∉ S → x i = a i} = Set.range e := by
    ext x
    constructor
    · intro hx
      refine ⟨fun i => x i.val,?_⟩
      funext i
      dsimp [e]
      split
      · rfl
      · exact (hx i ‹_›).symm
    · rintro ⟨u,rfl⟩ i hi
      simp [e,hi]
  rw [ran,Set.ncard_range_of_injective inj]
  simp
  simpa using Finset.card_le_univ S

noncomputable def family (q d r : ℕ) :=
  Finset.univ.filter (fun B : Set (GKWPoint q d) => gkwCube B r)

theorem family_card : (family q d r).card ≤ q^d * d^r := by
  let S := Finset.powersetCard r (Finset.univ : Finset (Fin d))
  let t := (Finset.univ : Finset (GKWPoint q d)) ×ˢ S
  let f : GKWPoint q d × Finset (Fin d) → Set (GKWPoint q d) :=
    fun p => {x | ∀ i, i ∉ p.2 → x i = p.1 i}
  have sub : family q d r ⊆ t.image f := by
    intro B h
    obtain ⟨s,a,hs,rfl⟩ := (Finset.mem_filter.mp h).2
    exact Finset.mem_image.mpr ⟨(a,s),by simp [t,S,hs],rfl⟩
  apply (Finset.card_le_card sub).trans
  apply Finset.card_image_le.trans
  simp only [t,S,Finset.card_product,Finset.card_powersetCard,Finset.card_univ,
    GKWPoint,Fintype.card_fun,Fintype.card_fin]
  exact Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _)

noncomputable def exceptions (q d : ℕ) :=
  Finset.univ.filter (fun B : Set (GKWPoint q d) => ∃ r : ℕ, r ≠ 1 ∧ gkwCube B r)

lemma weigh {z : ℝ} (hq : 3 ≤ q) (hz : 0 ≤ z) :
    ∑ B ∈ exceptions q d, z ^ B.ncard ≤ (q : ℝ)^d *
      ∑ r ∈ (Finset.range (d+1)).erase 1, (d : ℝ)^r * z^(q^r) := by
  let I := (Finset.range (d+1)).erase 1
  have sub : exceptions q d ⊆ I.biUnion (family q d) := by
    intro B h
    obtain ⟨r,nr,hr⟩ := (Finset.mem_filter.mp h).2
    exact Finset.mem_biUnion.mpr ⟨r,Finset.mem_erase.mpr
      ⟨nr,Finset.mem_range.mpr (Nat.lt_succ_of_le (size_of_face hr).2)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr⟩⟩
  apply (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans
  have dis : Set.PairwiseDisjoint (I : Set ℕ) (family q d) := by
    intro i _ j _ ne
    refine Finset.disjoint_left.mpr ?_
    intro B hi hj
    have p := (size_of_face (Finset.mem_filter.mp hi).2).1
    have t := (size_of_face (Finset.mem_filter.mp hj).2).1
    exact ne ((pow_right_strictMono₀ (show 1 < q by omega)).injective (p.symm.trans t))
  rw [Finset.sum_biUnion dis]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  have h := Finset.sum_congr (s₁ := family q d r) rfl (fun B h =>
    congrArg (fun n : ℕ => z ^ n) (size_of_face (Finset.mem_filter.mp h).2).1)
  rw [h,Finset.sum_const,nsmul_eq_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast family_card
end LineRatio
end

section
namespace LineRatio
open scoped Classical
variable {q d r : ℕ} {w C : ℝ}

lemma bulk (hq : 3 ≤ q) (hr : 2 ≤ r) : (q+1)*r ≤ q^r := by
  induction r, hr using Nat.le_induction with
  | base => nlinarith
  | succ r hr ih =>
    rw [pow_succ]
    exact le_trans (by nlinarith [show q+1 ≤ (q+1)*r by nlinarith] :
        (q+1)*(r+1) ≤ (q+1)*r*q) (Nat.mul_le_mul_right q ih)

lemma geometric (hq : 3 ≤ q) (hw : 1 ≤ w) (hc : 0 ≤ C)
    (hg : (d : ℝ) ≤ C * w^q) (small : C * w⁻¹ ≤ 1/2) :
    ∑ r ∈ (Finset.range (d+1)).erase 1, (d:ℝ)^r * (w⁻¹)^(q^r) ≤
      w⁻¹ + 2 * (C * w⁻¹) := by
  have wp : 0 < w := by linarith
  let t := C * w⁻¹
  have tp : 0 ≤ t := by unfold t; positivity
  have tl : t < 1 := by dsimp [t]; linarith
  let I := (Finset.range (d+1)).erase 1
  let f := fun r : ℕ => (d:ℝ)^r * (w⁻¹)^(q^r)
  change ∑ r ∈ I, f r ≤ _
  have z : 0 ∈ I := by simp [I]
  rw [← Finset.add_sum_erase I f z]
  apply add_le_add
  · simp [f]
  have dom (r : ℕ) (hr : r ∈ I.erase 0) : f r ≤ t^r := by
    obtain ⟨hne,hh⟩ := Finset.mem_erase.mp hr
    have h1 := (Finset.mem_erase.mp hh).1
    have le := bulk hq (show 2 ≤ r by omega)
    unfold f t
    calc
      _ ≤ (C*w^q)^r * (w⁻¹)^((q+1)*r) := by
        apply mul_le_mul (pow_le_pow_left₀ (by positivity) hg _)
          (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hw) le)
          (by positivity) (by positivity)
      _ = _ := by
        rw [pow_mul,← mul_pow,pow_succ w⁻¹,inv_pow]
        congr 1
        field_simp
  apply (Finset.sum_le_sum dom).trans
  have le : ∑ i ∈ I.erase 0, t^i + 1 ≤ ∑ i ∈ Finset.range (d+1), t^i := by
    rw [add_comm,← pow_zero t,Finset.add_sum_erase _ _ z]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (by intros; positivity)
  have gs := geom_sum_mul_neg t (d+1)
  have b : ∑ i ∈ Finset.range (d+1), t^i ≤ 1+2*t := by
    apply le_of_mul_le_mul_right _ (sub_pos.mpr tl)
    change t ≤ 1/2 at small
    nlinarith [pow_nonneg tp (d+1)]
  change _ ≤ 2*t
  linarith

end LineRatio
end

section
namespace LineRatio
open Filter Topology
open scoped Classical
variable {q d : ℕ}

lemma line_le : Z q d Set.univ ≤ gkwF q d Set.univ := by
  apply Nat.cast_le.mpr
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro P ⟨h,dis,c⟩
  refine ⟨?_,dis,c⟩
  intro B hb
  obtain ⟨r,_,hr⟩ := h B hb
  exact ⟨r,Set.mem_univ _,hr⟩

lemma W_pow (hq : 3 ≤ q) : W q d ^ (q^d) = Z q d Set.univ := by
  have hp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have nz : (q:ℝ)^d ≠ 0 := by positivity
  have z : 0 ≤ Z q d Set.univ := by unfold Z; positivity
  unfold W
  rw [← Real.rpow_mul_natCast z,Nat.cast_pow,one_div,inv_mul_cancel₀ nz,Real.rpow_one]

lemma log_bound {C : ℝ} (hq : 3 ≤ q) (hc : 0 ≤ C) (hw : 1 ≤ W q d)
    (hg : (d:ℝ) ≤ C * W q d ^ q) (hs : C * (W q d)⁻¹ ≤ 1/2)
    (up : gkwF q d Set.univ ≤ W q d ^ (q^d) *
      ∏ B ∈ exceptions q d, (1 + (W q d)⁻¹ ^ B.ncard)) :
    Real.log (gkwF q d Set.univ / Z q d Set.univ) / (q:ℝ)^d ≤
      (W q d)⁻¹ + 2 * (C * (W q d)⁻¹) := by
  have hp : 0 < W q d := by linarith
  have zp : 0 < Z q d Set.univ := by rw [← W_pow hq]; positivity
  have fp : 0 < gkwF q d Set.univ := zp.trans_le line_le
  have qpos : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  rw [W_pow hq,mul_comm,← div_le_iff₀ zp] at up
  rw [div_le_iff₀ (by positivity),mul_comm]
  apply (Real.log_le_log (div_pos fp zp) up).trans
  rw [Real.log_prod (fun _ _ => by positivity)]
  apply le_trans _ ((weigh hq (inv_nonneg.mpr hp.le)).trans
    (mul_le_mul_of_nonneg_left (geometric hq hw hc hg hs) (by positivity)))
  exact Finset.sum_le_sum fun B _ => by
    simpa using Real.log_le_sub_one_of_pos
      (show 0 < 1 + (W q d)⁻¹ ^ B.ncard by positivity)

lemma W_large {C : ℝ} (hc : 0 < C)
    (grow : ∀ᶠ d : ℕ in atTop, (d:ℝ) ≤ C * W q d ^ q) :
    Tendsto (W q) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [grow, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (C * b^q + 1))] with d gd hd
  by_contra! h
  have w : 0 ≤ W q d := by unfold W Z; positivity
  have l := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ w h.le q) hc.le
  linarith

lemma conclude {C : ℝ} (hq : 3 ≤ q) (hc : 0 < C)
    (grow : ∀ᶠ d : ℕ in atTop, (d:ℝ) ≤ C * W q d ^ q)
    (upper : ∀ d, 0 < d → 0 < W q d → gkwF q d Set.univ ≤ W q d ^ (q^d) *
      ∏ B ∈ exceptions q d, (1 + (W q d)⁻¹ ^ B.ncard)) :
    Tendsto (fun d => Real.log (gkwF q d Set.univ / gkwF q d {1}) / (q:ℝ)^d)
      atTop (𝓝 0) := by
  have l := W_large hc grow
  have a := l.inv_tendsto_atTop
  have b := a.const_mul C
  rw [mul_zero] at b
  have c := a.add (b.const_mul 2)
  rw [mul_zero,add_zero] at c
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds c
  · filter_upwards [l.eventually (eventually_ge_atTop 1)] with d hd
    change 1 ≤ W q d at hd
    have w : 0 < W q d := by linarith
    have z : 0 < Z q d Set.univ := by rw [← W_pow hq]; positivity
    exact div_nonneg (Real.log_nonneg ((one_le_div z).mpr line_le)) (by positivity)
  · filter_upwards [grow,l.eventually (eventually_ge_atTop 1),
      b.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
      eventually_gt_atTop 0] with d hd hw hs h
    exact log_bound hq hc.le hw hd hs (upper d h (zero_lt_one.trans_le hw))

end LineRatio
end
