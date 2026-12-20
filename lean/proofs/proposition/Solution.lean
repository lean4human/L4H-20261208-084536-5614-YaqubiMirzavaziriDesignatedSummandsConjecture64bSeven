import Target

open Finset PowerSeries

-- ========== Part 1 ==========


/-- Finite product `∏_{m=1}^{N} (1 - X^(k*m))` in `ℤ⟦X⟧`. -/
noncomputable def fkTrunc (k N : ℕ) : PowerSeries ℤ :=
  ∏ m ∈ Finset.Icc 1 N, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (k * m))

/-- Power series `f_k = ∏_{m ≥ 1} (1 - X^(k*m))` defined by coefficient stabilization. -/
noncomputable def fk (k : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun d => (fkTrunc k d).coeff d

lemma coeff_mul_one_sub_X_pow (p : PowerSeries ℤ) {r d : ℕ} (hr : d < r) :
    (p * (1 - PowerSeries.X ^ r)).coeff d = p.coeff d := by
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow']
  simp [Nat.not_le.mpr hr]

lemma fkTrunc_coeff_eq {k d N : ℕ} (hk : 1 ≤ k) (hN : d ≤ N) :
    (fkTrunc k N).coeff d = (fkTrunc k d).coeff d := by
  induction N, hN using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
    unfold fkTrunc
    rw [hsplit, Finset.prod_insert hnotmem, mul_comm]
    have hlt : d < k * (m + 1) := by
      calc d ≤ m := hm
        _ < m + 1 := Nat.lt_succ_self m
        _ = 1 * (m + 1) := (one_mul _).symm
        _ ≤ k * (m + 1) := Nat.mul_le_mul_right _ hk
    rw [coeff_mul_one_sub_X_pow _ hlt]
    exact ih

lemma fk_coeff_eq_trunc {k d N : ℕ} (hk : 1 ≤ k) (hN : d ≤ N) :
    (fk k).coeff d = (fkTrunc k N).coeff d := by
  unfold fk
  rw [PowerSeries.coeff_mk]
  exact (fkTrunc_coeff_eq hk hN).symm

lemma fk_coeff_zero (k : ℕ) : (fk k).coeff 0 = 1 := by
  unfold fk fkTrunc
  simp

lemma coeff_mul_eq_of_eq_le {d : ℕ} {p₁ p₂ q₁ q₂ : PowerSeries ℤ}
    (hp : ∀ i ≤ d, p₁.coeff i = p₂.coeff i) (hq : ∀ i ≤ d, q₁.coeff i = q₂.coeff i) :
    (p₁ * q₁).coeff d = (p₂ * q₂).coeff d := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun xy hxy => ?_
  have hsum := Finset.mem_antidiagonal.mp hxy
  rw [hp xy.1 (by omega), hq xy.2 (by omega)]

/-- `MarkedPartition m` is finite. -/
instance instFiniteMarkedPartition (m : ℕ) : Finite (YaqubiMirzavaziri64bSecond.MarkedPartition m) := by
  unfold YaqubiMirzavaziri64bSecond.MarkedPartition
  infer_instance

/-- `MarkedPartition m` cardinality equals the partition generating function coefficient. -/
lemma card_markedPartition (m : ℕ) :
    (Nat.card (YaqubiMirzavaziri64bSecond.MarkedPartition m) : ℤ) =
      (Nat.Partition.genFun (fun _ c => (c : ℤ))).coeff m := by
  rw [Nat.Partition.coeff_genFun]
  unfold YaqubiMirzavaziri64bSecond.MarkedPartition
  rw [Nat.card_sigma]
  push_cast
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Nat.card_pi]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [Finsupp.prod, Multiset.toFinsupp_support]
  push_cast
  rw [← Finset.prod_coe_sort (s := p.parts.toFinset)]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [Multiset.toFinsupp_apply]

/-- Generating function of `MarkedPartition` as a `PowerSeries ℤ`. -/
noncomputable def A1ps : PowerSeries ℤ :=
  PowerSeries.mk fun m => (Nat.card (YaqubiMirzavaziri64bSecond.MarkedPartition m) : ℤ)

/-- Generating function of `MarkedTuple k` as a `PowerSeries ℤ`. -/
noncomputable def Akps (k : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun m => (Nat.card (YaqubiMirzavaziri64bSecond.MarkedTuple k m) : ℤ)

lemma A1ps_eq_genFun : A1ps = Nat.Partition.genFun (fun _ c => (c : ℤ)) := by
  ext m
  rw [A1ps, PowerSeries.coeff_mk, card_markedPartition]

/-- `Akps k = A1ps ^ k`. -/
lemma Akps_eq_pow (k : ℕ) : Akps k = A1ps ^ k := by
  ext m
  rw [Akps, PowerSeries.coeff_mk]
  unfold YaqubiMirzavaziri64bSecond.MarkedTuple
  rw [Nat.card_sigma]
  rw [PowerSeries.coeff_pow]
  push_cast
  rw [← Finset.sum_coe_sort ((Finset.range k).finsuppAntidiag m)]
  refine Finset.sum_congr rfl fun sizes _ => ?_
  rw [Nat.card_pi]
  push_cast
  rw [← Finset.prod_coe_sort (s := Finset.range k)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [A1ps, PowerSeries.coeff_mk]

/-- Finite polynomial identity:
    `(1 - t)^2 * (1 + ∑_{j=1}^d j * t^j) = 1 - t + t^2 - (d+1) t^(d+1) + d t^(d+2)`. -/
lemma factor_mul_geom_deriv (t : PowerSeries ℤ) (d : ℕ) :
    (1 - t) ^ 2 * (1 + ∑ j ∈ Finset.Icc 1 d, (j : PowerSeries ℤ) * t ^ j) =
      1 - t + t ^ 2 - ((d + 1 : ℕ) : PowerSeries ℤ) * t ^ (d + 1) + (d : PowerSeries ℤ) * t ^ (d + 2) := by
  induction d with
  | zero =>
    simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty, add_zero, mul_one,
      Nat.zero_add, Nat.cast_one, one_mul, pow_one, Nat.cast_zero, zero_mul]
    ring
  | succ d ih =>
    have hsplit : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    rw [show (1 : PowerSeries ℤ) + (((d + 1 : ℕ) : PowerSeries ℤ) * t ^ (d + 1) +
        ∑ j ∈ Finset.Icc 1 d, (j : PowerSeries ℤ) * t ^ j) =
      (1 + ∑ j ∈ Finset.Icc 1 d, (j : PowerSeries ℤ) * t ^ j) +
        ((d + 1 : ℕ) : PowerSeries ℤ) * t ^ (d + 1) by ring]
    rw [mul_add, ih]
    push_cast
    ring

/-- Therefore `(1 - t)(1 - t^2)(1 - t^3) * (1 + ∑_{j=1}^d j * t^j) = (1 - t^6) + t^(d+1) * R`. -/
lemma factor_triple_mul_geom_deriv (t : PowerSeries ℤ) (d : ℕ) :
    ∃ R : PowerSeries ℤ,
      (1 - t) * (1 - t ^ 2) * (1 - t ^ 3) * (1 + ∑ j ∈ Finset.Icc 1 d, (j : PowerSeries ℤ) * t ^ j) =
        (1 - t ^ 6) + t ^ (d + 1) * R := by
  have hfac : (1 - t) * (1 - t ^ 2) * (1 - t ^ 3) = (1 + t) * (1 - t ^ 3) * (1 - t) ^ 2 := by ring
  rw [hfac, mul_assoc, factor_mul_geom_deriv]
  refine ⟨(1 + t) * (1 - t ^ 3) * (-((d + 1 : ℕ) : PowerSeries ℤ) + (d : PowerSeries ℤ) * t), ?_⟩
  ring

/-- Coefficient of `1 + ∑_{j=1}^d j * X^(i*j)` at `c`. -/
lemma coeff_one_add_geom (i d c : ℕ) (hi : 1 ≤ i) (hc : c ≤ d) :
    (1 + ∑ j ∈ Finset.Icc 1 d, (j : PowerSeries ℤ) * (PowerSeries.X : PowerSeries ℤ) ^ (i * j)).coeff c =
      if c = 0 then 1 else if i ∣ c then ((c / i : ℕ) : ℤ) else 0 := by
  rw [map_add, map_sum, PowerSeries.coeff_one]
  have hterm : ∀ j ∈ Finset.Icc 1 d,
      ((j : PowerSeries ℤ) * (PowerSeries.X : PowerSeries ℤ) ^ (i * j)).coeff c =
        if c = i * j then (j : ℤ) else 0 := by
    intro j _
    rw [show (j : PowerSeries ℤ) = PowerSeries.C (j : ℤ) from (map_natCast PowerSeries.C j).symm]
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm]
  by_cases hc0 : c = 0
  · subst hc0
    have h0 : ∀ j ∈ Finset.Icc 1 d, (if (0 : ℕ) = i * j then (j : ℤ) else 0) = 0 := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hne : (0 : ℕ) ≠ i * j := by nlinarith
      simp [hne]
    rw [Finset.sum_eq_zero h0]
    simp
  · simp only [hc0, ↓reduceIte, zero_add]
    by_cases hdvd : i ∣ c
    · simp only [hdvd, ↓reduceIte]
      have hq_mem : c / i ∈ Finset.Icc 1 d := by
        rw [Finset.mem_Icc]
        refine ⟨Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hc0) hdvd) (by omega),
          le_trans (Nat.div_le_self c i) hc⟩
      rw [Finset.sum_eq_single (c / i)]
      · simp [Nat.mul_div_cancel' hdvd]
      · intro j _ hne
        have : c ≠ i * j := by
          intro h
          apply hne
          rw [h, Nat.mul_div_cancel_left j (by omega)]
        simp [this]
      · intro h; exact absurd hq_mem h
    · simp only [hdvd, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ => ?_
      have : c ≠ i * j := fun h => hdvd ⟨j, h⟩
      simp [this]

/-- Finite product truncation for `A1ps`. -/
lemma A1ps_coeff_eq_finite_prod {d k : ℕ} (hk : k ≤ d) :
    A1ps.coeff k =
      (∏ i ∈ Finset.Icc 1 d,
        (1 + ∑ j ∈ Finset.Icc 1 d, (j : PowerSeries ℤ) * (PowerSeries.X : PowerSeries ℤ) ^ (i * j))).coeff k := by
  rw [A1ps_eq_genFun, Nat.Partition.coeff_genFun, PowerSeries.coeff_prod]
  let F : ℕ → PowerSeries ℤ := fun i =>
    1 + ∑ j ∈ Finset.Icc 1 d, (j : PowerSeries ℤ) * (PowerSeries.X : PowerSeries ℤ) ^ (i * j)
  change ∑ p : k.Partition, p.parts.toFinsupp.prod (fun _ c => (c : ℤ)) =
    ∑ g ∈ (Finset.Icc 1 d).finsuppAntidiag k, ∏ i ∈ Finset.Icc 1 d, (F i).coeff (g i)
  refine Finset.sum_of_injOn Nat.Partition.toFinsuppAntidiag
    (Nat.Partition.toFinsuppAntidiag_injective k).injOn ?_ ?_ ?_
  · intro p _
    exact Finset.mem_of_subset
      (Finset.finsuppAntidiag_mono (Finset.Icc_subset_Icc_right hk) k)
      p.toFinsuppAntidiag_mem_finsuppAntidiag
  · intro g hg hg'
    by_contra hne
    have hprod : ∀ i ∈ Finset.Icc 1 d, (F i).coeff (g i) ≠ 0 := by
      intro i hi h0
      exact hne (Finset.prod_eq_zero hi h0)
    have hgle : ∀ i, g i ≤ k := by
      intro i
      have h1 := (Finset.mem_finsuppAntidiag.mp hg).1
      by_cases hi : i ∈ Finset.Icc 1 d
      · exact h1 ▸ Finset.single_le_sum (f := fun j => g j) (fun _ _ => Nat.zero_le _) hi
      · have : g i = 0 := by
          by_contra h
          exact hi ((Finset.mem_finsuppAntidiag.mp hg).2 (Finsupp.mem_support_iff.mpr h))
        omega
    have hdvd : ∀ i, i ∣ g i := by
      intro i
      by_cases hi : i ∈ Finset.Icc 1 d
      · have hne0 := hprod i hi
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        rw [coeff_one_add_geom i d (g i) hi1 (le_trans (hgle i) hk)] at hne0
        by_cases h0 : g i = 0
        · simp [h0]
        · simp only [h0, ↓reduceIte] at hne0
          by_contra hndvd
          simp [hndvd] at hne0
      · have : g i = 0 := by
          by_contra h
          exact hi ((Finset.mem_finsuppAntidiag.mp hg).2 (Finsupp.mem_support_iff.mpr h))
        simp [this]
    have hg0 : g 0 = 0 := by
      by_contra h
      have hmem : (0 : ℕ) ∈ Finset.Icc 1 d :=
        (Finset.mem_finsuppAntidiag.mp hg).2 (Finsupp.mem_support_iff.mpr h)
      simp at hmem
    have hgne0 : ∀ i, g i ≠ 0 ↔ i ≠ 0 ∧ i ≤ g i := by
      intro i
      refine ⟨fun h => ⟨fun h0 => h (h0 ▸ hg0), Nat.le_of_dvd (Nat.pos_of_ne_zero h) (hdvd i)⟩,
        fun ⟨h1, h2⟩ => by omega⟩
    apply hg'
    rw [Finset.coe_univ, Set.image_univ, Set.mem_range]
    let gdiv : ℕ →₀ ℕ := Finsupp.mk g.support (fun i => g i / i) (by
      intro i
      simp only [Finsupp.mem_support_iff, ne_eq, Nat.div_eq_zero_iff]
      constructor
      · intro h; push Not; exact (hgne0 i).mp h
      · intro h; push Not at h; exact (hgne0 i).mpr ⟨by omega, h.2⟩)
    refine ⟨Nat.Partition.mk gdiv.toMultiset ?_ ?_, ?_⟩
    · intro i hi
      simp only [gdiv, Finsupp.mem_toMultiset, Finsupp.mem_support_iff] at hi
      exact Nat.pos_of_ne_zero ((hgne0 i).mp hi).1
    · obtain ⟨h1, h2⟩ := Finset.mem_finsuppAntidiag.mp hg
      refine Eq.trans ?_ h1
      have hsum_eq : gdiv.toMultiset.sum = ∑ x ∈ g.support, (g x / x) * x := by
        simp [gdiv, Finsupp.sum_toMultiset, Finsupp.sum]
      rw [hsum_eq]
      apply Finset.sum_subset_zero_on_sdiff h2 (by simp)
      intro x _
      exact Nat.div_mul_cancel (hdvd x)
    · ext x
      simp only [Nat.Partition.toFinsuppAntidiag, Finsupp.coe_mk, Finsupp.count_toMultiset]
      exact Nat.div_mul_cancel (hdvd x)
  · intro p _
    rw [Finsupp.prod, Multiset.toFinsupp_support]
    apply Finset.prod_subset_one_on_sdiff
    · intro x hx
      rw [Multiset.mem_toFinset] at hx
      rw [Finset.mem_Icc]
      exact ⟨p.parts_pos hx, le_trans (p.le_of_mem_parts hx) hk⟩
    · intro x hx
      rw [Finset.mem_sdiff, Multiset.mem_toFinset] at hx
      have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hx.1).1
      have hval : p.toFinsuppAntidiag x = 0 := by
        simp [Nat.Partition.toFinsuppAntidiag, Multiset.count_eq_zero.mpr hx.2]
      rw [hval, coeff_one_add_geom x d 0 hx1 (Nat.zero_le d)]
      simp
    · intro i hi
      rw [Multiset.mem_toFinset] at hi
      have hi1 : 1 ≤ i := p.parts_pos hi
      have hval : p.toFinsuppAntidiag i = p.parts.count i * i := rfl
      have hle : p.parts.count i * i ≤ k := by
        have h1 := (Finset.mem_finsuppAntidiag.mp p.toFinsuppAntidiag_mem_finsuppAntidiag).1
        calc p.parts.count i * i = p.toFinsuppAntidiag i := hval.symm
          _ ≤ ∑ x ∈ Finset.Icc 1 k, p.toFinsuppAntidiag x :=
            Finset.single_le_sum (f := fun x => p.toFinsuppAntidiag x) (fun _ _ => Nat.zero_le _)
              (Finset.mem_Icc.mpr ⟨hi1, p.le_of_mem_parts hi⟩)
          _ = k := h1
      have hne0 : p.parts.count i * i ≠ 0 :=
        Nat.mul_ne_zero (Nat.ne_of_gt (Multiset.count_pos.mpr hi)) (by omega)
      rw [hval, coeff_one_add_geom i d (p.parts.count i * i) hi1 (le_trans hle hk)]
      simp only [hne0, ↓reduceIte, dvd_mul_left, Nat.mul_div_cancel _ (by omega : 0 < i),
        Multiset.toFinsupp_apply]

/-- Key generating function identity: `A1ps * fk 1 * fk 2 * fk 3 = fk 6`. -/
lemma A1ps_mul_fk : A1ps * fk 1 * fk 2 * fk 3 = fk 6 := by
  ext d
  have h1 : (A1ps * fk 1 * fk 2 * fk 3).coeff d =
      (A1ps * fkTrunc 1 d * fkTrunc 2 d * fkTrunc 3 d).coeff d := by
    refine coeff_mul_eq_of_eq_le (fun j hj => ?_) (fun i hi => fk_coeff_eq_trunc (by omega) hi)
    refine coeff_mul_eq_of_eq_le (fun k hk => ?_) (fun i hi => fk_coeff_eq_trunc (by omega) (le_trans hi hj))
    exact coeff_mul_eq_of_eq_le (fun _ _ => rfl) (fun i hi => fk_coeff_eq_trunc (by omega) (le_trans hi (le_trans hk hj)))
  rw [h1, fk_coeff_eq_trunc (by omega) le_rfl]
  let G : PowerSeries ℤ := ∏ i ∈ Finset.Icc 1 d,
    (1 + ∑ j ∈ Finset.Icc 1 d, (j : PowerSeries ℤ) * (PowerSeries.X : PowerSeries ℤ) ^ (i * j))
  have h2 : (A1ps * fkTrunc 1 d * fkTrunc 2 d * fkTrunc 3 d).coeff d =
      (G * fkTrunc 1 d * fkTrunc 2 d * fkTrunc 3 d).coeff d := by
    refine coeff_mul_eq_of_eq_le (fun j hj => ?_) (fun _ _ => rfl)
    refine coeff_mul_eq_of_eq_le (fun k hk => ?_) (fun _ _ => rfl)
    exact coeff_mul_eq_of_eq_le (fun i hi => A1ps_coeff_eq_finite_prod (le_trans hi (le_trans hk hj))) (fun _ _ => rfl)
  rw [h2]
  have hprod_comb : G * fkTrunc 1 d * fkTrunc 2 d * fkTrunc 3 d =
      ∏ i ∈ Finset.Icc 1 d,
        ((1 - (PowerSeries.X : PowerSeries ℤ) ^ (1 * i)) * (1 - PowerSeries.X ^ (2 * i)) *
          (1 - PowerSeries.X ^ (3 * i)) *
          (1 + ∑ j ∈ Finset.Icc 1 d, (j : PowerSeries ℤ) * (PowerSeries.X : PowerSeries ℤ) ^ (i * j))) := by
    unfold G fkTrunc
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    ring
  rw [hprod_comb]
  have hstep : ∀ s : Finset ℕ, (∀ i ∈ s, 1 ≤ i) → ∀ k ≤ d,
      (∏ i ∈ s, ((1 - (PowerSeries.X : PowerSeries ℤ) ^ (1 * i)) * (1 - PowerSeries.X ^ (2 * i)) *
        (1 - PowerSeries.X ^ (3 * i)) *
        (1 + ∑ j ∈ Finset.Icc 1 d, (j : PowerSeries ℤ) * (PowerSeries.X : PowerSeries ℤ) ^ (i * j)))).coeff k =
      (∏ i ∈ s, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (6 * i))).coeff k := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => intro k _; simp
    | insert a s ha ih =>
      intro k hk
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have ha1 : 1 ≤ a := hs a (Finset.mem_insert_self a s)
      have hs1 : ∀ i ∈ s, 1 ≤ i := fun i hi => hs i (Finset.mem_insert_of_mem hi)
      obtain ⟨R, hR⟩ := factor_triple_mul_geom_deriv ((PowerSeries.X : PowerSeries ℤ) ^ a) d
      have hpow : ∀ n : ℕ, ((PowerSeries.X : PowerSeries ℤ) ^ a) ^ n = PowerSeries.X ^ (n * a) := by
        intro n; rw [← pow_mul, mul_comm]
      have hfac_eq : (1 - (PowerSeries.X : PowerSeries ℤ) ^ (1 * a)) * (1 - PowerSeries.X ^ (2 * a)) *
          (1 - PowerSeries.X ^ (3 * a)) *
          (1 + ∑ j ∈ Finset.Icc 1 d, (j : PowerSeries ℤ) * (PowerSeries.X : PowerSeries ℤ) ^ (a * j)) =
          (1 - PowerSeries.X ^ (6 * a)) + PowerSeries.X ^ ((d + 1) * a) * R := by
        have hsum_comm : (∑ j ∈ Finset.Icc 1 d, (j : PowerSeries ℤ) * (PowerSeries.X : PowerSeries ℤ) ^ (a * j)) =
            ∑ j ∈ Finset.Icc 1 d, (j : PowerSeries ℤ) * ((PowerSeries.X : PowerSeries ℤ) ^ a) ^ j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hpow, mul_comm a j]
        rw [hsum_comm, one_mul]
        simpa only [hpow] using hR
      rw [hfac_eq, add_mul, map_add]
      have hzero : (PowerSeries.X ^ ((d + 1) * a) * R *
          ∏ i ∈ s, ((1 - (PowerSeries.X : PowerSeries ℤ) ^ (1 * i)) * (1 - PowerSeries.X ^ (2 * i)) *
            (1 - PowerSeries.X ^ (3 * i)) *
            (1 + ∑ j ∈ Finset.Icc 1 d, (j : PowerSeries ℤ) * (PowerSeries.X : PowerSeries ℤ) ^ (i * j)))).coeff k = 0 := by
        rw [mul_assoc, PowerSeries.coeff_X_pow_mul']
        have hlt : k < (d + 1) * a := by
          calc k ≤ d := hk
            _ < d + 1 := Nat.lt_succ_self d
            _ = (d + 1) * 1 := (mul_one _).symm
            _ ≤ (d + 1) * a := Nat.mul_le_mul_left _ ha1
        simp [Nat.not_le.mpr hlt]
      rw [hzero, add_zero]
      exact coeff_mul_eq_of_eq_le (fun _ _ => rfl) (fun j hj => ih hs1 j (le_trans hj hk))
  exact hstep (Finset.Icc 1 d) (fun i hi => (Finset.mem_Icc.mp hi).1) d le_rfl

/-- Master generating function equation for `A 7`:
    `Akps 7 * (fk 1 * fk 2 * fk 3) ^ 7 = (fk 6) ^ 7`. -/
theorem Akps7_mul_fk : Akps 7 * (fk 1 * fk 2 * fk 3) ^ 7 = (fk 6) ^ 7 := by
  rw [Akps_eq_pow, ← mul_pow]
  have h : A1ps * (fk 1 * fk 2 * fk 3) = fk 6 := by
    rw [← mul_assoc, ← mul_assoc]
    exact A1ps_mul_fk
  rw [h]


-- ========== Part 2 ==========


/-- Cancellation for multiplication by a power series with degree-0 coefficient `1`. -/
lemma mul_right_cancel_of_coeff_zero_eq_one {u a b : PowerSeries ℤ}
    (hu : u.coeff 0 = 1) (h : a * u = b * u) : a = b := by
  ext d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    have hd := congr_arg (PowerSeries.coeff d) h
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul] at hd
    have hmem : (d, 0) ∈ Finset.antidiagonal d := Finset.mem_antidiagonal.mpr (add_zero d)
    have hsplit : ∀ p : PowerSeries ℤ,
        ∑ x ∈ Finset.antidiagonal d, p.coeff x.1 * u.coeff x.2 =
          p.coeff d * u.coeff 0 + ∑ x ∈ (Finset.antidiagonal d).erase (d, 0), p.coeff x.1 * u.coeff x.2 := by
      intro p
      rw [← Finset.add_sum_erase _ _ hmem]
    rw [hsplit a, hsplit b, hu, mul_one, mul_one] at hd
    have hrest : ∑ x ∈ (Finset.antidiagonal d).erase (d, 0), a.coeff x.1 * u.coeff x.2 =
        ∑ x ∈ (Finset.antidiagonal d).erase (d, 0), b.coeff x.1 * u.coeff x.2 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx_ne : x ≠ (d, 0) := Finset.ne_of_mem_erase hx
      have hx_sum : x.1 + x.2 = d := Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase hx)
      have hx1_lt : x.1 < d := by
        by_contra hge
        exact hx_ne (Prod.ext (by omega) (by omega))
      rw [ih x.1 hx1_lt]
    linarith

lemma mul_left_cancel_of_coeff_zero_eq_one {u a b : PowerSeries ℤ}
    (hu : u.coeff 0 = 1) (h : u * a = u * b) : a = b :=
  mul_right_cancel_of_coeff_zero_eq_one hu (by rwa [mul_comm a u, mul_comm b u])

/-- Power series substitution `p(X^k)` for `k ≥ 1`. -/
noncomputable def substPow (k : ℕ) (p : PowerSeries ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun d => if k ∣ d then p.coeff (d / k) else 0

lemma substPow_coeff (k : ℕ) (p : PowerSeries ℤ) (d : ℕ) :
    (substPow k p).coeff d = if k ∣ d then p.coeff (d / k) else 0 :=
  PowerSeries.coeff_mk _ _

lemma substPow_coeff_mul {k : ℕ} (hk : 0 < k) (p : PowerSeries ℤ) (m : ℕ) :
    (substPow k p).coeff (k * m) = p.coeff m := by
  rw [substPow_coeff]
  simp [hk]

lemma substPow_add (k : ℕ) (p q : PowerSeries ℤ) :
    substPow k (p + q) = substPow k p + substPow k q := by
  ext d; simp only [substPow_coeff, map_add]; split_ifs <;> simp

lemma substPow_sub (k : ℕ) (p q : PowerSeries ℤ) :
    substPow k (p - q) = substPow k p - substPow k q := by
  ext d; simp only [substPow_coeff, map_sub]; split_ifs <;> simp

lemma substPow_mul {k : ℕ} (hk : 0 < k) (p q : PowerSeries ℤ) :
    substPow k (p * q) = substPow k p * substPow k q := by
  ext d
  rw [substPow_coeff]
  by_cases hd : k ∣ d
  · simp only [hd, ↓reduceIte]
    obtain ⟨m, rfl⟩ := hd
    rw [Nat.mul_div_cancel_left m hk, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    let emb : ℕ × ℕ → ℕ × ℕ := fun xy => (k * xy.1, k * xy.2)
    have hinj : Function.Injective emb := by
      intro a b hab
      simp only [emb, Prod.mk.injEq] at hab
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left hk hab.1) (Nat.eq_of_mul_eq_mul_left hk hab.2)
    refine Finset.sum_of_injOn emb hinj.injOn ?_ ?_ ?_
    · intro xy hxy
      rw [Finset.mem_coe, Finset.mem_antidiagonal] at hxy ⊢
      simp only [emb]; nlinarith
    · intro xy hxy hnot
      rw [substPow_coeff, substPow_coeff]
      by_cases h1 : k ∣ xy.1
      · by_cases h2 : k ∣ xy.2
        · exfalso
          apply hnot
          obtain ⟨a, ha⟩ := h1
          obtain ⟨b, hb⟩ := h2
          rw [Set.mem_image]
          refine ⟨(a, b), ?_, by ext <;> simp [emb, ← ha, ← hb]⟩
          rw [Finset.mem_coe, Finset.mem_antidiagonal]
          have hsum := Finset.mem_antidiagonal.mp hxy
          have : k * (a + b) = k * m := by linarith
          exact Nat.eq_of_mul_eq_mul_left hk this
        · simp [h2]
      · simp [h1]
    · intro xy _
      simp only [emb, substPow_coeff_mul hk]
  · simp only [hd, ↓reduceIte]
    symm
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun xy hxy => ?_
    rw [substPow_coeff, substPow_coeff]
    have hsum := Finset.mem_antidiagonal.mp hxy
    by_cases h1 : k ∣ xy.1
    · have h2 : ¬ k ∣ xy.2 := fun h2 => hd (hsum ▸ dvd_add h1 h2)
      simp [h2]
    · simp [h1]

lemma substPow_one {k : ℕ} (hk : 0 < k) : substPow k 1 = 1 := by
  ext d
  rw [substPow_coeff]
  by_cases hd : d = 0
  · subst hd; simp
  · simp only [PowerSeries.coeff_one, hd, ↓reduceIte]
    split_ifs with h h0
    · exfalso; apply hd
      obtain ⟨m, rfl⟩ := h
      rw [Nat.mul_div_cancel_left m hk] at h0
      simp [h0]
    · rfl
    · rfl

lemma substPow_X_pow {k : ℕ} (hk : 0 < k) (r : ℕ) :
    substPow k ((PowerSeries.X : PowerSeries ℤ) ^ r) = PowerSeries.X ^ (k * r) := by
  ext d
  rw [substPow_coeff]
  by_cases hd : d = k * r
  · subst hd
    simp [hk]
  · simp only [PowerSeries.coeff_X_pow, hd, ↓reduceIte]
    split_ifs with h h1
    · exfalso; apply hd
      obtain ⟨m, rfl⟩ := h
      rw [Nat.mul_div_cancel_left m hk] at h1
      rw [h1]
    · rfl
    · rfl

lemma substPow_prod {k : ℕ} (hk : 0 < k) {α : Type*} (s : Finset α) (f : α → PowerSeries ℤ) :
    substPow k (∏ i ∈ s, f i) = ∏ i ∈ s, substPow k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [substPow_one hk]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, substPow_mul hk, ih]

lemma substPow_fk {k a : ℕ} (hk : 0 < k) (ha : 1 ≤ a) :
    substPow k (fk a) = fk (k * a) := by
  ext d
  rw [substPow_coeff]
  by_cases hd : k ∣ d
  · simp only [hd, ↓reduceIte]
    obtain ⟨m, rfl⟩ := hd
    rw [Nat.mul_div_cancel_left m hk]
    rw [fk_coeff_eq_trunc (k := a) (d := m) (N := m) ha (le_refl m)]
    rw [fk_coeff_eq_trunc (k := k * a) (d := k * m) (N := k * m) (by nlinarith) (le_refl (k * m))]
    rw [fkTrunc_coeff_eq (k := k * a) (d := k * m) (N := k * m) (by nlinarith) (le_refl _)]
    have hEq : fkTrunc (k * a) (k * m) = substPow k (fkTrunc a (k * m)) := by
      unfold fkTrunc
      rw [substPow_prod hk]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [substPow_sub, substPow_one hk, substPow_X_pow hk, mul_assoc]
    rw [hEq, substPow_coeff_mul hk, fkTrunc_coeff_eq ha (Nat.le_mul_of_pos_left m hk)]

  · simp only [hd, ↓reduceIte]
    rw [fk_coeff_eq_trunc (by nlinarith : 1 ≤ k * a) (le_refl d)]
    have hEq : fkTrunc (k * a) d = substPow k (fkTrunc a d) := by
      unfold fkTrunc
      rw [substPow_prod hk]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [substPow_sub, substPow_one hk, substPow_X_pow hk, mul_assoc]
    rw [hEq, substPow_coeff, if_neg hd]

lemma substPow_inj {k : ℕ} (hk : 0 < k) {p q : PowerSeries ℤ}
    (h : substPow k p = substPow k q) : p = q := by
  ext m
  have := congr_arg (PowerSeries.coeff (k * m)) h
  rwa [substPow_coeff_mul hk, substPow_coeff_mul hk] at this

lemma substPow_pow {k : ℕ} (hk : 0 < k) (p : PowerSeries ℤ) (n : ℕ) :
    substPow k (p ^ n) = (substPow k p) ^ n := by
  induction n with
  | zero => simp [substPow_one hk]
  | succ n ih => rw [pow_succ, pow_succ, substPow_mul hk, ih]

/-- `q`-binomial polynomial in `ℤ⟦X⟧`. -/
noncomputable def qBinom : ℕ → ℕ → PowerSeries ℤ → PowerSeries ℤ
  | _, 0, _ => 1
  | 0, _ + 1, _ => 0
  | m + 1, r + 1, t => t ^ (r + 1) * qBinom m (r + 1) t + qBinom m r t

lemma qBinom_eq_zero_of_lt : ∀ (m r : ℕ) (t : PowerSeries ℤ), m < r → qBinom m r t = 0
  | 0, 0, _, h => by omega
  | 0, _ + 1, _, _ => rfl
  | m + 1, 0, _, h => by omega
  | m + 1, r + 1, t, h => by
    simp only [qBinom]
    rw [qBinom_eq_zero_of_lt m (r + 1) t (by omega), qBinom_eq_zero_of_lt m r t (by omega)]
    ring

lemma qBinom_self : ∀ (m : ℕ) (t : PowerSeries ℤ), qBinom m m t = 1
  | 0, _ => rfl
  | m + 1, t => by
    simp only [qBinom]
    rw [qBinom_eq_zero_of_lt m (m + 1) t (by omega), qBinom_self m t]
    ring

/-- Product identity for `qBinom`. -/
lemma qBinom_prod : ∀ (m r : ℕ) (t : PowerSeries ℤ), r ≤ m →
    qBinom m r t * (∏ i ∈ Finset.Icc 1 r, (1 - t ^ i)) =
      ∏ i ∈ Finset.Icc 1 r, (1 - t ^ (m - r + i))
  | _, 0, _, _ => by simp [qBinom]
  | 0, r + 1, _, h => by omega
  | m + 1, r + 1, t, h => by
    by_cases hrm : r = m
    · subst hrm
      rw [qBinom_self, one_mul]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp
    · have hrlt : r + 1 ≤ m := by omega
      simp only [qBinom, add_mul]
      rw [mul_assoc, qBinom_prod m (r + 1) t hrlt]
      have hsplit_bot : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hprod_bot : ∏ i ∈ Finset.Icc 1 (r + 1), (1 - t ^ i) =
          (1 - t ^ (r + 1)) * ∏ i ∈ Finset.Icc 1 r, (1 - t ^ i) := by
        rw [hsplit_bot, Finset.prod_insert (by simp)]
      rw [hprod_bot]
      rw [show qBinom m r t * ((1 - t ^ (r + 1)) * ∏ i ∈ Finset.Icc 1 r, (1 - t ^ i)) =
        (1 - t ^ (r + 1)) * (qBinom m r t * ∏ i ∈ Finset.Icc 1 r, (1 - t ^ i)) by ring]
      rw [qBinom_prod m r t (by omega)]
      have hshift1 : ∏ i ∈ Finset.Icc 1 (r + 1), (1 - t ^ (m - (r + 1) + i)) =
          (1 - t ^ (m - r)) * ∏ i ∈ Finset.Icc 1 r, (1 - t ^ (m - r + i)) := by
        have h1 : Finset.Icc 1 (r + 1) = insert 1 ((Finset.Icc 1 r).image (· + 1)) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
          constructor
          · intro hx
            by_cases hx1 : x = 1
            · left; exact hx1
            · right; exact ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
          · rintro (rfl | ⟨y, ⟨hy1, hy2⟩, rfl⟩) <;> omega
        rw [h1, Finset.prod_insert (by simp), Finset.prod_image (by intro a _ b _ hab; dsimp at hab; omega)]
        congr 1
        · congr 2; omega
        · refine Finset.prod_congr rfl fun i hi => ?_
          have := (Finset.mem_Icc.mp hi).1
          congr 2; omega
      have hshift2 : ∏ i ∈ Finset.Icc 1 (r + 1), (1 - t ^ (m + 1 - (r + 1) + i)) =
          (1 - t ^ (m + 1)) * ∏ i ∈ Finset.Icc 1 r, (1 - t ^ (m - r + i)) := by
        rw [hsplit_bot, Finset.prod_insert (by simp)]
        congr 1
        · congr 2; omega
        · refine Finset.prod_congr rfl fun i _ => ?_
          congr 2; omega
      rw [hshift1, hshift2]
      have hexp : t ^ (r + 1) * t ^ (m - r) = t ^ (m + 1) := by
        rw [← pow_add]; congr 1; omega
      calc t ^ (r + 1) * ((1 - t ^ (m - r)) * ∏ i ∈ Finset.Icc 1 r, (1 - t ^ (m - r + i))) +
            (1 - t ^ (r + 1)) * ∏ i ∈ Finset.Icc 1 r, (1 - t ^ (m - r + i))
          = (1 - t ^ (r + 1) * t ^ (m - r)) * ∏ i ∈ Finset.Icc 1 r, (1 - t ^ (m - r + i)) := by ring
        _ = (1 - t ^ (m + 1)) * ∏ i ∈ Finset.Icc 1 r, (1 - t ^ (m - r + i)) := by rw [hexp]

/-- Second Pascal identity for `qBinom`. -/
lemma qBinom_pascal1 {m r : ℕ} {t : PowerSeries ℤ} (ht0 : t.coeff 0 = 0) (hr : r ≤ m) :
    qBinom (m + 1) (r + 1) t = qBinom m (r + 1) t + t ^ (m - r) * qBinom m r t := by
  have hprod0 : (∏ i ∈ Finset.Icc 1 (r + 1), (1 - t ^ i)).coeff 0 = 1 := by
    have h1 : ∀ s : Finset ℕ, (∀ i ∈ s, 1 ≤ i) → (∏ i ∈ s, (1 - t ^ i)).coeff 0 = 1 := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, PowerSeries.coeff_zero_eq_constantCoeff, map_mul]
        have ha1 : 1 ≤ a := hs a (Finset.mem_insert_self a s)
        have hta : (1 - t ^ a).coeff 0 = 1 := by
          rw [map_sub, PowerSeries.coeff_one, if_pos rfl]
          have : (t ^ a).coeff 0 = 0 := by
            rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff,
              ht0, zero_pow (by omega)]
          linarith
        rw [← PowerSeries.coeff_zero_eq_constantCoeff, hta,
          ih (fun i hi => hs i (Finset.mem_insert_of_mem hi)), one_mul]
    exact h1 _ (fun i hi => (Finset.mem_Icc.mp hi).1)
  apply mul_right_cancel_of_coeff_zero_eq_one hprod0
  rw [qBinom_prod (m + 1) (r + 1) t (by omega), add_mul]
  by_cases hrm : r = m
  · subst hrm
    rw [qBinom_eq_zero_of_lt r (r + 1) t (by omega), zero_mul, zero_add, Nat.sub_self, Nat.sub_self,
      pow_zero, one_mul, qBinom_self, one_mul]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp
  · have hrlt : r + 1 ≤ m := by omega
    rw [qBinom_prod m (r + 1) t hrlt]
    have hsplit : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hprod_bot : ∏ i ∈ Finset.Icc 1 (r + 1), (1 - t ^ i) =
        (1 - t ^ (r + 1)) * ∏ i ∈ Finset.Icc 1 r, (1 - t ^ i) := by
      rw [hsplit, Finset.prod_insert (by simp)]
    rw [hprod_bot]
    rw [show t ^ (m - r) * qBinom m r t * ((1 - t ^ (r + 1)) * ∏ i ∈ Finset.Icc 1 r, (1 - t ^ i)) =
      t ^ (m - r) * (1 - t ^ (r + 1)) * (qBinom m r t * ∏ i ∈ Finset.Icc 1 r, (1 - t ^ i)) by ring]
    rw [qBinom_prod m r t (by omega)]
    have hshift1 : ∏ i ∈ Finset.Icc 1 (r + 1), (1 - t ^ (m - (r + 1) + i)) =
        (1 - t ^ (m - r)) * ∏ i ∈ Finset.Icc 1 r, (1 - t ^ (m - r + i)) := by
      have h1 : Finset.Icc 1 (r + 1) = insert 1 ((Finset.Icc 1 r).image (· + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
        constructor
        · intro hx
          by_cases hx1 : x = 1
          · left; exact hx1
          · right; exact ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
        · rintro (rfl | ⟨y, ⟨hy1, hy2⟩, rfl⟩) <;> omega
      rw [h1, Finset.prod_insert (by simp), Finset.prod_image (by intro a _ b _ hab; dsimp at hab; omega)]
      congr 1
      · congr 2; omega
      · refine Finset.prod_congr rfl fun i hi => ?_
        have := (Finset.mem_Icc.mp hi).1
        congr 2; omega
    have hshift2 : ∏ i ∈ Finset.Icc 1 (r + 1), (1 - t ^ (m + 1 - (r + 1) + i)) =
        (1 - t ^ (m + 1)) * ∏ i ∈ Finset.Icc 1 r, (1 - t ^ (m - r + i)) := by
      rw [hsplit, Finset.prod_insert (by simp)]
      congr 1
      · congr 2; omega
      · refine Finset.prod_congr rfl fun i _ => ?_
        congr 2; omega
    rw [hshift1, hshift2]
    have hexp : t ^ (m - r) * t ^ (r + 1) = t ^ (m + 1) := by
      rw [← pow_add]; congr 1; omega
    calc (1 - t ^ (m + 1)) * ∏ i ∈ Finset.Icc 1 r, (1 - t ^ (m - r + i))
        = (1 - t ^ (m - r) * t ^ (r + 1)) * ∏ i ∈ Finset.Icc 1 r, (1 - t ^ (m - r + i)) := by rw [hexp]
      _ = (1 - t ^ (m - r)) * ∏ i ∈ Finset.Icc 1 r, (1 - t ^ (m - r + i)) +
            t ^ (m - r) * (1 - t ^ (r + 1)) * ∏ i ∈ Finset.Icc 1 r, (1 - t ^ (m - r + i)) := by ring

/-- Signed-index wrapper for `qBinom`. -/
noncomputable def qBinomZ (m : ℕ) (r : ℤ) (t : PowerSeries ℤ) : PowerSeries ℤ :=
  if r < 0 then 0 else qBinom m r.toNat t

lemma qBinomZ_of_neg {m : ℕ} {r : ℤ} {t : PowerSeries ℤ} (hr : r < 0) :
    qBinomZ m r t = 0 := if_pos hr

lemma qBinomZ_of_gt {m : ℕ} {r : ℤ} {t : PowerSeries ℤ} (hr : (m : ℤ) < r) :
    qBinomZ m r t = 0 := by
  unfold qBinomZ
  rw [if_neg (by omega)]
  exact qBinom_eq_zero_of_lt m r.toNat t (by omega)

/-- Two-step Cauchy recurrence for `qBinomZ (2*(N+1)) r`. -/
lemma qBinomZ_cauchy_step {t : PowerSeries ℤ} (ht0 : t.coeff 0 = 0) (N : ℕ) (r : ℕ)
    (hr : r ≤ 2 * (N + 1)) :
    qBinom (2 * (N + 1)) r t =
      (1 + t ^ (2 * N + 1)) * qBinomZ (2 * N) ((r : ℤ) - 1) t +
      t ^ r * qBinomZ (2 * N) (r : ℤ) t +
      t ^ (2 * (N + 1) - r) * qBinomZ (2 * N) ((r : ℤ) - 2) t := by
  by_cases hr0 : r = 0
  · subst hr0
    simp only [qBinom, qBinomZ, Nat.cast_zero]
    rw [if_pos (by omega), if_neg (by omega), if_pos (by omega)]
    simp [qBinom]
  · by_cases hr1 : r = 1
    · subst hr1
      simp only [qBinomZ, Nat.cast_one]
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      have h0 : ((1 : ℤ) - 1).toNat = 0 := rfl
      have h1 : (1 : ℤ).toNat = 1 := rfl
      rw [h0, h1]
      have hp : qBinom (2 * (N + 1)) 1 t = qBinom (2 * N + 1) 1 t + t ^ (2 * N + 1) * qBinom (2 * N + 1) 0 t := by
        rw [show 2 * (N + 1) = (2 * N + 1) + 1 by omega]
        exact qBinom_pascal1 ht0 (by omega)
      rw [hp]
      simp only [qBinom]
      ring
    · by_cases hrtop : r = 2 * (N + 1)
      · subst hrtop
        rw [qBinom_self, qBinomZ_of_gt (by omega), qBinomZ_of_gt (by omega)]
        simp only [qBinomZ]
        rw [if_neg (by omega)]
        have htop : ((2 * (N + 1) : ℕ) - 2 : ℤ).toNat = 2 * N := by omega
        rw [htop, qBinom_self, Nat.sub_self, pow_zero]
        ring
      · -- 2 ≤ r ≤ 2*N + 1
        obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
        obtain ⟨r'', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r' ≠ 0)
        simp only [qBinomZ]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        have h1 : (((r'' + 1 + 1 : ℕ) : ℤ) - 1).toNat = r'' + 1 := by omega
        have h2 : ((r'' + 1 + 1 : ℕ) : ℤ).toNat = r'' + 2 := by omega
        have h3 : (((r'' + 1 + 1 : ℕ) : ℤ) - 2).toNat = r'' := by omega
        rw [h1, h2, h3]
        have hp1 : qBinom (2 * (N + 1)) (r'' + 2) t =
            qBinom (2 * N + 1) (r'' + 2) t + t ^ (2 * N - r'') * qBinom (2 * N + 1) (r'' + 1) t := by
          rw [show 2 * (N + 1) = (2 * N + 1) + 1 by omega]
          have := qBinom_pascal1 (m := 2 * N + 1) (r := r'' + 1) ht0 (by omega)
          rwa [show 2 * N + 1 - (r'' + 1) = 2 * N - r'' by omega] at this
        have hp2 : qBinom (2 * N + 1) (r'' + 2) t =
            t ^ (r'' + 2) * qBinom (2 * N) (r'' + 2) t + qBinom (2 * N) (r'' + 1) t := rfl
        have hp3 : qBinom (2 * N + 1) (r'' + 1) t =
            t ^ (r'' + 1) * qBinom (2 * N) (r'' + 1) t + qBinom (2 * N) r'' t := rfl
        rw [hp1, hp2, hp3, show 2 * (N + 1) - (r'' + 1 + 1) = 2 * N - r'' by omega]
        have hexp : t ^ (2 * N - r'') * t ^ (r'' + 1) = t ^ (2 * N + 1) := by
          rw [← pow_add]; congr 1; omega
        calc t ^ (r'' + 2) * qBinom (2 * N) (r'' + 2) t + qBinom (2 * N) (r'' + 1) t +
              t ^ (2 * N - r'') * (t ^ (r'' + 1) * qBinom (2 * N) (r'' + 1) t + qBinom (2 * N) r'' t)
            = (1 + t ^ (2 * N - r'') * t ^ (r'' + 1)) * qBinom (2 * N) (r'' + 1) t +
              t ^ (r'' + 2) * qBinom (2 * N) (r'' + 2) t +
              t ^ (2 * N - r'') * qBinom (2 * N) r'' t := by ring
          _ = _ := by rw [hexp]

/-- Finite Jacobi Triple Product in `ℤ⟦X⟧` indexed by `r ∈ range (2*N + 1)` (where `k = r - N`). -/
lemma finite_jtp_range (q z zInv : PowerSeries ℤ) (hq0 : q.coeff 0 = 0) (hz : z * zInv = 1) :
    ∀ N : ℕ,
      (∏ n ∈ Finset.Icc 1 N, (1 + z * q ^ (2 * n - 1)) * (1 + zInv * q ^ (2 * n - 1))) =
      ∑ r ∈ Finset.range (2 * N + 1),
        (if N ≤ r then z ^ (r - N) else zInv ^ (N - r)) *
          q ^ (((r : ℤ) - N).natAbs ^ 2) * qBinom (2 * N) r (q ^ 2) := by
  have ht0 : (q ^ 2).coeff 0 = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff, hq0]
    simp
  let zp : ℤ → PowerSeries ℤ := fun k => if 0 ≤ k then z ^ k.toNat else zInv ^ (-k).toNat
  have hzp_eq : ∀ (N r : ℕ), zp ((r : ℤ) - N) = if N ≤ r then z ^ (r - N) else zInv ^ (N - r) := by
    intro N r
    dsimp only [zp]
    by_cases h : N ≤ r
    · rw [if_pos (by omega), if_pos h]; congr 1; omega
    · rw [if_neg (by omega), if_neg h]; congr 1; omega
  have hzp_add1 : ∀ k : ℤ, z * zp k = zp (k + 1) := by
    intro k; dsimp only [zp]
    by_cases hk : 0 ≤ k
    · rw [if_pos hk, if_pos (by omega), show (k + 1).toNat = k.toNat + 1 by omega, pow_succ']
    · by_cases hk1 : k = -1
      · subst hk1; simp [hz]
      · rw [if_neg hk, if_neg (by omega)]
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (-k).toNat ≠ 0)
        rw [show (-(k + 1)).toNat = m by omega, hm, pow_succ', ← mul_assoc, hz, one_mul]
  have hzp_sub1 : ∀ k : ℤ, zInv * zp k = zp (k - 1) := by
    intro k; dsimp only [zp]
    by_cases hk : 0 < k
    · rw [if_pos (by omega), if_pos (by omega)]
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k.toNat ≠ 0)
      rw [show (k - 1).toNat = m by omega, hm, pow_succ', ← mul_assoc, mul_comm zInv z, hz, one_mul]
    · by_cases hk0 : k = 0
      · subst hk0; simp
      · rw [if_neg (by omega), if_neg (by omega), show (-(k - 1)).toNat = (-k).toNat + 1 by omega, pow_succ']
  intro N
  induction N with
  | zero => simp [qBinom]
  | succ N ih =>
    have hsplit : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.prod_insert (by simp), ih]
    have hfac : (1 + z * q ^ (2 * (N + 1) - 1)) * (1 + zInv * q ^ (2 * (N + 1) - 1)) =
        (1 + (q ^ 2) ^ (2 * N + 1)) + z * q ^ (2 * N + 1) + zInv * q ^ (2 * N + 1) := by
      rw [show 2 * (N + 1) - 1 = 2 * N + 1 by omega]
      calc (1 + z * q ^ (2 * N + 1)) * (1 + zInv * q ^ (2 * N + 1))
          = 1 + (z * zInv) * (q ^ (2 * N + 1) * q ^ (2 * N + 1)) +
            z * q ^ (2 * N + 1) + zInv * q ^ (2 * N + 1) := by ring
        _ = (1 + (q ^ 2) ^ (2 * N + 1)) + z * q ^ (2 * N + 1) + zInv * q ^ (2 * N + 1) := by
            rw [hz, one_mul, ← pow_add, ← pow_mul]; congr 1; congr 1; congr 1; ring
    rw [hfac]
    have hlhs : ∑ r ∈ Finset.range (2 * N + 1),
          (if N ≤ r then z ^ (r - N) else zInv ^ (N - r)) *
            q ^ (((r : ℤ) - N).natAbs ^ 2) * qBinom (2 * N) r (q ^ 2) =
        ∑ r ∈ Finset.range (2 * N + 1),
          zp ((r : ℤ) - N) * q ^ (((r : ℤ) - N).natAbs ^ 2) * qBinom (2 * N) r (q ^ 2) :=
      Finset.sum_congr rfl fun r _ => by rw [hzp_eq]
    have hrhs : ∑ r ∈ Finset.range (2 * (N + 1) + 1),
          (if N + 1 ≤ r then z ^ (r - (N + 1)) else zInv ^ (N + 1 - r)) *
            q ^ (((r : ℤ) - (N + 1 : ℕ)).natAbs ^ 2) * qBinom (2 * (N + 1)) r (q ^ 2) =
        ∑ r ∈ Finset.range (2 * (N + 1) + 1),
          zp ((r : ℤ) - (N + 1 : ℕ)) * q ^ (((r : ℤ) - (N + 1 : ℕ)).natAbs ^ 2) * qBinom (2 * (N + 1)) r (q ^ 2) :=
      Finset.sum_congr rfl fun r _ => by rw [hzp_eq]
    rw [hlhs, hrhs, add_mul, add_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    let S := Finset.range (2 * (N + 1) + 1)
    have hsum0 : ∑ r ∈ Finset.range (2 * N + 1),
          (1 + (q ^ 2) ^ (2 * N + 1)) * (zp ((r : ℤ) - N) * q ^ (((r : ℤ) - N).natAbs ^ 2) * qBinom (2 * N) r (q ^ 2)) =
        ∑ r ∈ S, zp ((r : ℤ) - (N + 1 : ℕ)) * q ^ (((r : ℤ) - (N + 1 : ℕ)).natAbs ^ 2) *
          ((1 + (q ^ 2) ^ (2 * N + 1)) * qBinomZ (2 * N) ((r : ℤ) - 1) (q ^ 2)) := by
      have hre : ∑ r ∈ Finset.range (2 * N + 1),
            (1 + (q ^ 2) ^ (2 * N + 1)) * (zp ((r : ℤ) - N) * q ^ (((r : ℤ) - N).natAbs ^ 2) * qBinom (2 * N) r (q ^ 2)) =
          ∑ j ∈ (Finset.range (2 * N + 1)).image (fun x : ℕ => x + 1),
            zp ((j : ℤ) - (N + 1 : ℕ)) * q ^ (((j : ℤ) - (N + 1 : ℕ)).natAbs ^ 2) *
              ((1 + (q ^ 2) ^ (2 * N + 1)) * qBinomZ (2 * N) ((j : ℤ) - 1) (q ^ 2)) := by
        rw [Finset.sum_image (by intro a _ b _ hab; dsimp at hab; omega)]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hsub : ((r + 1 : ℕ) : ℤ) - (N + 1 : ℕ) = (r : ℤ) - N := by push_cast; ring
        have hqb : qBinomZ (2 * N) (((r + 1 : ℕ) : ℤ) - 1) (q ^ 2) = qBinom (2 * N) r (q ^ 2) := by
          unfold qBinomZ; rw [if_neg (by omega)]; congr 1; omega
        rw [hsub, hqb]; ring
      rw [hre]
      refine Finset.sum_subset (by
        intro j hj; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hj
        dsimp only [S]; simp only [Finset.mem_range] at hr ⊢; omega) ?_
      intro j hj hnot
      simp only [S, Finset.mem_range, Finset.mem_image, not_exists, not_and] at hj hnot
      have hz0 : qBinomZ (2 * N) ((j : ℤ) - 1) (q ^ 2) = 0 := by
        by_cases hj0 : j = 0
        · subst hj0; exact qBinomZ_of_neg (by omega)
        · exact qBinomZ_of_gt (by
            by_contra hle; exact hnot (j - 1) (by omega) (by omega))
      rw [hz0]; ring
    have hsum1 : ∑ r ∈ Finset.range (2 * N + 1),
          z * q ^ (2 * N + 1) * (zp ((r : ℤ) - N) * q ^ (((r : ℤ) - N).natAbs ^ 2) * qBinom (2 * N) r (q ^ 2)) =
        ∑ r ∈ S, zp ((r : ℤ) - (N + 1 : ℕ)) * q ^ (((r : ℤ) - (N + 1 : ℕ)).natAbs ^ 2) *
          ((q ^ 2) ^ (2 * (N + 1) - r) * qBinomZ (2 * N) ((r : ℤ) - 2) (q ^ 2)) := by
      have hre : ∑ r ∈ Finset.range (2 * N + 1),
            z * q ^ (2 * N + 1) * (zp ((r : ℤ) - N) * q ^ (((r : ℤ) - N).natAbs ^ 2) * qBinom (2 * N) r (q ^ 2)) =
          ∑ j ∈ (Finset.range (2 * N + 1)).image (fun x : ℕ => x + 2),
            zp ((j : ℤ) - (N + 1 : ℕ)) * q ^ (((j : ℤ) - (N + 1 : ℕ)).natAbs ^ 2) *
              ((q ^ 2) ^ (2 * (N + 1) - j) * qBinomZ (2 * N) ((j : ℤ) - 2) (q ^ 2)) := by
        rw [Finset.sum_image (by intro a _ b _ hab; dsimp at hab; omega)]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrb := Finset.mem_range.mp hr
        have hqb : qBinomZ (2 * N) (((r + 2 : ℕ) : ℤ) - 2) (q ^ 2) = qBinom (2 * N) r (q ^ 2) := by
          unfold qBinomZ; rw [if_neg (by omega)]; congr 1; omega
        rw [hqb, show ((r + 2 : ℕ) : ℤ) - (N + 1 : ℕ) = ((r : ℤ) - N) + 1 by push_cast; ring]
        rw [show z * q ^ (2 * N + 1) * (zp ((r : ℤ) - N) * q ^ (((r : ℤ) - N).natAbs ^ 2) * qBinom (2 * N) r (q ^ 2)) =
          (z * zp ((r : ℤ) - N)) * (q ^ (2 * N + 1) * q ^ (((r : ℤ) - N).natAbs ^ 2)) * qBinom (2 * N) r (q ^ 2) by ring]
        rw [hzp_add1, ← pow_add, ← pow_mul]
        have hexp : 2 * N + 1 + ((r : ℤ) - N).natAbs ^ 2 = (((r : ℤ) - N) + 1).natAbs ^ 2 + 2 * (2 * (N + 1) - (r + 2)) := by
          zify
          rw [show ((2 * (N + 1) - (r + 2) : ℕ) : ℤ) = 2 * N - r by omega, sq_abs, sq_abs]
          ring
        rw [hexp, pow_add]; ring
      rw [hre]
      refine Finset.sum_subset (by
        intro j hj; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hj
        dsimp only [S]; simp only [Finset.mem_range] at hr ⊢; omega) ?_
      intro j hj hnot
      simp only [S, Finset.mem_range, Finset.mem_image, not_exists, not_and] at hj hnot
      have hz0 : qBinomZ (2 * N) ((j : ℤ) - 2) (q ^ 2) = 0 := by
        by_cases hj2 : j < 2
        · exact qBinomZ_of_neg (by omega)
        · exfalso; exact hnot (j - 2) (by omega) (by omega)
      rw [hz0]; ring
    have hsum2 : ∑ r ∈ Finset.range (2 * N + 1),
          zInv * q ^ (2 * N + 1) * (zp ((r : ℤ) - N) * q ^ (((r : ℤ) - N).natAbs ^ 2) * qBinom (2 * N) r (q ^ 2)) =
        ∑ r ∈ S, zp ((r : ℤ) - (N + 1 : ℕ)) * q ^ (((r : ℤ) - (N + 1 : ℕ)).natAbs ^ 2) *
          ((q ^ 2) ^ r * qBinomZ (2 * N) (r : ℤ) (q ^ 2)) := by
      have hre : ∑ r ∈ Finset.range (2 * N + 1),
            zInv * q ^ (2 * N + 1) * (zp ((r : ℤ) - N) * q ^ (((r : ℤ) - N).natAbs ^ 2) * qBinom (2 * N) r (q ^ 2)) =
          ∑ j ∈ Finset.range (2 * N + 1),
            zp ((j : ℤ) - (N + 1 : ℕ)) * q ^ (((j : ℤ) - (N + 1 : ℕ)).natAbs ^ 2) *
              ((q ^ 2) ^ j * qBinomZ (2 * N) (j : ℤ) (q ^ 2)) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        have hqb : qBinomZ (2 * N) (r : ℤ) (q ^ 2) = qBinom (2 * N) r (q ^ 2) := by
          unfold qBinomZ; rw [if_neg (by omega)]; simp
        rw [hqb, show (r : ℤ) - (N + 1 : ℕ) = ((r : ℤ) - N) - 1 by push_cast; ring]
        rw [show zInv * q ^ (2 * N + 1) * (zp ((r : ℤ) - N) * q ^ (((r : ℤ) - N).natAbs ^ 2) * qBinom (2 * N) r (q ^ 2)) =
          (zInv * zp ((r : ℤ) - N)) * (q ^ (2 * N + 1) * q ^ (((r : ℤ) - N).natAbs ^ 2)) * qBinom (2 * N) r (q ^ 2) by ring]
        rw [hzp_sub1, ← pow_add, ← pow_mul]
        have hexp : 2 * N + 1 + ((r : ℤ) - N).natAbs ^ 2 = (((r : ℤ) - N) - 1).natAbs ^ 2 + 2 * r := by
          zify
          rw [sq_abs, sq_abs]
          ring
        rw [hexp, pow_add]; ring

      rw [hre]
      refine Finset.sum_subset (by intro j hj; simp only [S, Finset.mem_range] at hj ⊢; omega) ?_
      intro j hj hnot
      simp only [S, Finset.mem_range] at hj hnot
      rw [qBinomZ_of_gt (by omega)]; ring
    rw [hsum0, hsum1, hsum2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrb : r ≤ 2 * (N + 1) := by simp only [S, Finset.mem_range] at hr; omega
    rw [qBinomZ_cauchy_step ht0 N r hrb]
    ring


-- ========== Part 3 ==========


/-! Part 2b: Generalized Shifted Finite JTP, X-adic Limit, and the 4 Theta Identities -/

/-- For `b ≤ a` and any `k : ℤ`, `a * k ^ 2 + b * k ≥ 0`. -/
lemma quad_nonneg {a b : ℕ} (hba : b ≤ a) (k : ℤ) :
    0 ≤ (a : ℤ) * k ^ 2 + (b : ℤ) * k := by
  have h1 : |k| ≤ k ^ 2 := by
    rcases le_or_gt 0 k with hk | hk
    · rw [abs_of_nonneg hk]
      have : 0 ≤ k * (k - 1) := by
        rcases eq_or_lt_of_le hk with rfl | hpos
        · simp
        · exact mul_nonneg hk (by omega)
      nlinarith
    · rw [abs_of_neg hk]
      have : 0 ≤ (-k) * (-k - 1) := mul_nonneg (by omega) (by omega)
      nlinarith
  have h2 : -(b : ℤ) * |k| ≤ (b : ℤ) * k := by
    have : -|k| ≤ k := neg_abs_le k
    nlinarith
  have h3 : (b : ℤ) * |k| ≤ (a : ℤ) * k ^ 2 := by
    have hba' : (b : ℤ) ≤ (a : ℤ) := by exact_mod_cast hba
    have hka : (0 : ℤ) ≤ |k| := abs_nonneg k
    calc (b : ℤ) * |k| ≤ (a : ℤ) * |k| := mul_le_mul_of_nonneg_right hba' hka
      _ ≤ (a : ℤ) * k ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
  linarith

/-- Shifted finite JTP in any commutative ring with a ring hom from `PowerSeries ℤ`. -/
lemma finite_jtp_shift_ring {R : Type*} [CommRing R] (φ : PowerSeries ℤ →+* R)
    {a b : ℕ} (ha : 1 ≤ a) (hba : b ≤ a) (z zInv : R) (hz : z * zInv = 1) (N : ℕ) :
    ∏ n ∈ Finset.Icc 1 N,
      (1 + z * φ (PowerSeries.X ^ (a * (2 * n - 1) + b))) *
      (1 + zInv * φ (PowerSeries.X ^ (a * (2 * n - 1) - b))) =
    ∑ r ∈ Finset.range (2 * N + 1),
      (if N ≤ r then z ^ (r - N) else zInv ^ (N - r)) *
        φ (PowerSeries.X ^ (((a : ℤ) * ((r : ℤ) - N) ^ 2 + (b : ℤ) * ((r : ℤ) - N)).toNat) *
           qBinom (2 * N) r (PowerSeries.X ^ (2 * a))) := by
  have ht0 : ((PowerSeries.X : PowerSeries ℤ) ^ (2 * a)).coeff 0 = 0 := by
    rw [PowerSeries.coeff_X_pow]; simp [show 0 ≠ 2 * a by omega]
  let zp : ℤ → R := fun k => if 0 ≤ k then z ^ k.toNat else zInv ^ (-k).toNat
  let e : ℤ → ℕ := fun k => ((a : ℤ) * k ^ 2 + (b : ℤ) * k).toNat
  have he_cast : ∀ k : ℤ, (e k : ℤ) = (a : ℤ) * k ^ 2 + (b : ℤ) * k := fun k =>
    Int.toNat_of_nonneg (quad_nonneg hba k)
  have hzp_eq : ∀ (M r : ℕ),
      (if M ≤ r then z ^ (r - M) else zInv ^ (M - r)) = zp ((r : ℤ) - M) := by
    intro M r; dsimp only [zp]
    by_cases h : M ≤ r
    · rw [if_pos h, if_pos (by omega)]; congr 1; omega
    · rw [if_neg h, if_neg (by omega)]; congr 1; omega
  have hzp_add1 : ∀ k : ℤ, z * zp k = zp (k + 1) := by
    intro k; dsimp only [zp]
    by_cases hk : 0 ≤ k
    · rw [if_pos hk, if_pos (by omega), show (k + 1).toNat = k.toNat + 1 by omega, pow_succ']
    · by_cases hk1 : k = -1
      · subst hk1; simp [hz]
      · rw [if_neg hk, if_neg (by omega)]
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (-k).toNat ≠ 0)
        rw [show (-(k + 1)).toNat = m by omega, hm, pow_succ', ← mul_assoc, hz, one_mul]
  have hzp_sub1 : ∀ k : ℤ, zInv * zp k = zp (k - 1) := by
    intro k; dsimp only [zp]
    by_cases hk : 0 < k
    · rw [if_pos (by omega), if_pos (by omega)]
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k.toNat ≠ 0)
      rw [show (k - 1).toNat = m by omega, hm, pow_succ', ← mul_assoc, mul_comm zInv z, hz, one_mul]
    · by_cases hk0 : k = 0
      · subst hk0; simp
      · rw [if_neg (by omega), if_neg (by omega), show (-(k - 1)).toNat = (-k).toNat + 1 by omega, pow_succ']
  induction N with
  | zero =>
    simp [qBinom, map_one]
  | succ N ih =>
    have hsplit : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.prod_insert (by simp), ih]
    have hfac : (1 + z * φ (PowerSeries.X ^ (a * (2 * (N + 1) - 1) + b))) *
        (1 + zInv * φ (PowerSeries.X ^ (a * (2 * (N + 1) - 1) - b))) =
        φ (1 + (PowerSeries.X ^ (2 * a)) ^ (2 * N + 1)) +
        z * φ (PowerSeries.X ^ (a * (2 * N + 1) + b)) +
        zInv * φ (PowerSeries.X ^ (a * (2 * N + 1) - b)) := by
      rw [show 2 * (N + 1) - 1 = 2 * N + 1 by omega]
      rw [map_add, map_one]
      have hmulX : φ (PowerSeries.X ^ (a * (2 * N + 1) + b)) *
          φ (PowerSeries.X ^ (a * (2 * N + 1) - b)) =
          φ ((PowerSeries.X ^ (2 * a)) ^ (2 * N + 1)) := by
        rw [← map_mul, ← pow_add, ← pow_mul]
        congr 2
        have hb1 : b ≤ a * (2 * N + 1) := le_trans hba (Nat.le_mul_of_pos_right a (by omega))
        zify [hb1]; ring
      calc (1 + z * φ (PowerSeries.X ^ (a * (2 * N + 1) + b))) *
            (1 + zInv * φ (PowerSeries.X ^ (a * (2 * N + 1) - b)))
          = 1 + (z * zInv) * (φ (PowerSeries.X ^ (a * (2 * N + 1) + b)) *
              φ (PowerSeries.X ^ (a * (2 * N + 1) - b))) +
            z * φ (PowerSeries.X ^ (a * (2 * N + 1) + b)) +
            zInv * φ (PowerSeries.X ^ (a * (2 * N + 1) - b)) := by ring
        _ = 1 + φ ((PowerSeries.X ^ (2 * a)) ^ (2 * N + 1)) +
            z * φ (PowerSeries.X ^ (a * (2 * N + 1) + b)) +
            zInv * φ (PowerSeries.X ^ (a * (2 * N + 1) - b)) := by rw [hz, one_mul, hmulX]
    rw [hfac]
    have hlhs : ∑ r ∈ Finset.range (2 * N + 1),
          (if N ≤ r then z ^ (r - N) else zInv ^ (N - r)) *
            φ (PowerSeries.X ^ (e ((r : ℤ) - N)) * qBinom (2 * N) r (PowerSeries.X ^ (2 * a))) =
        ∑ r ∈ Finset.range (2 * N + 1),
          zp ((r : ℤ) - N) *
            φ (PowerSeries.X ^ (e ((r : ℤ) - N)) * qBinom (2 * N) r (PowerSeries.X ^ (2 * a))) :=
      Finset.sum_congr rfl fun r _ => by rw [hzp_eq]
    have hrhs : ∑ r ∈ Finset.range (2 * (N + 1) + 1),
          (if N + 1 ≤ r then z ^ (r - (N + 1)) else zInv ^ (N + 1 - r)) *
            φ (PowerSeries.X ^ (e ((r : ℤ) - (N + 1 : ℕ))) * qBinom (2 * (N + 1)) r (PowerSeries.X ^ (2 * a))) =
        ∑ r ∈ Finset.range (2 * (N + 1) + 1),
          zp ((r : ℤ) - (N + 1 : ℕ)) *
            φ (PowerSeries.X ^ (e ((r : ℤ) - (N + 1 : ℕ))) * qBinom (2 * (N + 1)) r (PowerSeries.X ^ (2 * a))) :=
      Finset.sum_congr rfl fun r _ => by rw [hzp_eq]
    change (φ (1 + (PowerSeries.X ^ (2 * a)) ^ (2 * N + 1)) +
        z * φ (PowerSeries.X ^ (a * (2 * N + 1) + b)) +
        zInv * φ (PowerSeries.X ^ (a * (2 * N + 1) - b))) *
        ∑ r ∈ Finset.range (2 * N + 1),
          (if N ≤ r then z ^ (r - N) else zInv ^ (N - r)) *
            φ (PowerSeries.X ^ (e ((r : ℤ) - N)) * qBinom (2 * N) r (PowerSeries.X ^ (2 * a))) =
        ∑ r ∈ Finset.range (2 * (N + 1) + 1),
          (if N + 1 ≤ r then z ^ (r - (N + 1)) else zInv ^ (N + 1 - r)) *
            φ (PowerSeries.X ^ (e ((r : ℤ) - (N + 1 : ℕ))) * qBinom (2 * (N + 1)) r (PowerSeries.X ^ (2 * a)))
    rw [hlhs, hrhs, add_mul, add_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    let S := Finset.range (2 * (N + 1) + 1)
    let t : PowerSeries ℤ := PowerSeries.X ^ (2 * a)
    have hsum0 : ∑ r ∈ Finset.range (2 * N + 1),
          φ (1 + t ^ (2 * N + 1)) * (zp ((r : ℤ) - N) * φ (PowerSeries.X ^ (e ((r : ℤ) - N)) * qBinom (2 * N) r t)) =
        ∑ r ∈ S, zp ((r : ℤ) - (N + 1 : ℕ)) *
          φ (PowerSeries.X ^ (e ((r : ℤ) - (N + 1 : ℕ))) * ((1 + t ^ (2 * N + 1)) * qBinomZ (2 * N) ((r : ℤ) - 1) t)) := by
      have hre : ∑ r ∈ Finset.range (2 * N + 1),
            φ (1 + t ^ (2 * N + 1)) * (zp ((r : ℤ) - N) * φ (PowerSeries.X ^ (e ((r : ℤ) - N)) * qBinom (2 * N) r t)) =
          ∑ j ∈ (Finset.range (2 * N + 1)).image (fun x : ℕ => x + 1),
            zp ((j : ℤ) - (N + 1 : ℕ)) *
              φ (PowerSeries.X ^ (e ((j : ℤ) - (N + 1 : ℕ))) * ((1 + t ^ (2 * N + 1)) * qBinomZ (2 * N) ((j : ℤ) - 1) t)) := by
        rw [Finset.sum_image (by intro x _ y _ hxy; dsimp at hxy; omega)]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hsub : ((r + 1 : ℕ) : ℤ) - (N + 1 : ℕ) = (r : ℤ) - N := by push_cast; ring
        have hqb : qBinomZ (2 * N) (((r + 1 : ℕ) : ℤ) - 1) t = qBinom (2 * N) r t := by
          unfold qBinomZ; rw [if_neg (by omega)]; congr 1; omega
        rw [hsub, hqb]
        rw [show φ (1 + t ^ (2 * N + 1)) * (zp ((r : ℤ) - N) * φ (PowerSeries.X ^ (e ((r : ℤ) - N)) * qBinom (2 * N) r t)) =
          zp ((r : ℤ) - N) * (φ (1 + t ^ (2 * N + 1)) * φ (PowerSeries.X ^ (e ((r : ℤ) - N)) * qBinom (2 * N) r t)) by ring]
        rw [← map_mul]; congr 2; ring
      rw [hre]
      refine Finset.sum_subset (by
        intro j hj; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hj
        dsimp only [S]; simp only [Finset.mem_range] at hr ⊢; omega) ?_
      intro j hj hnot
      simp only [S, Finset.mem_range, Finset.mem_image, not_exists, not_and] at hj hnot
      have hz0 : qBinomZ (2 * N) ((j : ℤ) - 1) t = 0 := by
        by_cases hj0 : j = 0
        · subst hj0; exact qBinomZ_of_neg (by omega)
        · exact qBinomZ_of_gt (by by_contra hle; exact hnot (j - 1) (by omega) (by omega))
      rw [hz0, mul_zero, mul_zero, map_zero, mul_zero]
    have hsum1 : ∑ r ∈ Finset.range (2 * N + 1),
          z * φ (PowerSeries.X ^ (a * (2 * N + 1) + b)) *
            (zp ((r : ℤ) - N) * φ (PowerSeries.X ^ (e ((r : ℤ) - N)) * qBinom (2 * N) r t)) =
        ∑ r ∈ S, zp ((r : ℤ) - (N + 1 : ℕ)) *
          φ (PowerSeries.X ^ (e ((r : ℤ) - (N + 1 : ℕ))) * (t ^ (2 * (N + 1) - r) * qBinomZ (2 * N) ((r : ℤ) - 2) t)) := by
      have hre : ∑ r ∈ Finset.range (2 * N + 1),
            z * φ (PowerSeries.X ^ (a * (2 * N + 1) + b)) *
              (zp ((r : ℤ) - N) * φ (PowerSeries.X ^ (e ((r : ℤ) - N)) * qBinom (2 * N) r t)) =
          ∑ j ∈ (Finset.range (2 * N + 1)).image (fun x : ℕ => x + 2),
            zp ((j : ℤ) - (N + 1 : ℕ)) *
              φ (PowerSeries.X ^ (e ((j : ℤ) - (N + 1 : ℕ))) * (t ^ (2 * (N + 1) - j) * qBinomZ (2 * N) ((j : ℤ) - 2) t)) := by
        rw [Finset.sum_image (by intro x _ y _ hxy; dsimp at hxy; omega)]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrb := Finset.mem_range.mp hr
        have hqb : qBinomZ (2 * N) (((r + 2 : ℕ) : ℤ) - 2) t = qBinom (2 * N) r t := by
          unfold qBinomZ; rw [if_neg (by omega)]; congr 1; omega
        rw [hqb, show ((r + 2 : ℕ) : ℤ) - (N + 1 : ℕ) = ((r : ℤ) - N) + 1 by push_cast; ring]
        rw [show z * φ (PowerSeries.X ^ (a * (2 * N + 1) + b)) *
            (zp ((r : ℤ) - N) * φ (PowerSeries.X ^ (e ((r : ℤ) - N)) * qBinom (2 * N) r t)) =
          (z * zp ((r : ℤ) - N)) * (φ (PowerSeries.X ^ (a * (2 * N + 1) + b)) *
            φ (PowerSeries.X ^ (e ((r : ℤ) - N)) * qBinom (2 * N) r t)) by ring]
        rw [hzp_add1, ← map_mul]
        congr 2
        dsimp only [t]
        rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_mul, ← pow_add]
        congr 2
        have hexp : a * (2 * N + 1) + b + e ((r : ℤ) - N) =
            e (((r : ℤ) - N) + 1) + 2 * a * (2 * (N + 1) - (r + 2)) := by
          zify
          rw [he_cast, he_cast, show ((2 * (N + 1) - (r + 2) : ℕ) : ℤ) = 2 * N - r by omega]
          ring
        exact hexp
      rw [hre]
      refine Finset.sum_subset (by
        intro j hj; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hj
        dsimp only [S]; simp only [Finset.mem_range] at hr ⊢; omega) ?_
      intro j hj hnot
      simp only [S, Finset.mem_range, Finset.mem_image, not_exists, not_and] at hj hnot
      have hz0 : qBinomZ (2 * N) ((j : ℤ) - 2) t = 0 := by
        by_cases hj2 : j < 2
        · exact qBinomZ_of_neg (by omega)
        · exfalso; exact hnot (j - 2) (by omega) (by omega)
      rw [hz0, mul_zero, mul_zero, map_zero, mul_zero]
    have hsum2 : ∑ r ∈ Finset.range (2 * N + 1),
          zInv * φ (PowerSeries.X ^ (a * (2 * N + 1) - b)) *
            (zp ((r : ℤ) - N) * φ (PowerSeries.X ^ (e ((r : ℤ) - N)) * qBinom (2 * N) r t)) =
        ∑ r ∈ S, zp ((r : ℤ) - (N + 1 : ℕ)) *
          φ (PowerSeries.X ^ (e ((r : ℤ) - (N + 1 : ℕ))) * (t ^ r * qBinomZ (2 * N) (r : ℤ) t)) := by
      have hre : ∑ r ∈ Finset.range (2 * N + 1),
            zInv * φ (PowerSeries.X ^ (a * (2 * N + 1) - b)) *
              (zp ((r : ℤ) - N) * φ (PowerSeries.X ^ (e ((r : ℤ) - N)) * qBinom (2 * N) r t)) =
          ∑ j ∈ Finset.range (2 * N + 1),
            zp ((j : ℤ) - (N + 1 : ℕ)) *
              φ (PowerSeries.X ^ (e ((j : ℤ) - (N + 1 : ℕ))) * (t ^ j * qBinomZ (2 * N) (j : ℤ) t)) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        have hqb : qBinomZ (2 * N) (r : ℤ) t = qBinom (2 * N) r t := by
          unfold qBinomZ; rw [if_neg (by omega)]; simp
        rw [hqb, show (r : ℤ) - (N + 1 : ℕ) = ((r : ℤ) - N) - 1 by push_cast; ring]
        rw [show zInv * φ (PowerSeries.X ^ (a * (2 * N + 1) - b)) *
            (zp ((r : ℤ) - N) * φ (PowerSeries.X ^ (e ((r : ℤ) - N)) * qBinom (2 * N) r t)) =
          (zInv * zp ((r : ℤ) - N)) * (φ (PowerSeries.X ^ (a * (2 * N + 1) - b)) *
            φ (PowerSeries.X ^ (e ((r : ℤ) - N)) * qBinom (2 * N) r t)) by ring]
        rw [hzp_sub1, ← map_mul]
        congr 2
        dsimp only [t]
        rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_mul, ← pow_add]
        congr 2
        have hb1 : b ≤ a * (2 * N + 1) := le_trans hba (Nat.le_mul_of_pos_right a (by omega))
        have hexp : a * (2 * N + 1) - b + e ((r : ℤ) - N) =
            e (((r : ℤ) - N) - 1) + 2 * a * r := by
          zify [hb1]
          rw [he_cast, he_cast]
          ring
        exact hexp
      rw [hre]
      refine Finset.sum_subset (by intro j hj; dsimp only [S]; simp only [Finset.mem_range] at hj ⊢; omega) ?_
      intro j hj hnot
      simp only [S, Finset.mem_range] at hj hnot
      rw [qBinomZ_of_gt (by omega), mul_zero, mul_zero, map_zero, mul_zero]
    rw [hsum0, hsum1, hsum2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrb : r ≤ 2 * (N + 1) := by simp only [S, Finset.mem_range] at hr; omega
    rw [← mul_add, ← mul_add, ← map_add, ← map_add, ← mul_add, ← mul_add]
    congr 2
    rw [qBinomZ_cauchy_step ht0 N r hrb]; ring

/-! X-adic truncation helpers -/

lemma coeff_mul_congr {d : ℕ} {p₁ p₂ q₁ q₂ : PowerSeries ℤ}
    (hp : ∀ j ≤ d, p₁.coeff j = p₂.coeff j)
    (hq : ∀ j ≤ d, q₁.coeff j = q₂.coeff j) :
    ∀ j ≤ d, (p₁ * q₁).coeff j = (p₂ * q₂).coeff j := by
  intro j hj
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun xy hxy => ?_
  have hsum := Finset.mem_antidiagonal.mp hxy
  rw [hp xy.1 (by omega), hq xy.2 (by omega)]

lemma coeff_cancel_of_coeff_zero_eq_one {d : ℕ} {u p q : PowerSeries ℤ}
    (hu0 : u.coeff 0 = 1)
    (h : ∀ j ≤ d, (p * u).coeff j = (q * u).coeff j) :
    ∀ j ≤ d, p.coeff j = q.coeff j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have hmul := h j hj
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul] at hmul
    have hsplit : ∀ f : PowerSeries ℤ,
        ∑ xy ∈ Finset.antidiagonal j, f.coeff xy.1 * u.coeff xy.2 =
          f.coeff j * u.coeff 0 +
          ∑ xy ∈ (Finset.antidiagonal j).erase (j, 0), f.coeff xy.1 * u.coeff xy.2 := fun f =>
      (Finset.add_sum_erase (Finset.antidiagonal j) (fun xy : ℕ × ℕ => f.coeff xy.1 * u.coeff xy.2)
        (a := (j, 0)) (Finset.mem_antidiagonal.mpr (add_zero j))).symm
    rw [hsplit p, hsplit q, hu0, mul_one, mul_one] at hmul
    have hrest : ∑ xy ∈ (Finset.antidiagonal j).erase (j, 0), p.coeff xy.1 * u.coeff xy.2 =
        ∑ xy ∈ (Finset.antidiagonal j).erase (j, 0), q.coeff xy.1 * u.coeff xy.2 := by
      refine Finset.sum_congr rfl fun xy hxy => ?_
      have hne : xy ≠ (j, 0) := (Finset.mem_erase.mp hxy).1
      have hsum : xy.1 + xy.2 = j := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hxy).2
      have hlt : xy.1 < j := by
        by_contra hge
        have h1 : xy.1 = j := by omega
        have h2 : xy.2 = 0 := by omega
        exact hne (Prod.ext h1 h2)
      rw [ih xy.1 hlt (by omega)]
    linarith

lemma fkTrunc_mul_qBinom {a m r : ℕ} (hr : r ≤ m) :
    qBinom m r (PowerSeries.X ^ a) * fkTrunc a r * fkTrunc a (m - r) = fkTrunc a m := by
  have h1 := qBinom_prod m r (PowerSeries.X ^ a) hr
  have hfk : ∀ n : ℕ, fkTrunc a n = ∏ i ∈ Finset.Icc 1 n, (1 - (PowerSeries.X ^ a) ^ i) := by
    intro n; unfold fkTrunc
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul]
  rw [hfk r, hfk (m - r), hfk m, h1]
  have hsplit : Finset.Icc 1 m = Finset.Icc 1 (m - r) ∪ (Finset.Icc 1 r).image (fun i => m - r + i) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hx
      by_cases hle : x ≤ m - r
      · left; exact ⟨hx.1, hle⟩
      · right; exact ⟨x - (m - r), ⟨by omega, by omega⟩, by omega⟩
    · rintro (⟨h1, h2⟩ | ⟨y, ⟨h1, h2⟩, rfl⟩) <;> omega
  have hdisj : Disjoint (Finset.Icc 1 (m - r)) ((Finset.Icc 1 r).image (fun i => m - r + i)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Icc, Finset.mem_image] at hx1 hx2
    obtain ⟨y, ⟨hy1, _⟩, rfl⟩ := hx2; omega
  rw [hsplit, Finset.prod_union hdisj, Finset.prod_image (by intro x _ y _ hxy; dsimp at hxy; omega)]
  ring

lemma qBinom_mul_fk_coeff_eq {a d m r : ℕ} (ha : 1 ≤ a)
    (hr : r ≤ m) (hr1 : d ≤ r) (hr2 : d ≤ m - r) :
    ∀ j ≤ d, (qBinom m r (PowerSeries.X ^ a) * fk a).coeff j = (1 : PowerSeries ℤ).coeff j := by
  have hm : d ≤ m := by omega
  have hmul : ∀ j ≤ d, (qBinom m r (PowerSeries.X ^ a) * fk a * fk a).coeff j =
      ((1 : PowerSeries ℤ) * fk a).coeff j := by
    intro j hj
    rw [one_mul]
    have hstep1 : (qBinom m r (PowerSeries.X ^ a) * fk a * fk a).coeff j =
        (qBinom m r (PowerSeries.X ^ a) * fkTrunc a r * fkTrunc a (m - r)).coeff j := by
      have hA := coeff_mul_congr (d := d)
        (p₁ := qBinom m r (PowerSeries.X ^ a)) (p₂ := qBinom m r (PowerSeries.X ^ a))
        (q₁ := fk a) (q₂ := fkTrunc a r)
        (fun _ _ => rfl)
        (fun i hi => fk_coeff_eq_trunc (k := a) (d := i) (N := r) ha (by omega))
      have hB := coeff_mul_congr (d := d)
        (q₁ := fk a) (q₂ := fkTrunc a (m - r)) hA
        (fun i hi => fk_coeff_eq_trunc (k := a) (d := i) (N := m - r) ha (by omega))
      exact hB j hj
    rw [hstep1, fkTrunc_mul_qBinom hr]
    exact (fk_coeff_eq_trunc (k := a) (d := j) (N := m) ha (by omega)).symm
  have hfk0 : (fk a).coeff 0 = 1 := by
    rw [fk_coeff_eq_trunc (k := a) (d := 0) (N := 0) ha (le_refl 0)]
    simp [fkTrunc]
  exact coeff_cancel_of_coeff_zero_eq_one hfk0 hmul

lemma coeff_X_pow_mul_eq_zero_of_lt {n d : ℕ} (h : d < n) (p : PowerSeries ℤ) :
    ((PowerSeries.X : PowerSeries ℤ) ^ n * p).coeff d = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun xy hxy => ?_
  have hsum := Finset.mem_antidiagonal.mp hxy
  rw [PowerSeries.coeff_X_pow]
  have hne : xy.1 ≠ n := by omega
  simp [hne]

lemma substPow_injective {k : ℕ} (hk : 0 < k) : Function.Injective (substPow k) := by
  intro p q hpq
  ext d
  have h := congr_arg (fun f : PowerSeries ℤ => f.coeff (k * d)) hpq
  simpa [substPow_coeff_mul hk] using h

/-! Definitions of the 4 theta series -/

/-- `φ(-q) = ∑_{n ∈ ℤ} (-1)^n q^(n^2) = 1 + 2 ∑_{k ≥ 1} (-1)^k q^(k^2)`. -/
noncomputable def phiNeg : PowerSeries ℤ :=
  PowerSeries.mk fun d =>
    (if d = 0 then 1 else 0) +
    ∑ k ∈ Finset.Icc 1 d, if k * k = d then 2 * (-1 : ℤ) ^ k else 0

/-- `ψ(q) = ∑_{k ≥ 0} q^(k(k+1)/2)`. -/
noncomputable def psi : PowerSeries ℤ :=
  PowerSeries.mk fun d =>
    ∑ k ∈ Finset.range (d + 1), if k * (k + 1) / 2 = d then 1 else 0

/-- `ψ₀(q) = ∑_{k ∈ ℤ} q^(k(3k+1)/2)`. -/
noncomputable def psi0 : PowerSeries ℤ :=
  PowerSeries.mk fun d =>
    (if d = 0 then 1 else 0) +
    ∑ k ∈ Finset.Icc 1 d, (if k * (3 * k + 1) / 2 = d then 1 else 0) +
    ∑ k ∈ Finset.Icc 1 d, (if k * (3 * k - 1) / 2 = d then 1 else 0)

/-- `jacobiCube(q) = ∑_{k ≥ 0} (-1)^k (2k+1) q^(k(k+1)/2)`. -/
noncomputable def jacobiCube : PowerSeries ℤ :=
  PowerSeries.mk fun d =>
    ∑ k ∈ Finset.range (d + 1), if k * (k + 1) / 2 = d then (-1 : ℤ) ^ k * (2 * (k : ℤ) + 1) else 0

/-! Identity (I3): `fk 1 ^ 2 = fk 2 * phiNeg` -/

lemma fk1_sq_eq_fk2_mul_phiNeg : fk 1 ^ 2 = fk 2 * phiNeg := by
  ext d
  let N := 2 * d + 2
  have hjtp := finite_jtp_shift_ring (RingHom.id (PowerSeries ℤ))
    (a := 1) (b := 0) (by omega) (by omega) (-1 : PowerSeries ℤ) (-1) (by ring) N
  simp only [RingHom.id_apply] at hjtp
  -- Multiply both sides by fk 2 ^ 2
  have hmul : (∏ n ∈ Finset.Icc 1 N,
        (1 + (-1 : PowerSeries ℤ) * PowerSeries.X ^ (1 * (2 * n - 1) + 0)) *
        (1 + (-1 : PowerSeries ℤ) * PowerSeries.X ^ (1 * (2 * n - 1) - 0))) * (fk 2 ^ 2) =
      (∑ r ∈ Finset.range (2 * N + 1),
        (if N ≤ r then (-1 : PowerSeries ℤ) ^ (r - N) else (-1 : PowerSeries ℤ) ^ (N - r)) *
          (PowerSeries.X ^ (((1 : ℤ) * ((r : ℤ) - N) ^ 2 + (0 : ℤ) * ((r : ℤ) - N)).toNat) *
            qBinom (2 * N) r (PowerSeries.X ^ (2 * 1)))) * (fk 2 ^ 2) :=
    congr_arg (· * fk 2 ^ 2) hjtp
  have hcoeff := congr_arg (fun f : PowerSeries ℤ => f.coeff d) hmul
  -- Evaluate LHS at coeff d: equals (fk 1 ^ 2).coeff d
  have hlhs : ((∏ n ∈ Finset.Icc 1 N,
        (1 + (-1 : PowerSeries ℤ) * PowerSeries.X ^ (1 * (2 * n - 1) + 0)) *
        (1 + (-1 : PowerSeries ℤ) * PowerSeries.X ^ (1 * (2 * n - 1) - 0))) * (fk 2 ^ 2)).coeff d =
      (fk 1 ^ 2).coeff d := by
    have hprod_eq : (∏ n ∈ Finset.Icc 1 N,
          (1 + (-1 : PowerSeries ℤ) * PowerSeries.X ^ (1 * (2 * n - 1) + 0)) *
          (1 + (-1 : PowerSeries ℤ) * PowerSeries.X ^ (1 * (2 * n - 1) - 0))) * (fkTrunc 2 N ^ 2) =
        fkTrunc 1 (2 * N) ^ 2 := by
      unfold fkTrunc
      have hsq : ∏ n ∈ Finset.Icc 1 N,
            (1 + (-1 : PowerSeries ℤ) * PowerSeries.X ^ (1 * (2 * n - 1) + 0)) *
            (1 + (-1 : PowerSeries ℤ) * PowerSeries.X ^ (1 * (2 * n - 1) - 0)) =
          (∏ n ∈ Finset.Icc 1 N, (1 - PowerSeries.X ^ (2 * n - 1))) ^ 2 := by
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun n _ => by simp [sq]; ring
      rw [hsq, ← mul_pow]
      congr 1
      rw [← Finset.prod_mul_distrib]
      -- Split Icc 1 (2*N) into odds and evens
      have hsplit : Finset.Icc 1 (2 * N) =
          (Finset.Icc 1 N).image (fun n => 2 * n - 1) ∪ (Finset.Icc 1 N).image (fun n => 2 * n) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
        constructor
        · intro hx
          rcases Nat.even_or_odd x with ⟨m, hm⟩ | ⟨m, hm⟩
          · right; exact ⟨m, ⟨by omega, by omega⟩, by omega⟩
          · left; exact ⟨m + 1, ⟨by omega, by omega⟩, by omega⟩
        · rintro (⟨n, ⟨h1, h2⟩, rfl⟩ | ⟨n, ⟨h1, h2⟩, rfl⟩) <;> omega
      have hdisj : Disjoint ((Finset.Icc 1 N).image (fun n => 2 * n - 1))
          ((Finset.Icc 1 N).image (fun n => 2 * n)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_image, Finset.mem_Icc] at hx1 hx2
        obtain ⟨a, ⟨ha1, _⟩, rfl⟩ := hx1
        obtain ⟨b, ⟨hb1, _⟩, hb⟩ := hx2
        omega
      rw [hsplit, Finset.prod_union hdisj,
        Finset.prod_image (by intro x hx y hy hxy; simp only [Finset.mem_coe, Finset.mem_Icc] at hx hy; dsimp at hxy; omega),
        Finset.prod_image (by intro x _ y _ hxy; dsimp at hxy; omega),
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun n _ => by simp
    have hfk2_sq : ∀ j ≤ d, (fk 2 ^ 2).coeff j = (fkTrunc 2 N ^ 2).coeff j := by
      rw [sq, sq]
      exact coeff_mul_congr (fun i hi => fk_coeff_eq_trunc (by omega) (by omega))
        (fun i hi => fk_coeff_eq_trunc (by omega) (by omega))
    rw [coeff_mul_congr (d := d) (fun _ _ => rfl) hfk2_sq d (le_refl d), hprod_eq, sq, sq]
    exact (coeff_mul_congr (d := d)
      (fun i hi => fk_coeff_eq_trunc (by omega) (by omega))
      (fun i hi => fk_coeff_eq_trunc (by omega) (by omega)) d (le_refl d)).symm
  -- Evaluate RHS at coeff d: equals (fk 2 * phiNeg).coeff d
  have hrhs : ((∑ r ∈ Finset.range (2 * N + 1),
        (if N ≤ r then (-1 : PowerSeries ℤ) ^ (r - N) else (-1 : PowerSeries ℤ) ^ (N - r)) *
          (PowerSeries.X ^ (((1 : ℤ) * ((r : ℤ) - N) ^ 2 + (0 : ℤ) * ((r : ℤ) - N)).toNat) *
            qBinom (2 * N) r (PowerSeries.X ^ (2 * 1)))) * (fk 2 ^ 2)).coeff d =
      (fk 2 * phiNeg).coeff d := by
    rw [Finset.sum_mul, map_sum]
    have hterm : ∀ r ∈ Finset.range (2 * N + 1),
        ((if N ≤ r then (-1 : PowerSeries ℤ) ^ (r - N) else (-1 : PowerSeries ℤ) ^ (N - r)) *
          (PowerSeries.X ^ (((1 : ℤ) * ((r : ℤ) - N) ^ 2 + (0 : ℤ) * ((r : ℤ) - N)).toNat) *
            qBinom (2 * N) r (PowerSeries.X ^ (2 * 1))) * (fk 2 ^ 2)).coeff d =
        (if ((r : ℤ) - N).natAbs ≤ d then
          (((-1 : ℤ) ^ ((r : ℤ) - N).natAbs : PowerSeries ℤ) *
            PowerSeries.X ^ (((r : ℤ) - N).natAbs ^ 2) * fk 2).coeff d
        else 0) := by
      intro r hr
      have hrb := Finset.mem_range.mp hr
      have hexp : ((1 : ℤ) * ((r : ℤ) - N) ^ 2 + (0 : ℤ) * ((r : ℤ) - N)).toNat = ((r : ℤ) - N).natAbs ^ 2 := by
        zify; rw [one_mul, zero_mul, add_zero, Int.toNat_of_nonneg (sq_nonneg _), sq_abs]
      have hsign : (if N ≤ r then (-1 : PowerSeries ℤ) ^ (r - N) else (-1 : PowerSeries ℤ) ^ (N - r)) =
          (((-1 : ℤ) ^ ((r : ℤ) - N).natAbs : ℤ) : PowerSeries ℤ) := by
        push_cast
        by_cases h : N ≤ r
        · rw [if_pos h]; congr 1; omega
        · rw [if_neg h]; congr 1; omega
      rw [hexp, hsign]
      by_cases hsmall : ((r : ℤ) - N).natAbs ≤ d
      · rw [if_pos hsmall]
        have hr1 : d ≤ r := by omega
        have hr2 : d ≤ 2 * N - r := by omega
        rw [show (((-1 : ℤ) ^ ((r : ℤ) - N).natAbs : ℤ) : PowerSeries ℤ) *
              (PowerSeries.X ^ (((r : ℤ) - N).natAbs ^ 2) * qBinom (2 * N) r (PowerSeries.X ^ (2 * 1))) * (fk 2 ^ 2) =
            ((((-1 : ℤ) ^ ((r : ℤ) - N).natAbs : ℤ) : PowerSeries ℤ) *
              PowerSeries.X ^ (((r : ℤ) - N).natAbs ^ 2) * fk 2) *
              (qBinom (2 * N) r (PowerSeries.X ^ 2) * fk 2) by simp [sq]; ring]
        have hq := qBinom_mul_fk_coeff_eq (a := 2) (d := d) (m := 2 * N) (r := r) (by omega) (by omega) hr1 hr2
        rw [coeff_mul_congr (d := d) (fun _ _ => rfl) hq d (le_refl d), mul_one]
        push_cast; rfl
      · rw [if_neg hsmall]
        rw [show (((-1 : ℤ) ^ ((r : ℤ) - N).natAbs : ℤ) : PowerSeries ℤ) *
              (PowerSeries.X ^ (((r : ℤ) - N).natAbs ^ 2) * qBinom (2 * N) r (PowerSeries.X ^ (2 * 1))) * (fk 2 ^ 2) =
            PowerSeries.X ^ (((r : ℤ) - N).natAbs ^ 2) *
              (((((-1 : ℤ) ^ ((r : ℤ) - N).natAbs : ℤ) : PowerSeries ℤ) *
                qBinom (2 * N) r (PowerSeries.X ^ (2 * 1))) * fk 2 ^ 2) by ring]
        apply coeff_X_pow_mul_eq_zero_of_lt
        have hlt : d < ((r : ℤ) - N).natAbs := by omega
        nlinarith
    rw [Finset.sum_congr rfl hterm]
    -- Reindex the sum over |r - N| ≤ d into r = N and r = N ± k (k = 1..d)
    rw [mul_comm (fk 2) phiNeg]
    have hphi : (phiNeg * fk 2).coeff d =
        ((1 + ∑ k ∈ Finset.Icc 1 d, (2 * (-1 : ℤ) ^ k : PowerSeries ℤ) * PowerSeries.X ^ (k * k)) * fk 2).coeff d := by
      refine coeff_mul_congr (d := d) (fun j hj => ?_) (fun _ _ => rfl) d (le_refl d)
      unfold phiNeg
      rw [PowerSeries.coeff_mk, map_add, PowerSeries.coeff_one, map_sum]
      congr 1
      have hsub : Finset.Icc 1 j ⊆ Finset.Icc 1 d := Finset.Icc_subset_Icc_right hj
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [show (2 * (-1 : ℤ) ^ k : PowerSeries ℤ) * PowerSeries.X ^ (k * k) =
          PowerSeries.C ((2 * (-1 : ℤ) ^ k : ℤ)) * PowerSeries.X ^ (k * k) by simp]
        rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
        by_cases hkk : k * k = j
        · simp [hkk]
        · have : j ≠ k * k := Ne.symm hkk
          simp [hkk, this]
      · intro k hk hnot
        simp only [Finset.mem_Icc] at hk hnot
        rw [show (2 * (-1 : ℤ) ^ k : PowerSeries ℤ) * PowerSeries.X ^ (k * k) =
          PowerSeries.C ((2 * (-1 : ℤ) ^ k : ℤ)) * PowerSeries.X ^ (k * k) by simp]
        rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
        have hjk : j < k := by omega
        have : j < k * k := by nlinarith [hk.1]
        have : j ≠ k * k := by omega
        simp [this]
    rw [hphi, add_mul, one_mul, Finset.sum_mul, map_add, map_sum]
    -- Match the two finite sums
    have hsplit_sum : ∑ r ∈ Finset.range (2 * N + 1),
          (if ((r : ℤ) - N).natAbs ≤ d then
            (((-1 : ℤ) ^ ((r : ℤ) - N).natAbs : PowerSeries ℤ) *
              PowerSeries.X ^ (((r : ℤ) - N).natAbs ^ 2) * fk 2).coeff d
          else 0) =
        ∑ r ∈ Finset.Icc (N - d) (N + d),
          (((-1 : ℤ) ^ ((r : ℤ) - N).natAbs : PowerSeries ℤ) *
            PowerSeries.X ^ (((r : ℤ) - N).natAbs ^ 2) * fk 2).coeff d := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    rw [hsplit_sum]
    have hIcc_split : Finset.Icc (N - d) (N + d) =
        insert N ((Finset.Icc 1 d).image (fun k => N + k) ∪ (Finset.Icc 1 d).image (fun k => N - k)) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hr
        rcases lt_trichotomy r N with hlt | rfl | hgt
        · right; right; exact ⟨N - r, ⟨by omega, by omega⟩, by omega⟩
        · left; rfl
        · right; left; exact ⟨r - N, ⟨by omega, by omega⟩, by omega⟩
      · rintro (rfl | ⟨k, ⟨h1, h2⟩, rfl⟩ | ⟨k, ⟨h1, h2⟩, rfl⟩) <;> omega
    have hN_not_mem : N ∉ (Finset.Icc 1 d).image (fun k => N + k) ∪ (Finset.Icc 1 d).image (fun k => N - k) := by
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, not_or, not_exists, not_and]
      constructor <;> intro k hk <;> omega
    have hdisj2 : Disjoint ((Finset.Icc 1 d).image (fun k => N + k)) ((Finset.Icc 1 d).image (fun k => N - k)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_image, Finset.mem_Icc] at hx1 hx2
      obtain ⟨a, ⟨ha1, _⟩, rfl⟩ := hx1
      obtain ⟨b, ⟨hb1, _⟩, hb⟩ := hx2
      omega
    rw [hIcc_split, Finset.sum_insert hN_not_mem, Finset.sum_union hdisj2,
      Finset.sum_image (by intro x _ y _ hxy; dsimp at hxy; omega),
      Finset.sum_image (by intro x hx y hy hxy; simp only [Finset.mem_coe, Finset.mem_Icc] at hx hy; dsimp at hxy; omega)]
    simp only [sub_self, Int.natAbs_zero, pow_zero, one_mul, zero_pow (by omega : 2 ≠ 0)]
    rw [← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hk2 := (Finset.mem_Icc.mp hk).2
    have h1 : (((N + k : ℕ) : ℤ) - N).natAbs = k := by omega
    have h2 : (((N - k : ℕ) : ℤ) - N).natAbs = k := by omega
    rw [h1, h2, ← map_add]
    congr 1
    push_cast; ring
  rw [← hlhs, hcoeff, hrhs]


-- ========== Part 4 ==========


/-! Identity (I2): `fk 2 ^ 2 = fk 1 * psi` -/

lemma fk2_sq_eq_fk1_mul_psi : fk 2 ^ 2 = fk 1 * psi := by
  apply substPow_injective (k := 2) (by omega)
  rw [substPow_pow (by omega), substPow_mul (by omega),
    substPow_fk (by omega) (by omega), substPow_fk (by omega) (by omega)]
  norm_num
  ext d
  let N := 2 * d + 2
  have hjtp := finite_jtp_shift_ring (RingHom.id (PowerSeries ℤ))
    (a := 1) (b := 1) (by omega) (by omega) (1 : PowerSeries ℤ) 1 (by ring) N
  simp only [RingHom.id_apply] at hjtp
  have hmul : (∏ n ∈ Finset.Icc 1 N,
        (1 + (1 : PowerSeries ℤ) * PowerSeries.X ^ (1 * (2 * n - 1) + 1)) *
        (1 + (1 : PowerSeries ℤ) * PowerSeries.X ^ (1 * (2 * n - 1) - 1))) * (fk 2 ^ 2) =
      (∑ r ∈ Finset.range (2 * N + 1),
        (if N ≤ r then (1 : PowerSeries ℤ) ^ (r - N) else (1 : PowerSeries ℤ) ^ (N - r)) *
          (PowerSeries.X ^ (((1 : ℤ) * ((r : ℤ) - N) ^ 2 + (1 : ℤ) * ((r : ℤ) - N)).toNat) *
            qBinom (2 * N) r (PowerSeries.X ^ (2 * 1)))) * (fk 2 ^ 2) :=
    congr_arg (· * fk 2 ^ 2) hjtp
  have hcoeff := congr_arg (fun f : PowerSeries ℤ => f.coeff d) hmul
  -- LHS coeff d equals 2 * (fk 4 ^ 2).coeff d
  have hlhs : ((∏ n ∈ Finset.Icc 1 N,
        (1 + (1 : PowerSeries ℤ) * PowerSeries.X ^ (1 * (2 * n - 1) + 1)) *
        (1 + (1 : PowerSeries ℤ) * PowerSeries.X ^ (1 * (2 * n - 1) - 1))) * (fk 2 ^ 2)).coeff d =
      2 * (fk 4 ^ 2).coeff d := by
    have hprod_eq : (∏ n ∈ Finset.Icc 1 N,
          (1 + (1 : PowerSeries ℤ) * PowerSeries.X ^ (1 * (2 * n - 1) + 1)) *
          (1 + (1 : PowerSeries ℤ) * PowerSeries.X ^ (1 * (2 * n - 1) - 1))) *
          (fkTrunc 2 N * fkTrunc 2 (N - 1)) =
        2 * (fkTrunc 4 N * fkTrunc 4 (N - 1)) := by
      rw [Finset.prod_mul_distrib]
      have h1 : ∏ n ∈ Finset.Icc 1 N,
            (1 + (1 : PowerSeries ℤ) * PowerSeries.X ^ (1 * (2 * n - 1) + 1)) =
          ∏ n ∈ Finset.Icc 1 N, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (2 * n)) := by
        refine Finset.prod_congr rfl fun n hn => ?_
        have hn1 := (Finset.mem_Icc.mp hn).1
        rw [one_mul, one_mul, show 2 * n - 1 + 1 = 2 * n by omega]
      have h2 : ∏ n ∈ Finset.Icc 1 N,
            (1 + (1 : PowerSeries ℤ) * PowerSeries.X ^ (1 * (2 * n - 1) - 1)) =
          2 * ∏ m ∈ Finset.Icc 1 (N - 1), (1 + (PowerSeries.X : PowerSeries ℤ) ^ (2 * m)) := by
        have hsplit : Finset.Icc 1 N = insert 1 ((Finset.Icc 1 (N - 1)).image (· + 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
          constructor
          · intro hx
            rcases eq_or_lt_of_le hx.1 with rfl | hgt
            · left; rfl
            · right; exact ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
          · rintro (rfl | ⟨m, ⟨h1, h2⟩, rfl⟩) <;> omega
        have hnot : (1 : ℕ) ∉ (Finset.Icc 1 (N - 1)).image (· + 1) := by
          simp only [Finset.mem_image, Finset.mem_Icc, not_exists, not_and]
          intro m hm; omega
        rw [hsplit, Finset.prod_insert hnot,
          Finset.prod_image (by intro x _ y _ hxy; dsimp at hxy; omega)]
        have hbase : (1 + (1 : PowerSeries ℤ) * PowerSeries.X ^ (1 * (2 * 1 - 1) - 1)) = 2 := by
          norm_num
        rw [hbase]
        congr 1
        refine Finset.prod_congr rfl fun m hm => ?_
        rw [one_mul, one_mul, show 2 * (m + 1) - 1 - 1 = 2 * m by omega]
      rw [h1, h2]
      have hpair : ∀ M : ℕ, (∏ n ∈ Finset.Icc 1 M, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (2 * n))) *
          fkTrunc 2 M = fkTrunc 4 M := by
        intro M; unfold fkTrunc; rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun n _ => ?_
        rw [show 4 * n = 2 * n + 2 * n by omega, pow_add]; ring
      calc (∏ n ∈ Finset.Icc 1 N, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (2 * n))) *
            (2 * ∏ m ∈ Finset.Icc 1 (N - 1), (1 + (PowerSeries.X : PowerSeries ℤ) ^ (2 * m))) *
            (fkTrunc 2 N * fkTrunc 2 (N - 1))
          = 2 * (((∏ n ∈ Finset.Icc 1 N, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (2 * n))) * fkTrunc 2 N) *
            ((∏ m ∈ Finset.Icc 1 (N - 1), (1 + (PowerSeries.X : PowerSeries ℤ) ^ (2 * m))) * fkTrunc 2 (N - 1))) := by ring
        _ = 2 * (fkTrunc 4 N * fkTrunc 4 (N - 1)) := by rw [hpair N, hpair (N - 1)]
    have hfk2_sq : ∀ j ≤ d, (fk 2 ^ 2).coeff j = (fkTrunc 2 N * fkTrunc 2 (N - 1)).coeff j := by
      rw [sq]
      exact coeff_mul_congr (fun i hi => fk_coeff_eq_trunc (by omega) (by omega))
        (fun i hi => fk_coeff_eq_trunc (by omega) (by omega))
    rw [coeff_mul_congr (d := d) (fun _ _ => rfl) hfk2_sq d (le_refl d), hprod_eq,
      show (2 : PowerSeries ℤ) * (fkTrunc 4 N * fkTrunc 4 (N - 1)) =
        PowerSeries.C (2 : ℤ) * (fkTrunc 4 N * fkTrunc 4 (N - 1)) by simp,
      PowerSeries.coeff_C_mul]
    congr 1
    rw [sq]
    exact (coeff_mul_congr (d := d)
      (fun i hi => fk_coeff_eq_trunc (by omega) (by omega))
      (fun i hi => fk_coeff_eq_trunc (by omega) (by omega)) d (le_refl d)).symm
  -- RHS coeff d equals 2 * (fk 2 * substPow 2 psi).coeff d
  have hrhs : ((∑ r ∈ Finset.range (2 * N + 1),
        (if N ≤ r then (1 : PowerSeries ℤ) ^ (r - N) else (1 : PowerSeries ℤ) ^ (N - r)) *
          (PowerSeries.X ^ (((1 : ℤ) * ((r : ℤ) - N) ^ 2 + (1 : ℤ) * ((r : ℤ) - N)).toNat) *
            qBinom (2 * N) r (PowerSeries.X ^ (2 * 1)))) * (fk 2 ^ 2)).coeff d =
      2 * (fk 2 * substPow 2 psi).coeff d := by
    rw [Finset.sum_mul, map_sum]
    have hterm : ∀ r ∈ Finset.range (2 * N + 1),
        ((if N ≤ r then (1 : PowerSeries ℤ) ^ (r - N) else (1 : PowerSeries ℤ) ^ (N - r)) *
          (PowerSeries.X ^ (((1 : ℤ) * ((r : ℤ) - N) ^ 2 + (1 : ℤ) * ((r : ℤ) - N)).toNat) *
            qBinom (2 * N) r (PowerSeries.X ^ (2 * 1))) * (fk 2 ^ 2)).coeff d =
        (if (N - (d + 1) ≤ r ∧ r ≤ N + d) then
          (PowerSeries.X ^ ((((r : ℤ) - N) ^ 2 + ((r : ℤ) - N)).toNat) * fk 2).coeff d
        else 0) := by
      intro r hr
      have hrb := Finset.mem_range.mp hr
      simp only [one_pow, ite_self, one_mul]
      by_cases hsmall : N - (d + 1) ≤ r ∧ r ≤ N + d
      · rw [if_pos hsmall]
        have hr1 : d ≤ r := by omega
        have hr2 : d ≤ 2 * N - r := by omega
        rw [show PowerSeries.X ^ ((((r : ℤ) - N) ^ 2 + ((r : ℤ) - N)).toNat) *
              qBinom (2 * N) r (PowerSeries.X ^ (2 * 1)) * (fk 2 ^ 2) =
            (PowerSeries.X ^ ((((r : ℤ) - N) ^ 2 + ((r : ℤ) - N)).toNat) * fk 2) *
              (qBinom (2 * N) r (PowerSeries.X ^ 2) * fk 2) by simp [sq]; ring]
        have hq := qBinom_mul_fk_coeff_eq (a := 2) (d := d) (m := 2 * N) (r := r) (by omega) (by omega) hr1 hr2
        rw [coeff_mul_congr (d := d) (fun _ _ => rfl) hq d (le_refl d), mul_one]
      · rw [if_neg hsmall]
        rw [show PowerSeries.X ^ ((((r : ℤ) - N) ^ 2 + ((r : ℤ) - N)).toNat) *
              qBinom (2 * N) r (PowerSeries.X ^ (2 * 1)) * (fk 2 ^ 2) =
            PowerSeries.X ^ ((((r : ℤ) - N) ^ 2 + ((r : ℤ) - N)).toNat) *
              (qBinom (2 * N) r (PowerSeries.X ^ (2 * 1)) * fk 2 ^ 2) by ring]
        apply coeff_X_pow_mul_eq_zero_of_lt
        have hnonneg : 0 ≤ ((r : ℤ) - N) ^ 2 + ((r : ℤ) - N) := by
          have := quad_nonneg (a := 1) (b := 1) (le_refl 1) ((r : ℤ) - N)
          simpa using this
        have hgt : (d : ℤ) < ((r : ℤ) - N) ^ 2 + ((r : ℤ) - N) := by
          rcases not_and_or.mp hsmall with h1 | h2
          · have : (r : ℤ) - N ≤ -(d : ℤ) - 2 := by omega
            nlinarith
          · have : (d : ℤ) + 1 ≤ (r : ℤ) - N := by omega
            nlinarith
        omega
    rw [Finset.sum_congr rfl hterm]
    have hsplit_sum : ∑ r ∈ Finset.range (2 * N + 1),
          (if (N - (d + 1) ≤ r ∧ r ≤ N + d) then
            (PowerSeries.X ^ ((((r : ℤ) - N) ^ 2 + ((r : ℤ) - N)).toNat) * fk 2).coeff d
          else 0) =
        ∑ r ∈ Finset.Icc (N - (d + 1)) (N + d),
          (PowerSeries.X ^ ((((r : ℤ) - N) ^ 2 + ((r : ℤ) - N)).toNat) * fk 2).coeff d := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    rw [hsplit_sum]
    have hIcc_split : Finset.Icc (N - (d + 1)) (N + d) =
        (Finset.range (d + 1)).image (fun k => N + k) ∪ (Finset.range (d + 1)).image (fun k => N - 1 - k) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hr
        by_cases h : N ≤ r
        · left; exact ⟨r - N, by omega, by omega⟩
        · right; exact ⟨N - 1 - r, by omega, by omega⟩
      · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) <;> omega
    have hdisj : Disjoint ((Finset.range (d + 1)).image (fun k => N + k))
        ((Finset.range (d + 1)).image (fun k => N - 1 - k)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_image, Finset.mem_range] at hx1 hx2
      obtain ⟨a, _, rfl⟩ := hx1
      obtain ⟨b, _, hb⟩ := hx2
      omega
    rw [hIcc_split, Finset.sum_union hdisj,
      Finset.sum_image (by intro x _ y _ hxy; dsimp at hxy; omega),
      Finset.sum_image (by intro x hx y hy hxy; simp only [Finset.mem_coe, Finset.mem_range] at hx hy; dsimp at hxy; omega)]
    have heq1 : ∀ k ∈ Finset.range (d + 1),
        ((((N + k : ℕ) : ℤ) - N) ^ 2 + (((N + k : ℕ) : ℤ) - N)).toNat = k * (k + 1) := by
      intro k _
      rw [show ((N + k : ℕ) : ℤ) - N = k by omega]
      zify; rw [Int.toNat_of_nonneg (by positivity)]; ring
    have heq2 : ∀ k ∈ Finset.range (d + 1),
        ((((N - 1 - k : ℕ) : ℤ) - N) ^ 2 + (((N - 1 - k : ℕ) : ℤ) - N)).toNat = k * (k + 1) := by
      intro k hk
      have hk' := Finset.mem_range.mp hk
      have hcast : ((N - 1 - k : ℕ) : ℤ) - (N : ℤ) = -((k : ℤ) + 1) := by omega
      have hnn : 0 ≤ (((N - 1 - k : ℕ) : ℤ) - N) ^ 2 + (((N - 1 - k : ℕ) : ℤ) - N) := by
        have := quad_nonneg (a := 1) (b := 1) (le_refl 1) (((N - 1 - k : ℕ) : ℤ) - N); simpa using this
      zify; rw [Int.toNat_of_nonneg hnn, hcast]; push_cast; ring
    have hs1 : ∑ k ∈ Finset.range (d + 1),
          (PowerSeries.X ^ ((((N + k : ℕ) : ℤ) - N) ^ 2 + (((N + k : ℕ) : ℤ) - N)).toNat * fk 2).coeff d =
        ∑ k ∈ Finset.range (d + 1), (PowerSeries.X ^ (k * (k + 1)) * fk 2).coeff d :=
      Finset.sum_congr rfl fun k hk => by rw [heq1 k hk]
    have hs2 : ∑ k ∈ Finset.range (d + 1),
          (PowerSeries.X ^ ((((N - 1 - k : ℕ) : ℤ) - N) ^ 2 + (((N - 1 - k : ℕ) : ℤ) - N)).toNat * fk 2).coeff d =
        ∑ k ∈ Finset.range (d + 1), (PowerSeries.X ^ (k * (k + 1)) * fk 2).coeff d :=
      Finset.sum_congr rfl fun k hk => by rw [heq2 k hk]
    rw [hs1, hs2, ← two_mul]
    congr 1
    rw [mul_comm (fk 2)]
    have hpsi : (substPow 2 psi * fk 2).coeff d =
        ((∑ k ∈ Finset.range (d + 1), (PowerSeries.X : PowerSeries ℤ) ^ (k * (k + 1))) * fk 2).coeff d := by
      refine coeff_mul_congr (d := d) (fun j hj => ?_) (fun _ _ => rfl) d (le_refl d)
      rw [substPow_coeff, map_sum]
      by_cases h2 : 2 ∣ j
      · rw [if_pos h2]
        obtain ⟨m, rfl⟩ := h2
        unfold psi
        rw [PowerSeries.coeff_mk, show 2 * m / 2 = m by omega]
        have hsub : Finset.range (m + 1) ⊆ Finset.range (d + 1) := Finset.range_mono (by omega)
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [PowerSeries.coeff_X_pow]
          have htri : 2 ∣ k * (k + 1) := by
            rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
            · exact ⟨t * (2 * t + 1), by ring⟩
            · exact ⟨(2 * t + 1) * (t + 1), by ring⟩
          have hiff : k * (k + 1) / 2 = m ↔ 2 * m = k * (k + 1) := by
            obtain ⟨t, ht⟩ := htri; omega
          by_cases h : k * (k + 1) / 2 = m
          · rw [if_pos h, if_pos (hiff.mp h)]
          · rw [if_neg h, if_neg (fun hc => h (hiff.mpr hc))]
        · intro k hk hnot
          simp only [Finset.mem_range] at hk hnot
          rw [PowerSeries.coeff_X_pow]
          have hgt : 2 * m < k * (k + 1) := by nlinarith
          simp [show 2 * m ≠ k * (k + 1) by omega]
      · rw [if_neg h2]
        symm
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [PowerSeries.coeff_X_pow]
        have htri : 2 ∣ k * (k + 1) := by
          rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · exact ⟨t * (2 * t + 1), by ring⟩
          · exact ⟨(2 * t + 1) * (t + 1), by ring⟩
        have hne : j ≠ k * (k + 1) := by
          intro heq; apply h2; rw [heq]; exact htri
        simp [hne]
    rw [hpsi, Finset.sum_mul, map_sum]
  have h2eq : 2 * (fk 4 ^ 2).coeff d = 2 * (fk 2 * substPow 2 psi).coeff d := by
    rw [← hlhs, hcoeff, hrhs]
  omega

/-! Identity (I4): `fk 1 * fk 6 * psi0 = fk 2 * fk 3 ^ 2` -/

lemma two_dvd_mul_three_sub_one (k : ℕ) (hk : 1 ≤ k) : 2 ∣ k * (3 * k - 1) := by
  rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rcases t with _ | t
    · omega
    · refine ⟨(t + 1) * (6 * t + 5), ?_⟩
      have h1 : 3 * (t + 1 + (t + 1)) - 1 = 6 * t + 5 := by omega
      rw [h1]; ring
  · refine ⟨(2 * t + 1) * (3 * t + 1), ?_⟩
    have h1 : 3 * (2 * t + 1) - 1 = 2 * (3 * t + 1) := by omega
    rw [h1]; ring

lemma fk1_fk6_psi0_eq_fk2_fk3_sq : fk 1 * fk 6 * psi0 = fk 2 * fk 3 ^ 2 := by
  apply substPow_injective (k := 2) (by omega)
  rw [substPow_mul (by omega), substPow_mul (by omega), substPow_mul (by omega),
    substPow_pow (by omega),
    substPow_fk (by omega) (by omega), substPow_fk (by omega) (by omega),
    substPow_fk (by omega) (by omega), substPow_fk (by omega) (by omega)]
  apply mul_left_cancel_of_coeff_zero_eq_one (u := fk 6) (fk_coeff_zero 6)
  ext d
  let N := 2 * d + 2
  have hjtp := finite_jtp_shift_ring (RingHom.id (PowerSeries ℤ))
    (a := 3) (b := 1) (by omega) (by omega) (1 : PowerSeries ℤ) 1 (by ring) N
  simp only [RingHom.id_apply] at hjtp
  have hmul : (∏ n ∈ Finset.Icc 1 N,
        (1 + (1 : PowerSeries ℤ) * PowerSeries.X ^ (3 * (2 * n - 1) + 1)) *
        (1 + (1 : PowerSeries ℤ) * PowerSeries.X ^ (3 * (2 * n - 1) - 1))) *
        (fk 2 * fk 12 * fk 6 ^ 2) =
      (∑ r ∈ Finset.range (2 * N + 1),
        (if N ≤ r then (1 : PowerSeries ℤ) ^ (r - N) else (1 : PowerSeries ℤ) ^ (N - r)) *
          (PowerSeries.X ^ (((3 : ℤ) * ((r : ℤ) - N) ^ 2 + (1 : ℤ) * ((r : ℤ) - N)).toNat) *
            qBinom (2 * N) r (PowerSeries.X ^ (2 * 3)))) *
        (fk 2 * fk 12 * fk 6 ^ 2) :=
    congr_arg (· * (fk 2 * fk 12 * fk 6 ^ 2)) hjtp
  have hcoeff := congr_arg (fun f : PowerSeries ℤ => f.coeff d) hmul
  -- LHS coeff d equals (fk 6 * (fk 4 * fk 6 ^ 2)).coeff d
  have hlhs : ((∏ n ∈ Finset.Icc 1 N,
        (1 + (1 : PowerSeries ℤ) * PowerSeries.X ^ (3 * (2 * n - 1) + 1)) *
        (1 + (1 : PowerSeries ℤ) * PowerSeries.X ^ (3 * (2 * n - 1) - 1))) *
        (fk 2 * fk 12 * fk 6 ^ 2)).coeff d =
      (fk 6 * (fk 4 * fk 6 ^ 2)).coeff d := by
    have hprod_eq : (∏ n ∈ Finset.Icc 1 N,
          (1 + (1 : PowerSeries ℤ) * PowerSeries.X ^ (3 * (2 * n - 1) + 1)) *
          (1 + (1 : PowerSeries ℤ) * PowerSeries.X ^ (3 * (2 * n - 1) - 1))) *
          (fkTrunc 2 (3 * N) * fkTrunc 12 N) =
        fkTrunc 4 (3 * N) * fkTrunc 6 N := by
      have h12 : fkTrunc 12 N = fkTrunc 6 N * ∏ n ∈ Finset.Icc 1 N, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (6 * n)) := by
        unfold fkTrunc; rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun n _ => ?_
        rw [show 12 * n = 6 * n + 6 * n by omega, pow_add]; ring
      have hplus : (∏ n ∈ Finset.Icc 1 N,
            (1 + (1 : PowerSeries ℤ) * PowerSeries.X ^ (3 * (2 * n - 1) + 1)) *
            (1 + (1 : PowerSeries ℤ) * PowerSeries.X ^ (3 * (2 * n - 1) - 1))) *
            (∏ n ∈ Finset.Icc 1 N, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (6 * n))) =
          ∏ j ∈ Finset.Icc 1 (3 * N), (1 + (PowerSeries.X : PowerSeries ℤ) ^ (2 * j)) := by
        rw [← Finset.prod_mul_distrib]
        have hsplit : Finset.Icc 1 (3 * N) =
            (Finset.Icc 1 N).image (fun n => 3 * n - 2) ∪
            ((Finset.Icc 1 N).image (fun n => 3 * n - 1) ∪ (Finset.Icc 1 N).image (fun n => 3 * n)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
          constructor
          · intro hx
            have hmod : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
            rcases hmod with h0 | h1 | h2
            · right; right; exact ⟨x / 3, ⟨by omega, by omega⟩, by omega⟩
            · left; exact ⟨x / 3 + 1, ⟨by omega, by omega⟩, by omega⟩
            · right; left; exact ⟨x / 3 + 1, ⟨by omega, by omega⟩, by omega⟩
          · rintro (⟨n, ⟨h1, h2⟩, rfl⟩ | ⟨n, ⟨h1, h2⟩, rfl⟩ | ⟨n, ⟨h1, h2⟩, rfl⟩) <;> omega
        have hd1 : Disjoint ((Finset.Icc 1 N).image (fun n => 3 * n - 2))
            ((Finset.Icc 1 N).image (fun n => 3 * n - 1) ∪ (Finset.Icc 1 N).image (fun n => 3 * n)) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc] at hx1 hx2
          obtain ⟨a, ⟨ha1, _⟩, rfl⟩ := hx1
          rcases hx2 with ⟨b, ⟨hb1, _⟩, hb⟩ | ⟨b, ⟨hb1, _⟩, hb⟩ <;> omega
        have hd2 : Disjoint ((Finset.Icc 1 N).image (fun n => 3 * n - 1))
            ((Finset.Icc 1 N).image (fun n => 3 * n)) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [Finset.mem_image, Finset.mem_Icc] at hx1 hx2
          obtain ⟨a, ⟨ha1, _⟩, rfl⟩ := hx1
          obtain ⟨b, ⟨hb1, _⟩, hb⟩ := hx2
          omega
        rw [hsplit, Finset.prod_union hd1, Finset.prod_union hd2,
          Finset.prod_image (by intro x hx y hy hxy; simp only [Finset.mem_coe, Finset.mem_Icc] at hx hy; dsimp at hxy; omega),
          Finset.prod_image (by intro x hx y hy hxy; simp only [Finset.mem_coe, Finset.mem_Icc] at hx hy; dsimp at hxy; omega),
          Finset.prod_image (by intro x _ y _ hxy; dsimp at hxy; omega),
          ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun n hn => ?_
        have hn1 := (Finset.mem_Icc.mp hn).1
        rw [one_mul, one_mul,
          show 3 * (2 * n - 1) + 1 = 2 * (3 * n - 1) by omega,
          show 3 * (2 * n - 1) - 1 = 2 * (3 * n - 2) by omega,
          show 6 * n = 2 * (3 * n) by omega]
        ring
      have hpair : (∏ j ∈ Finset.Icc 1 (3 * N), (1 + (PowerSeries.X : PowerSeries ℤ) ^ (2 * j))) *
          fkTrunc 2 (3 * N) = fkTrunc 4 (3 * N) := by
        unfold fkTrunc; rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [show 4 * j = 2 * j + 2 * j by omega, pow_add]; ring
      rw [h12]
      calc (∏ n ∈ Finset.Icc 1 N,
              (1 + (1 : PowerSeries ℤ) * PowerSeries.X ^ (3 * (2 * n - 1) + 1)) *
              (1 + (1 : PowerSeries ℤ) * PowerSeries.X ^ (3 * (2 * n - 1) - 1))) *
            (fkTrunc 2 (3 * N) * (fkTrunc 6 N * ∏ n ∈ Finset.Icc 1 N, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (6 * n))))
          = ((∏ n ∈ Finset.Icc 1 N,
              (1 + (1 : PowerSeries ℤ) * PowerSeries.X ^ (3 * (2 * n - 1) + 1)) *
              (1 + (1 : PowerSeries ℤ) * PowerSeries.X ^ (3 * (2 * n - 1) - 1))) *
              (∏ n ∈ Finset.Icc 1 N, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (6 * n)))) *
            fkTrunc 2 (3 * N) * fkTrunc 6 N := by ring
        _ = (∏ j ∈ Finset.Icc 1 (3 * N), (1 + (PowerSeries.X : PowerSeries ℤ) ^ (2 * j))) *
            fkTrunc 2 (3 * N) * fkTrunc 6 N := by rw [hplus]
        _ = fkTrunc 4 (3 * N) * fkTrunc 6 N := by rw [hpair]
    have hfk2_12 : ∀ j ≤ d, (fk 2 * fk 12).coeff j = (fkTrunc 2 (3 * N) * fkTrunc 12 N).coeff j :=
      coeff_mul_congr (fun i hi => fk_coeff_eq_trunc (by omega) (by omega))
        (fun i hi => fk_coeff_eq_trunc (by omega) (by omega))
    have hstep1 : ∀ j ≤ d, ((∏ n ∈ Finset.Icc 1 N,
          (1 + (1 : PowerSeries ℤ) * PowerSeries.X ^ (3 * (2 * n - 1) + 1)) *
          (1 + (1 : PowerSeries ℤ) * PowerSeries.X ^ (3 * (2 * n - 1) - 1))) *
          (fk 2 * fk 12)).coeff j = (fk 4 * fk 6).coeff j := by
      intro j hj
      rw [coeff_mul_congr (d := d) (fun _ _ => rfl) hfk2_12 j hj, hprod_eq]
      exact (coeff_mul_congr (d := d)
        (fun i hi => fk_coeff_eq_trunc (by omega) (by omega))
        (fun i hi => fk_coeff_eq_trunc (by omega) (by omega)) j hj).symm
    rw [show (∏ n ∈ Finset.Icc 1 N,
          (1 + (1 : PowerSeries ℤ) * PowerSeries.X ^ (3 * (2 * n - 1) + 1)) *
          (1 + (1 : PowerSeries ℤ) * PowerSeries.X ^ (3 * (2 * n - 1) - 1))) *
          (fk 2 * fk 12 * fk 6 ^ 2) =
        ((∏ n ∈ Finset.Icc 1 N,
          (1 + (1 : PowerSeries ℤ) * PowerSeries.X ^ (3 * (2 * n - 1) + 1)) *
          (1 + (1 : PowerSeries ℤ) * PowerSeries.X ^ (3 * (2 * n - 1) - 1))) *
          (fk 2 * fk 12)) * fk 6 ^ 2 by ring]
    rw [coeff_mul_congr (d := d) hstep1 (fun _ _ => rfl) d (le_refl d)]
    congr 1; ring
  -- RHS coeff d equals (fk 6 * (fk 2 * fk 12 * substPow 2 psi0)).coeff d
  have hrhs : ((∑ r ∈ Finset.range (2 * N + 1),
        (if N ≤ r then (1 : PowerSeries ℤ) ^ (r - N) else (1 : PowerSeries ℤ) ^ (N - r)) *
          (PowerSeries.X ^ (((3 : ℤ) * ((r : ℤ) - N) ^ 2 + (1 : ℤ) * ((r : ℤ) - N)).toNat) *
            qBinom (2 * N) r (PowerSeries.X ^ (2 * 3)))) *
        (fk 2 * fk 12 * fk 6 ^ 2)).coeff d =
      (fk 6 * (fk 2 * fk 12 * substPow 2 psi0)).coeff d := by
    rw [show (∑ r ∈ Finset.range (2 * N + 1),
          (if N ≤ r then (1 : PowerSeries ℤ) ^ (r - N) else (1 : PowerSeries ℤ) ^ (N - r)) *
            (PowerSeries.X ^ (((3 : ℤ) * ((r : ℤ) - N) ^ 2 + (1 : ℤ) * ((r : ℤ) - N)).toNat) *
              qBinom (2 * N) r (PowerSeries.X ^ (2 * 3)))) *
          (fk 2 * fk 12 * fk 6 ^ 2) =
        ((∑ r ∈ Finset.range (2 * N + 1),
          (if N ≤ r then (1 : PowerSeries ℤ) ^ (r - N) else (1 : PowerSeries ℤ) ^ (N - r)) *
            (PowerSeries.X ^ (((3 : ℤ) * ((r : ℤ) - N) ^ 2 + (1 : ℤ) * ((r : ℤ) - N)).toNat) *
              qBinom (2 * N) r (PowerSeries.X ^ (2 * 3)))) * fk 6 ^ 2) * (fk 2 * fk 12) by ring]
    rw [show fk 6 * (fk 2 * fk 12 * substPow 2 psi0) = (substPow 2 psi0 * fk 6) * (fk 2 * fk 12) by ring]
    refine coeff_mul_congr (d := d) (fun j hj => ?_) (fun _ _ => rfl) d (le_refl d)
    rw [Finset.sum_mul, map_sum]
    have hterm : ∀ r ∈ Finset.range (2 * N + 1),
        ((if N ≤ r then (1 : PowerSeries ℤ) ^ (r - N) else (1 : PowerSeries ℤ) ^ (N - r)) *
          (PowerSeries.X ^ (((3 : ℤ) * ((r : ℤ) - N) ^ 2 + (1 : ℤ) * ((r : ℤ) - N)).toNat) *
            qBinom (2 * N) r (PowerSeries.X ^ (2 * 3))) * fk 6 ^ 2).coeff j =
        (if ((r : ℤ) - N).natAbs ≤ j then
          (PowerSeries.X ^ (((3 : ℤ) * ((r : ℤ) - N) ^ 2 + ((r : ℤ) - N)).toNat) * fk 6).coeff j
        else 0) := by
      intro r hr
      have hrb := Finset.mem_range.mp hr
      simp only [one_pow, ite_self, one_mul]
      by_cases hsmall : ((r : ℤ) - N).natAbs ≤ j
      · rw [if_pos hsmall]
        have hr1 : j ≤ r := by omega
        have hr2 : j ≤ 2 * N - r := by omega
        rw [show PowerSeries.X ^ (((3 : ℤ) * ((r : ℤ) - N) ^ 2 + ((r : ℤ) - N)).toNat) *
              qBinom (2 * N) r (PowerSeries.X ^ (2 * 3)) * fk 6 ^ 2 =
            (PowerSeries.X ^ (((3 : ℤ) * ((r : ℤ) - N) ^ 2 + ((r : ℤ) - N)).toNat) * fk 6) *
              (qBinom (2 * N) r (PowerSeries.X ^ 6) * fk 6) by simp [sq]; ring]
        have hq := qBinom_mul_fk_coeff_eq (a := 6) (d := j) (m := 2 * N) (r := r) (by omega) (by omega) hr1 hr2
        rw [coeff_mul_congr (d := j) (fun _ _ => rfl) hq j (le_refl j), mul_one]
      · rw [if_neg hsmall]
        rw [show PowerSeries.X ^ (((3 : ℤ) * ((r : ℤ) - N) ^ 2 + ((r : ℤ) - N)).toNat) *
              qBinom (2 * N) r (PowerSeries.X ^ (2 * 3)) * fk 6 ^ 2 =
            PowerSeries.X ^ (((3 : ℤ) * ((r : ℤ) - N) ^ 2 + ((r : ℤ) - N)).toNat) *
              (qBinom (2 * N) r (PowerSeries.X ^ (2 * 3)) * fk 6 ^ 2) by ring]
        apply coeff_X_pow_mul_eq_zero_of_lt
        have hnonneg : 0 ≤ (3 : ℤ) * ((r : ℤ) - N) ^ 2 + ((r : ℤ) - N) := by
          have := quad_nonneg (a := 3) (b := 1) (by omega) ((r : ℤ) - N); simpa using this
        have hgt : (j : ℤ) < (3 : ℤ) * ((r : ℤ) - N) ^ 2 + ((r : ℤ) - N) := by
          have habs : (j : ℤ) + 1 ≤ |((r : ℤ) - N)| := by
            rw [← Int.natCast_natAbs]; omega
          rcases le_or_gt 0 ((r : ℤ) - N) with h0 | h0
          · rw [abs_of_nonneg h0] at habs; nlinarith
          · rw [abs_of_neg h0] at habs; nlinarith
        omega
    rw [Finset.sum_congr rfl hterm]
    have hsplit_sum : ∑ r ∈ Finset.range (2 * N + 1),
          (if ((r : ℤ) - N).natAbs ≤ j then
            (PowerSeries.X ^ (((3 : ℤ) * ((r : ℤ) - N) ^ 2 + ((r : ℤ) - N)).toNat) * fk 6).coeff j
          else 0) =
        ∑ r ∈ Finset.Icc (N - j) (N + j),
          (PowerSeries.X ^ (((3 : ℤ) * ((r : ℤ) - N) ^ 2 + ((r : ℤ) - N)).toNat) * fk 6).coeff j := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    rw [hsplit_sum]
    have hIcc_split : Finset.Icc (N - j) (N + j) =
        insert N ((Finset.Icc 1 j).image (fun k => N + k) ∪ (Finset.Icc 1 j).image (fun k => N - k)) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hr
        rcases lt_trichotomy r N with hlt | rfl | hgt
        · right; right; exact ⟨N - r, ⟨by omega, by omega⟩, by omega⟩
        · left; rfl
        · right; left; exact ⟨r - N, ⟨by omega, by omega⟩, by omega⟩
      · rintro (rfl | ⟨k, ⟨h1, h2⟩, rfl⟩ | ⟨k, ⟨h1, h2⟩, rfl⟩) <;> omega
    have hN_not_mem : N ∉ (Finset.Icc 1 j).image (fun k => N + k) ∪ (Finset.Icc 1 j).image (fun k => N - k) := by
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, not_or, not_exists, not_and]
      constructor <;> intro k hk <;> omega
    have hdisj2 : Disjoint ((Finset.Icc 1 j).image (fun k => N + k)) ((Finset.Icc 1 j).image (fun k => N - k)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_image, Finset.mem_Icc] at hx1 hx2
      obtain ⟨a, ⟨ha1, _⟩, rfl⟩ := hx1
      obtain ⟨b, ⟨hb1, _⟩, hb⟩ := hx2
      omega
    rw [hIcc_split, Finset.sum_insert hN_not_mem, Finset.sum_union hdisj2,
      Finset.sum_image (by intro x _ y _ hxy; dsimp at hxy; omega),
      Finset.sum_image (by intro x hx y hy hxy; simp only [Finset.mem_coe, Finset.mem_Icc] at hx hy; dsimp at hxy; omega)]
    have heq_pos : ∀ k ∈ Finset.Icc 1 j,
        ((3 : ℤ) * (((N + k : ℕ) : ℤ) - N) ^ 2 + (((N + k : ℕ) : ℤ) - N)).toNat = k * (3 * k + 1) := by
      intro k _
      rw [show ((N + k : ℕ) : ℤ) - N = k by omega]
      zify; rw [Int.toNat_of_nonneg (by positivity)]; ring
    have heq_neg : ∀ k ∈ Finset.Icc 1 j,
        ((3 : ℤ) * (((N - k : ℕ) : ℤ) - N) ^ 2 + (((N - k : ℕ) : ℤ) - N)).toNat = k * (3 * k - 1) := by
      intro k hk
      have hk1 := (Finset.mem_Icc.mp hk).1
      have hk2 := (Finset.mem_Icc.mp hk).2
      have hcast : ((N - k : ℕ) : ℤ) - (N : ℤ) = -(k : ℤ) := by omega
      have hnn : 0 ≤ (3 : ℤ) * (((N - k : ℕ) : ℤ) - N) ^ 2 + (((N - k : ℕ) : ℤ) - N) := by
        have := quad_nonneg (a := 3) (b := 1) (by omega) (((N - k : ℕ) : ℤ) - N); simpa using this
      zify; rw [Int.toNat_of_nonneg hnn, hcast]
      have hsub : ((3 * k - 1 : ℕ) : ℤ) = 3 * (k : ℤ) - 1 := by omega
      rw [hsub]; ring
    have hsp : ∑ k ∈ Finset.Icc 1 j,
          (PowerSeries.X ^ ((3 : ℤ) * (((N + k : ℕ) : ℤ) - N) ^ 2 + (((N + k : ℕ) : ℤ) - N)).toNat * fk 6).coeff j =
        ∑ k ∈ Finset.Icc 1 j, (PowerSeries.X ^ (k * (3 * k + 1)) * fk 6).coeff j :=
      Finset.sum_congr rfl fun k hk => by rw [heq_pos k hk]
    have hsn : ∑ k ∈ Finset.Icc 1 j,
          (PowerSeries.X ^ ((3 : ℤ) * (((N - k : ℕ) : ℤ) - N) ^ 2 + (((N - k : ℕ) : ℤ) - N)).toNat * fk 6).coeff j =
        ∑ k ∈ Finset.Icc 1 j, (PowerSeries.X ^ (k * (3 * k - 1)) * fk 6).coeff j :=
      Finset.sum_congr rfl fun k hk => by rw [heq_neg k hk]
    rw [hsp, hsn]
    simp only [sub_self, zero_pow (by omega : 2 ≠ 0), mul_zero, add_zero, Int.toNat_zero, pow_zero, one_mul]
    have hpsi0 : (substPow 2 psi0 * fk 6).coeff j =
        ((1 + ∑ k ∈ Finset.Icc 1 j, (PowerSeries.X : PowerSeries ℤ) ^ (k * (3 * k + 1)) +
              ∑ k ∈ Finset.Icc 1 j, (PowerSeries.X : PowerSeries ℤ) ^ (k * (3 * k - 1))) * fk 6).coeff j := by
      refine coeff_mul_congr (d := j) (fun l hl => ?_) (fun _ _ => rfl) j (le_refl j)
      rw [substPow_coeff, map_add, map_add, PowerSeries.coeff_one, map_sum, map_sum]
      by_cases h2 : 2 ∣ l
      · rw [if_pos h2]
        obtain ⟨m, rfl⟩ := h2
        unfold psi0
        rw [PowerSeries.coeff_mk, show 2 * m / 2 = m by omega]
        have h0 : (if m = 0 then (1 : ℤ) else 0) = if 2 * m = 0 then 1 else 0 := by
          by_cases hm : m = 0 <;> simp [hm]
        rw [h0]
        have hsub : Finset.Icc 1 m ⊆ Finset.Icc 1 j := Finset.Icc_subset_Icc_right (by omega)
        have hs1 : ∑ k ∈ Finset.Icc 1 m, (if k * (3 * k + 1) / 2 = m then (1 : ℤ) else 0) =
            ∑ k ∈ Finset.Icc 1 j, ((PowerSeries.X : PowerSeries ℤ) ^ (k * (3 * k + 1))).coeff (2 * m) := by
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun k _ => ?_
            rw [PowerSeries.coeff_X_pow]
            have hev : 2 ∣ k * (3 * k + 1) := by
              rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
              · exact ⟨t * (6 * t + 1), by ring⟩
              · exact ⟨(2 * t + 1) * (3 * t + 2), by ring⟩
            have hiff : k * (3 * k + 1) / 2 = m ↔ 2 * m = k * (3 * k + 1) := by
              obtain ⟨t, ht⟩ := hev; omega
            by_cases h : k * (3 * k + 1) / 2 = m
            · rw [if_pos h, if_pos (hiff.mp h)]
            · rw [if_neg h, if_neg (fun hc => h (hiff.mpr hc))]
          · intro k hk hnot
            simp only [Finset.mem_Icc] at hk hnot
            rw [PowerSeries.coeff_X_pow]
            have hmk : m + 1 ≤ k := by omega
            have hgt : 2 * m < k * (3 * k + 1) := by nlinarith
            simp [show 2 * m ≠ k * (3 * k + 1) by omega]
        have hs2 : ∑ k ∈ Finset.Icc 1 m, (if k * (3 * k - 1) / 2 = m then (1 : ℤ) else 0) =
            ∑ k ∈ Finset.Icc 1 j, ((PowerSeries.X : PowerSeries ℤ) ^ (k * (3 * k - 1))).coeff (2 * m) := by
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun k hk => ?_
            have hk1 := (Finset.mem_Icc.mp hk).1
            rw [PowerSeries.coeff_X_pow]
            have hev := two_dvd_mul_three_sub_one k hk1
            have hiff : k * (3 * k - 1) / 2 = m ↔ 2 * m = k * (3 * k - 1) := by
              obtain ⟨t, ht⟩ := hev; omega
            by_cases h : k * (3 * k - 1) / 2 = m
            · rw [if_pos h, if_pos (hiff.mp h)]
            · rw [if_neg h, if_neg (fun hc => h (hiff.mpr hc))]
          · intro k hk hnot
            simp only [Finset.mem_Icc] at hk hnot
            rw [PowerSeries.coeff_X_pow]
            have hmk : m + 1 ≤ k := by omega
            have h3k : 2 ≤ 3 * k - 1 := by omega
            have hgt : 2 * m < k * (3 * k - 1) := by nlinarith
            simp [show 2 * m ≠ k * (3 * k - 1) by omega]
        rw [hs1, hs2]
      · rw [if_neg h2]
        symm
        have h0 : (if l = 0 then (1 : ℤ) else 0) = 0 := by
          have : l ≠ 0 := fun hl => h2 (hl ▸ dvd_zero 2)
          simp [this]
        have hs1 : ∑ k ∈ Finset.Icc 1 j, ((PowerSeries.X : PowerSeries ℤ) ^ (k * (3 * k + 1))).coeff l = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          rw [PowerSeries.coeff_X_pow]
          have hev : 2 ∣ k * (3 * k + 1) := by
            rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
            · exact ⟨t * (6 * t + 1), by ring⟩
            · exact ⟨(2 * t + 1) * (3 * t + 2), by ring⟩
          have hne : l ≠ k * (3 * k + 1) := fun h => h2 (h ▸ hev)
          simp [hne]
        have hs2 : ∑ k ∈ Finset.Icc 1 j, ((PowerSeries.X : PowerSeries ℤ) ^ (k * (3 * k - 1))).coeff l = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hk1 := (Finset.mem_Icc.mp hk).1
          rw [PowerSeries.coeff_X_pow]
          have hev := two_dvd_mul_three_sub_one k hk1
          have hne : l ≠ k * (3 * k - 1) := fun h => h2 (h ▸ hev)
          simp [hne]
        rw [h0, hs1, hs2]; ring
    rw [hpsi0, add_mul, add_mul, one_mul, Finset.sum_mul, Finset.sum_mul, map_add, map_add, map_sum, map_sum]
    ring
  rw [← hrhs, ← hcoeff, hlhs]

/-! Dual Numbers over `PowerSeries ℤ` and Identity (I1): `fk 1 ^ 3 = jacobiCube` -/

structure DualPS where
  val : PowerSeries ℤ
  deriv : PowerSeries ℤ

lemma DualPS.ext_iff (x y : DualPS) : x = y ↔ x.val = y.val ∧ x.deriv = y.deriv := by
  cases x; cases y; simp

noncomputable instance instCommRingDualPS : CommRing DualPS where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add x y := ⟨x.val + y.val, x.deriv + y.deriv⟩
  neg x := ⟨-x.val, -x.deriv⟩
  sub x y := ⟨x.val - y.val, x.deriv - y.deriv⟩
  mul x y := ⟨x.val * y.val, x.val * y.deriv + x.deriv * y.val⟩
  nsmul n x := ⟨n • x.val, n • x.deriv⟩
  zsmul n x := ⟨n • x.val, n • x.deriv⟩
  natCast n := ⟨n, 0⟩
  intCast n := ⟨n, 0⟩
  add_assoc a b c := by cases a; cases b; cases c; rw [DualPS.ext_iff]; exact ⟨add_assoc _ _ _, add_assoc _ _ _⟩
  zero_add a := by cases a; rw [DualPS.ext_iff]; exact ⟨zero_add _, zero_add _⟩
  add_zero a := by cases a; rw [DualPS.ext_iff]; exact ⟨add_zero _, add_zero _⟩
  add_comm a b := by cases a; cases b; rw [DualPS.ext_iff]; exact ⟨add_comm _ _, add_comm _ _⟩
  neg_add_cancel a := by cases a; rw [DualPS.ext_iff]; exact ⟨neg_add_cancel _, neg_add_cancel _⟩
  sub_eq_add_neg a b := by cases a; cases b; rw [DualPS.ext_iff]; exact ⟨sub_eq_add_neg _ _, sub_eq_add_neg _ _⟩
  mul_assoc a b c := by
    cases a with | mk a1 a2 => cases b with | mk b1 b2 => cases c with | mk c1 c2 =>
    rw [DualPS.ext_iff]; constructor
    · exact mul_assoc a1 b1 c1
    · change a1 * b1 * c2 + (a1 * b2 + a2 * b1) * c1 = a1 * (b1 * c2 + b2 * c1) + a2 * (b1 * c1); ring
  one_mul a := by
    cases a with | mk a1 a2 =>
    rw [DualPS.ext_iff]; constructor
    · exact one_mul a1
    · change 1 * a2 + 0 * a1 = a2; ring
  mul_one a := by
    cases a with | mk a1 a2 =>
    rw [DualPS.ext_iff]; constructor
    · exact mul_one a1
    · change a1 * 0 + a2 * 1 = a2; ring
  left_distrib a b c := by
    cases a with | mk a1 a2 => cases b with | mk b1 b2 => cases c with | mk c1 c2 =>
    rw [DualPS.ext_iff]; constructor
    · exact left_distrib a1 b1 c1
    · change a1 * (b2 + c2) + a2 * (b1 + c1) = a1 * b2 + a2 * b1 + (a1 * c2 + a2 * c1); ring
  right_distrib a b c := by
    cases a with | mk a1 a2 => cases b with | mk b1 b2 => cases c with | mk c1 c2 =>
    rw [DualPS.ext_iff]; constructor
    · exact right_distrib a1 b1 c1
    · change (a1 + b1) * c2 + (a2 + b2) * c1 = a1 * c2 + a2 * c1 + (b1 * c2 + b2 * c1); ring
  zero_mul a := by
    cases a with | mk a1 a2 =>
    rw [DualPS.ext_iff]; constructor
    · exact zero_mul a1
    · change 0 * a2 + 0 * a1 = 0; ring
  mul_zero a := by
    cases a with | mk a1 a2 =>
    rw [DualPS.ext_iff]; constructor
    · exact mul_zero a1
    · change a1 * 0 + a2 * 0 = 0; ring
  mul_comm a b := by
    cases a with | mk a1 a2 => cases b with | mk b1 b2 =>
    rw [DualPS.ext_iff]; constructor
    · exact mul_comm a1 b1
    · change a1 * b2 + a2 * b1 = b1 * a2 + b2 * a1; ring
  nsmul_zero a := by cases a; rw [DualPS.ext_iff]; exact ⟨zero_smul _ _, zero_smul _ _⟩
  nsmul_succ n a := by cases a; rw [DualPS.ext_iff]; exact ⟨succ_nsmul _ _, succ_nsmul _ _⟩
  zsmul_zero' a := by cases a; rw [DualPS.ext_iff]; exact ⟨zero_smul _ _, zero_smul _ _⟩
  zsmul_succ' n a := by cases a; rw [DualPS.ext_iff]; exact ⟨succ_nsmul _ _, succ_nsmul _ _⟩
  zsmul_neg' n a := by
    cases a with | mk a1 a2 =>
    rw [DualPS.ext_iff]; constructor
    · change Int.negSucc n • a1 = -((n + 1 : ℕ) • a1); exact negSucc_zsmul a1 n
    · change Int.negSucc n • a2 = -((n + 1 : ℕ) • a2); exact negSucc_zsmul a2 n
  natCast_zero := by rw [DualPS.ext_iff]; exact ⟨Nat.cast_zero, rfl⟩
  natCast_succ n := by rw [DualPS.ext_iff]; exact ⟨Nat.cast_succ n, (add_zero 0).symm⟩
  intCast_ofNat n := by rw [DualPS.ext_iff]; exact ⟨Int.cast_natCast n, rfl⟩
  intCast_negSucc n := by rw [DualPS.ext_iff]; exact ⟨Int.cast_negSucc n, (neg_zero).symm⟩

noncomputable def dualOf : PowerSeries ℤ →+* DualPS where
  toFun p := ⟨p, 0⟩
  map_one' := rfl
  map_mul' p q := by rw [DualPS.ext_iff]; exact ⟨rfl, by change (0 : PowerSeries ℤ) = p * 0 + 0 * q; ring⟩
  map_zero' := rfl
  map_add' p q := by rw [DualPS.ext_iff]; exact ⟨rfl, (add_zero 0).symm⟩

lemma dualPS_val_mul (x y : DualPS) : (x * y).val = x.val * y.val := rfl
lemma dualPS_deriv_mul (x y : DualPS) : (x * y).deriv = x.val * y.deriv + x.deriv * y.val := rfl
lemma dualPS_val_add (x y : DualPS) : (x + y).val = x.val + y.val := rfl
lemma dualPS_deriv_add (x y : DualPS) : (x + y).deriv = x.deriv + y.deriv := rfl

lemma dualPS_val_prod {α : Type*} (s : Finset α) (f : α → DualPS) :
    (∏ i ∈ s, f i).val = ∏ i ∈ s, (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, dualPS_val_mul, ih]

lemma dualPS_deriv_sum {α : Type*} (s : Finset α) (f : α → DualPS) :
    (∑ i ∈ s, f i).deriv = ∑ i ∈ s, (f i).deriv := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, dualPS_deriv_add, ih]

lemma dualPS_pow_neg_one_pos (m : ℕ) :
    (⟨(-1 : PowerSeries ℤ), 1⟩ : DualPS) ^ m =
      ⟨(-1 : PowerSeries ℤ) ^ m, -(m : PowerSeries ℤ) * (-1 : PowerSeries ℤ) ^ m⟩ := by
  induction m with
  | zero =>
    rw [DualPS.ext_iff]
    exact ⟨(pow_zero _).symm, by change (0 : PowerSeries ℤ) = -((0 : ℕ) : PowerSeries ℤ) * (-1 : PowerSeries ℤ) ^ 0; simp⟩
  | succ k ih =>
    rw [pow_succ, ih, DualPS.ext_iff]
    constructor
    · change (-1 : PowerSeries ℤ) ^ k * (-1) = (-1) ^ (k + 1); rw [pow_succ]
    · change (-1 : PowerSeries ℤ) ^ k * 1 + -(k : PowerSeries ℤ) * (-1) ^ k * (-1) =
        -((k + 1 : ℕ) : PowerSeries ℤ) * (-1) ^ (k + 1)
      push_cast; rw [pow_succ]; ring

lemma dualPS_pow_neg_one_neg (m : ℕ) :
    (⟨(-1 : PowerSeries ℤ), -1⟩ : DualPS) ^ m =
      ⟨(-1 : PowerSeries ℤ) ^ m, (m : PowerSeries ℤ) * (-1 : PowerSeries ℤ) ^ m⟩ := by
  induction m with
  | zero =>
    rw [DualPS.ext_iff]
    exact ⟨(pow_zero _).symm, by change (0 : PowerSeries ℤ) = ((0 : ℕ) : PowerSeries ℤ) * (-1 : PowerSeries ℤ) ^ 0; simp⟩
  | succ k ih =>
    rw [pow_succ, ih, DualPS.ext_iff]
    constructor
    · change (-1 : PowerSeries ℤ) ^ k * (-1) = (-1) ^ (k + 1); rw [pow_succ]
    · change (-1 : PowerSeries ℤ) ^ k * (-1) + (k : PowerSeries ℤ) * (-1) ^ k * (-1) =
        ((k + 1 : ℕ) : PowerSeries ℤ) * (-1) ^ (k + 1)
      push_cast; rw [pow_succ]; ring

lemma fk1_cube_eq_jacobiCube : fk 1 ^ 3 = jacobiCube := by
  apply substPow_injective (k := 2) (by omega)
  rw [substPow_pow (by omega), substPow_fk (by omega) (by omega)]
  norm_num
  apply mul_left_cancel_of_coeff_zero_eq_one (u := fk 2) (fk_coeff_zero 2)
  ext d
  let N := 2 * d + 2
  let z : DualPS := ⟨-1, 1⟩
  let zInv : DualPS := ⟨-1, -1⟩
  have hz : z * zInv = 1 := by
    rw [DualPS.ext_iff]; constructor
    · change (-1 : PowerSeries ℤ) * (-1) = 1; ring
    · change (-1 : PowerSeries ℤ) * (-1) + 1 * (-1) = 0; ring
  have hjtp := finite_jtp_shift_ring dualOf (a := 1) (b := 1) (by omega) (by omega) z zInv hz N
  have hderiv := congr_arg DualPS.deriv hjtp
  have hmul : (∏ n ∈ Finset.Icc 1 N,
        (1 + z * dualOf (PowerSeries.X ^ (1 * (2 * n - 1) + 1))) *
        (1 + zInv * dualOf (PowerSeries.X ^ (1 * (2 * n - 1) - 1)))).deriv * (fk 2 ^ 2) =
      (∑ r ∈ Finset.range (2 * N + 1),
        (if N ≤ r then z ^ (r - N) else zInv ^ (N - r)) *
          dualOf (PowerSeries.X ^ (((1 : ℤ) * ((r : ℤ) - N) ^ 2 + (1 : ℤ) * ((r : ℤ) - N)).toNat) *
            qBinom (2 * N) r (PowerSeries.X ^ (2 * 1)))).deriv * (fk 2 ^ 2) :=
    congr_arg (· * fk 2 ^ 2) hderiv
  have hcoeff := congr_arg (fun f : PowerSeries ℤ => f.coeff d) hmul
  -- Evaluate LHS deriv: equals -(fkTrunc 2 N * fkTrunc 2 (N - 1))
  have hlhs_deriv : (∏ n ∈ Finset.Icc 1 N,
        (1 + z * dualOf (PowerSeries.X ^ (1 * (2 * n - 1) + 1))) *
        (1 + zInv * dualOf (PowerSeries.X ^ (1 * (2 * n - 1) - 1)))).deriv =
      -(fkTrunc 2 N * fkTrunc 2 (N - 1)) := by
    rw [Finset.prod_mul_distrib]
    have hsplit : Finset.Icc 1 N = insert 1 ((Finset.Icc 1 (N - 1)).image (· + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
      constructor
      · intro hx
        rcases eq_or_lt_of_le hx.1 with rfl | hgt
        · left; rfl
        · right; exact ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
      · rintro (rfl | ⟨m, ⟨h1, h2⟩, rfl⟩) <;> omega
    have hnot : (1 : ℕ) ∉ (Finset.Icc 1 (N - 1)).image (· + 1) := by
      simp only [Finset.mem_image, Finset.mem_Icc, not_exists, not_and]
      intro m hm; omega
    have hbase : (1 + zInv * dualOf (PowerSeries.X ^ (1 * (2 * 1 - 1) - 1))) = ⟨0, -1⟩ := by
      rw [DualPS.ext_iff]; constructor
      · change (1 : PowerSeries ℤ) + (-1) * (PowerSeries.X ^ 0) = 0; simp
      · change (0 : PowerSeries ℤ) + ((-1) * 0 + (-1) * (PowerSeries.X ^ 0)) = -1; simp
    conv_lhs => arg 1; arg 2; rw [hsplit, Finset.prod_insert hnot]
    set P1 : DualPS := ∏ n ∈ Finset.Icc 1 N,
      (1 + z * dualOf (PowerSeries.X ^ (1 * (2 * n - 1) + 1)))
    set P2 : DualPS := ∏ n ∈ (Finset.Icc 1 (N - 1)).image (· + 1),
      (1 + zInv * dualOf (PowerSeries.X ^ (1 * (2 * n - 1) - 1)))
    rw [hbase, show P1 * (⟨0, -1⟩ * P2) = ⟨0, -1⟩ * (P1 * P2) by ring, dualPS_deriv_mul]
    have hzero : (⟨0, -1⟩ : DualPS).val = 0 := rfl
    have hneg1 : (⟨0, -1⟩ : DualPS).deriv = -1 := rfl
    rw [hzero, hneg1, zero_mul, zero_add, dualPS_val_mul, neg_one_mul]
    congr 1
    have hP1 : P1.val = fkTrunc 2 N := by
      dsimp only [P1]; rw [dualPS_val_prod]; unfold fkTrunc
      refine Finset.prod_congr rfl fun n hn => ?_
      have hn1 := (Finset.mem_Icc.mp hn).1
      change (1 : PowerSeries ℤ) + (-1) * PowerSeries.X ^ (1 * (2 * n - 1) + 1) = 1 - PowerSeries.X ^ (2 * n)
      rw [show 1 * (2 * n - 1) + 1 = 2 * n by omega]; ring
    have hP2 : P2.val = fkTrunc 2 (N - 1) := by
      dsimp only [P2]; rw [dualPS_val_prod, Finset.prod_image (by intro x _ y _ hxy; dsimp at hxy; omega)]
      unfold fkTrunc
      refine Finset.prod_congr rfl fun m _ => ?_
      change (1 : PowerSeries ℤ) + (-1) * PowerSeries.X ^ (1 * (2 * (m + 1) - 1) - 1) = 1 - PowerSeries.X ^ (2 * m)
      rw [show 1 * (2 * (m + 1) - 1) - 1 = 2 * m by omega]; ring
    rw [hP1, hP2]
  have hlhs : ((∏ n ∈ Finset.Icc 1 N,
        (1 + z * dualOf (PowerSeries.X ^ (1 * (2 * n - 1) + 1))) *
        (1 + zInv * dualOf (PowerSeries.X ^ (1 * (2 * n - 1) - 1)))).deriv * (fk 2 ^ 2)).coeff d =
      -(fk 2 * fk 2 ^ 3).coeff d := by
    rw [hlhs_deriv, neg_mul, map_neg]
    congr 1
    have hstep1 : ∀ j ≤ d, (fkTrunc 2 N * fkTrunc 2 (N - 1)).coeff j = (fk 2 * fk 2).coeff j :=
      coeff_mul_congr (fun i hi => (fk_coeff_eq_trunc (by omega) (by omega)).symm)
        (fun i hi => (fk_coeff_eq_trunc (by omega) (by omega)).symm)
    rw [coeff_mul_congr (d := d) hstep1 (fun _ _ => rfl) d (le_refl d)]
    congr 1; ring
  -- Evaluate RHS deriv * fk 2 ^ 2 at coeff d: equals -(fk 2 * substPow 2 jacobiCube).coeff d
  have hrhs : ((∑ r ∈ Finset.range (2 * N + 1),
        (if N ≤ r then z ^ (r - N) else zInv ^ (N - r)) *
          dualOf (PowerSeries.X ^ (((1 : ℤ) * ((r : ℤ) - N) ^ 2 + (1 : ℤ) * ((r : ℤ) - N)).toNat) *
            qBinom (2 * N) r (PowerSeries.X ^ (2 * 1)))).deriv * (fk 2 ^ 2)).coeff d =
      -(fk 2 * substPow 2 jacobiCube).coeff d := by
    rw [dualPS_deriv_sum, Finset.sum_mul, map_sum]
    have hterm : ∀ r ∈ Finset.range (2 * N + 1),
        (((if N ≤ r then z ^ (r - N) else zInv ^ (N - r)) *
          dualOf (PowerSeries.X ^ (((1 : ℤ) * ((r : ℤ) - N) ^ 2 + (1 : ℤ) * ((r : ℤ) - N)).toNat) *
            qBinom (2 * N) r (PowerSeries.X ^ (2 * 1)))).deriv * (fk 2 ^ 2)).coeff d =
        (if (N - (d + 1) ≤ r ∧ r ≤ N + d) then
          ((if N ≤ r then z ^ (r - N) else zInv ^ (N - r)).deriv *
            PowerSeries.X ^ ((((r : ℤ) - N) ^ 2 + ((r : ℤ) - N)).toNat) * fk 2).coeff d
        else 0) := by
      intro r hr
      have hrb := Finset.mem_range.mp hr
      rw [dualPS_deriv_mul]
      change (((if N ≤ r then z ^ (r - N) else zInv ^ (N - r)).val * 0 +
          (if N ≤ r then z ^ (r - N) else zInv ^ (N - r)).deriv *
            (PowerSeries.X ^ (((1 : ℤ) * ((r : ℤ) - N) ^ 2 + (1 : ℤ) * ((r : ℤ) - N)).toNat) *
              qBinom (2 * N) r (PowerSeries.X ^ (2 * 1)))) * (fk 2 ^ 2)).coeff d = _
      simp only [mul_zero, zero_add, one_mul]
      by_cases hsmall : N - (d + 1) ≤ r ∧ r ≤ N + d
      · rw [if_pos hsmall]
        have hr1 : d ≤ r := by omega
        have hr2 : d ≤ 2 * N - r := by omega
        rw [show (if N ≤ r then z ^ (r - N) else zInv ^ (N - r)).deriv *
              (PowerSeries.X ^ ((((r : ℤ) - N) ^ 2 + ((r : ℤ) - N)).toNat) *
                qBinom (2 * N) r (PowerSeries.X ^ (2 * 1))) * (fk 2 ^ 2) =
            ((if N ≤ r then z ^ (r - N) else zInv ^ (N - r)).deriv *
              PowerSeries.X ^ ((((r : ℤ) - N) ^ 2 + ((r : ℤ) - N)).toNat) * fk 2) *
              (qBinom (2 * N) r (PowerSeries.X ^ 2) * fk 2) by simp [sq]; ring]
        have hq := qBinom_mul_fk_coeff_eq (a := 2) (d := d) (m := 2 * N) (r := r) (by omega) (by omega) hr1 hr2
        rw [coeff_mul_congr (d := d) (fun _ _ => rfl) hq d (le_refl d), mul_one]
      · rw [if_neg hsmall]
        rw [show (if N ≤ r then z ^ (r - N) else zInv ^ (N - r)).deriv *
              (PowerSeries.X ^ ((((r : ℤ) - N) ^ 2 + ((r : ℤ) - N)).toNat) *
                qBinom (2 * N) r (PowerSeries.X ^ (2 * 1))) * (fk 2 ^ 2) =
            PowerSeries.X ^ ((((r : ℤ) - N) ^ 2 + ((r : ℤ) - N)).toNat) *
              ((if N ≤ r then z ^ (r - N) else zInv ^ (N - r)).deriv *
                qBinom (2 * N) r (PowerSeries.X ^ (2 * 1)) * fk 2 ^ 2) by ring]
        apply coeff_X_pow_mul_eq_zero_of_lt
        have hnonneg : 0 ≤ ((r : ℤ) - N) ^ 2 + ((r : ℤ) - N) := by
          have := quad_nonneg (a := 1) (b := 1) (le_refl 1) ((r : ℤ) - N); simpa using this
        have hgt : (d : ℤ) < ((r : ℤ) - N) ^ 2 + ((r : ℤ) - N) := by
          rcases not_and_or.mp hsmall with h1 | h2
          · have : (r : ℤ) - N ≤ -(d : ℤ) - 2 := by omega
            nlinarith
          · have : (d : ℤ) + 1 ≤ (r : ℤ) - N := by omega
            nlinarith
        omega
    rw [Finset.sum_congr rfl hterm]
    have hsplit_sum : ∑ r ∈ Finset.range (2 * N + 1),
          (if (N - (d + 1) ≤ r ∧ r ≤ N + d) then
            ((if N ≤ r then z ^ (r - N) else zInv ^ (N - r)).deriv *
              PowerSeries.X ^ ((((r : ℤ) - N) ^ 2 + ((r : ℤ) - N)).toNat) * fk 2).coeff d
          else 0) =
        ∑ r ∈ Finset.Icc (N - (d + 1)) (N + d),
          ((if N ≤ r then z ^ (r - N) else zInv ^ (N - r)).deriv *
            PowerSeries.X ^ ((((r : ℤ) - N) ^ 2 + ((r : ℤ) - N)).toNat) * fk 2).coeff d := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    rw [hsplit_sum]
    have hIcc_split : Finset.Icc (N - (d + 1)) (N + d) =
        (Finset.range (d + 1)).image (fun k => N + k) ∪ (Finset.range (d + 1)).image (fun k => N - 1 - k) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hr
        by_cases h : N ≤ r
        · left; exact ⟨r - N, by omega, by omega⟩
        · right; exact ⟨N - 1 - r, by omega, by omega⟩
      · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) <;> omega
    have hdisj : Disjoint ((Finset.range (d + 1)).image (fun k => N + k))
        ((Finset.range (d + 1)).image (fun k => N - 1 - k)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_image, Finset.mem_range] at hx1 hx2
      obtain ⟨a, _, rfl⟩ := hx1
      obtain ⟨b, _, hb⟩ := hx2
      omega
    rw [hIcc_split, Finset.sum_union hdisj,
      Finset.sum_image (by intro x _ y _ hxy; dsimp at hxy; omega),
      Finset.sum_image (by intro x hx y hy hxy; simp only [Finset.mem_coe, Finset.mem_range] at hx hy; dsimp at hxy; omega),
      ← Finset.sum_add_distrib]
    have hpair_term : ∀ k ∈ Finset.range (d + 1),
        ((if N ≤ N + k then z ^ (N + k - N) else zInv ^ (N - (N + k))).deriv *
          PowerSeries.X ^ ((((N + k : ℕ) : ℤ) - N) ^ 2 + (((N + k : ℕ) : ℤ) - N)).toNat * fk 2).coeff d +
        ((if N ≤ N - 1 - k then z ^ (N - 1 - k - N) else zInv ^ (N - (N - 1 - k))).deriv *
          PowerSeries.X ^ ((((N - 1 - k : ℕ) : ℤ) - N) ^ 2 + (((N - 1 - k : ℕ) : ℤ) - N)).toNat * fk 2).coeff d =
        -(((((-1 : ℤ) ^ k * (2 * (k : ℤ) + 1) : ℤ) : PowerSeries ℤ) *
          PowerSeries.X ^ (k * (k + 1)) * fk 2).coeff d) := by
      intro k hk
      have hk' := Finset.mem_range.mp hk
      have heq1 : ((((N + k : ℕ) : ℤ) - N) ^ 2 + (((N + k : ℕ) : ℤ) - N)).toNat = k * (k + 1) := by
        rw [show ((N + k : ℕ) : ℤ) - N = k by omega]
        zify; rw [Int.toNat_of_nonneg (by positivity)]; ring
      have heq2 : ((((N - 1 - k : ℕ) : ℤ) - N) ^ 2 + (((N - 1 - k : ℕ) : ℤ) - N)).toNat = k * (k + 1) := by
        have hcast : ((N - 1 - k : ℕ) : ℤ) - (N : ℤ) = -((k : ℤ) + 1) := by omega
        have hnn : 0 ≤ (((N - 1 - k : ℕ) : ℤ) - N) ^ 2 + (((N - 1 - k : ℕ) : ℤ) - N) := by
          have := quad_nonneg (a := 1) (b := 1) (le_refl 1) (((N - 1 - k : ℕ) : ℤ) - N); simpa using this
        zify; rw [Int.toNat_of_nonneg hnn, hcast]; push_cast; ring
      rw [if_pos (by omega), if_neg (by omega),
        show N + k - N = k by omega, show N - (N - 1 - k) = k + 1 by omega,
        heq1, heq2, dualPS_pow_neg_one_pos k, dualPS_pow_neg_one_neg (k + 1)]
      dsimp only
      rw [← map_add, ← map_neg]
      congr 1
      push_cast; rw [pow_succ]; ring
    rw [Finset.sum_congr rfl hpair_term, Finset.sum_neg_distrib]
    congr 1
    rw [mul_comm (fk 2)]
    have hjac : (substPow 2 jacobiCube * fk 2).coeff d =
        ((∑ k ∈ Finset.range (d + 1),
          ((((-1 : ℤ) ^ k * (2 * (k : ℤ) + 1) : ℤ) : PowerSeries ℤ) * PowerSeries.X ^ (k * (k + 1)))) * fk 2).coeff d := by
      refine coeff_mul_congr (d := d) (fun j hj => ?_) (fun _ _ => rfl) d (le_refl d)
      rw [substPow_coeff, map_sum]
      by_cases h2 : 2 ∣ j
      · rw [if_pos h2]
        obtain ⟨m, rfl⟩ := h2
        unfold jacobiCube
        rw [PowerSeries.coeff_mk, show 2 * m / 2 = m by omega]
        have hsub : Finset.range (m + 1) ⊆ Finset.range (d + 1) := Finset.range_mono (by omega)
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [show ((((-1 : ℤ) ^ k * (2 * (k : ℤ) + 1) : ℤ) : PowerSeries ℤ) * PowerSeries.X ^ (k * (k + 1))) =
            PowerSeries.C ((-1 : ℤ) ^ k * (2 * (k : ℤ) + 1)) * PowerSeries.X ^ (k * (k + 1)) by simp,
            PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
          have htri : 2 ∣ k * (k + 1) := by
            rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
            · exact ⟨t * (2 * t + 1), by ring⟩
            · exact ⟨(2 * t + 1) * (t + 1), by ring⟩
          have hiff : k * (k + 1) / 2 = m ↔ 2 * m = k * (k + 1) := by
            obtain ⟨t, ht⟩ := htri; omega
          by_cases h : k * (k + 1) / 2 = m
          · rw [if_pos h, if_pos (hiff.mp h), mul_one]
          · rw [if_neg h, if_neg (fun hc => h (hiff.mpr hc)), mul_zero]
        · intro k hk hnot
          simp only [Finset.mem_range] at hk hnot
          rw [show ((((-1 : ℤ) ^ k * (2 * (k : ℤ) + 1) : ℤ) : PowerSeries ℤ) * PowerSeries.X ^ (k * (k + 1))) =
            PowerSeries.C ((-1 : ℤ) ^ k * (2 * (k : ℤ) + 1)) * PowerSeries.X ^ (k * (k + 1)) by simp,
            PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
          have hgt : 2 * m < k * (k + 1) := by nlinarith
          simp [show 2 * m ≠ k * (k + 1) by omega]
      · rw [if_neg h2]
        symm
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [show ((((-1 : ℤ) ^ k * (2 * (k : ℤ) + 1) : ℤ) : PowerSeries ℤ) * PowerSeries.X ^ (k * (k + 1))) =
          PowerSeries.C ((-1 : ℤ) ^ k * (2 * (k : ℤ) + 1)) * PowerSeries.X ^ (k * (k + 1)) by simp,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
        have htri : 2 ∣ k * (k + 1) := by
          rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · exact ⟨t * (2 * t + 1), by ring⟩
          · exact ⟨(2 * t + 1) * (t + 1), by ring⟩
        have hne : j ≠ k * (k + 1) := fun h => h2 (h ▸ htri)
        simp [hne]
    rw [hjac, Finset.sum_mul, map_sum]
  have hneg : -(fk 2 * fk 2 ^ 3).coeff d = -(fk 2 * substPow 2 jacobiCube).coeff d := by
    rw [← hlhs, hcoeff, hrhs]
  omega


-- ========== Part 5 ==========


/-! Part 3: Sign-Reversing Involution for `[q^(4n+3)] (psi * substPow 3 psi * fk 2 ^ 2) = 0` -/

lemma sum_eq_zero_of_sign_reversing_involution {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → α) (g : α → ℤ)
    (hmem : ∀ x ∈ s, f x ∈ s)
    (hinv : ∀ x ∈ s, f (f x) = x)
    (hneg : ∀ x ∈ s, g (f x) = -g x) :
    ∑ x ∈ s, g x = 0 := by
  have h1 : ∑ x ∈ s, g x = ∑ x ∈ s, g (f x) := by
    refine Finset.sum_bij (fun x _ => f x) hmem ?_ ?_ (fun x hx => by rw [hinv x hx])
    · intro a ha b hb hab
      have := congr_arg f hab
      rwa [hinv a ha, hinv b hb] at this
    · intro b hb
      exact ⟨f b, hmem b hb, hinv b hb⟩
  have h2 : ∑ x ∈ s, g (f x) = -(∑ x ∈ s, g x) := by
    rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib]
  omega

def invTriple (p : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  let x := p.1; let y := p.2.1; let c := p.2.2
  if (x + y) % 4 = 0 then
    let k := (x + y) / 4
    let d := (x - 3 * y) / 8
    (3 * k + 2 * c, k - 2 * c, d)
  else
    let k := (x - y) / 4
    let d := (x + 3 * y) / 8
    (3 * k + 2 * c, 2 * c - k, d)

lemma odd_sq_mod_8 (k : ℤ) (hk : k % 2 = 1) : k ^ 2 % 8 = 1 := by
  have h : k = 2 * (k / 2) + 1 := by omega
  set q := k / 2
  have hq : k ^ 2 = 4 * q * (q + 1) + 1 := by rw [h]; ring
  have hev : (q * (q + 1)) % 2 = 0 := by
    have : q % 2 = 0 ∨ q % 2 = 1 := by omega
    rcases this with h0 | h1
    · let t := q / 2
      have ht : q = 2 * t := by omega
      have hmul : q * (q + 1) = 2 * (t * (q + 1)) := by rw [ht]; ring
      omega
    · let t := (q + 1) / 2
      have ht : q + 1 = 2 * t := by omega
      have hmul : q * (q + 1) = 2 * (q * t) := by rw [ht]; ring
      omega
  have : (4 * q * (q + 1)) % 8 = 0 := by
    have hmul : 4 * q * (q + 1) = 4 * (q * (q + 1)) := by ring
    omega
  omega

lemma neg_one_pow_natAbs_neg_of_odd_sum {c d : ℤ} (h : (c + d) % 2 = 1) :
    (-1 : ℤ) ^ d.natAbs = -((-1 : ℤ) ^ c.natAbs) := by
  have hc : c.natAbs % 2 = (c % 2).toNat := by omega
  have hd : d.natAbs % 2 = (d % 2).toNat := by omega
  have hpar : (c.natAbs % 2 = 0 ∧ d.natAbs % 2 = 1) ∨ (c.natAbs % 2 = 1 ∧ d.natAbs % 2 = 0) := by omega
  rcases hpar with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have he : Even c.natAbs := Nat.even_iff.mpr h1
    have ho : Odd d.natAbs := Nat.odd_iff.mpr h2
    rw [he.neg_one_pow, ho.neg_one_pow]
  · have ho : Odd c.natAbs := Nat.odd_iff.mpr h1
    have he : Even d.natAbs := Nat.even_iff.mpr h2
    rw [he.neg_one_pow, ho.neg_one_pow]; ring

lemma invTriple_props (n : ℕ) (p : ℤ × ℤ × ℤ)
    (hx : p.1 % 2 = 1) (hy : p.2.1 % 2 = 1)
    (heq : p.1 ^ 2 + 3 * p.2.1 ^ 2 + 16 * p.2.2 ^ 2 = 32 * (n : ℤ) + 28) :
    (invTriple p).1 % 2 = 1 ∧
    (invTriple p).2.1 % 2 = 1 ∧
    (invTriple p).1 ^ 2 + 3 * (invTriple p).2.1 ^ 2 + 16 * (invTriple p).2.2 ^ 2 = 32 * (n : ℤ) + 28 ∧
    invTriple (invTriple p) = p ∧
    (-1 : ℤ) ^ (invTriple p).2.2.natAbs = -((-1 : ℤ) ^ p.2.2.natAbs) := by
  rcases p with ⟨x, y, c⟩
  dsimp only at hx hy heq ⊢
  unfold invTriple
  dsimp only
  by_cases h4 : (x + y) % 4 = 0
  · rw [if_pos h4]
    set k := (x + y) / 4
    have hxy : x + y = 4 * k := by omega
    set w := x - 3 * k
    have hx_eq : x = 3 * k + w := by omega
    have hy_eq : y = k - w := by omega
    have hquad : 3 * k ^ 2 + w ^ 2 + 4 * c ^ 2 = 8 * (n : ℤ) + 7 := by
      have : x ^ 2 + 3 * y ^ 2 = 4 * (3 * k ^ 2 + w ^ 2) := by rw [hx_eq, hy_eq]; ring
      linarith
    have hk_odd : k % 2 = 1 := by
      by_contra hne
      have hk0 : k % 2 = 0 := by omega
      have hw1 : w % 2 = 1 := by omega
      have hk4 : (k ^ 2) % 4 = 0 := by
        let t := k / 2
        have h1 : k = 2 * t := by omega
        have h2 : k ^ 2 = 4 * (t ^ 2) := by rw [h1]; ring
        omega
      have hw4 : (w ^ 2) % 4 = 1 := by
        let t := w / 2
        have h1 : w = 2 * t + 1 := by omega
        have h2 : w ^ 2 = 4 * (t ^ 2 + t) + 1 := by rw [h1]; ring
        omega
      omega
    have hw_even : w % 2 = 0 := by omega
    set d := (x - 3 * y) / 8
    have hd_eq : x - 3 * y = 8 * d := by
      have : x - 3 * y = 4 * w := by rw [hx_eq, hy_eq]; ring
      omega
    have hw_eq : w = 2 * d := by
      have : x - 3 * y = 4 * w := by rw [hx_eq, hy_eq]; ring
      omega
    have hquad2 : 3 * k ^ 2 + 4 * d ^ 2 + 4 * c ^ 2 = 8 * (n : ℤ) + 7 := by
      rw [hw_eq] at hquad; linarith
    have hk_sq8 : k ^ 2 % 8 = 1 := odd_sq_mod_8 k hk_odd
    have hdc_odd : (c + d) % 2 = 1 := by
      have hsum4 : 4 * (d ^ 2 + c ^ 2) = 8 * (n : ℤ) + 7 - 3 * k ^ 2 := by linarith
      have hsum : (d ^ 2 + c ^ 2) % 2 = 1 := by omega
      have hsq : (c + d) ^ 2 = (d ^ 2 + c ^ 2) + 2 * (c * d) := by ring
      have hsq2 : ((c + d) ^ 2) % 2 = 1 := by omega
      by_contra hne
      have hev : (c + d) % 2 = 0 := by omega
      let t := (c + d) / 2
      have h1 : c + d = 2 * t := by omega
      have h2 : (c + d) ^ 2 = 4 * (t ^ 2) := by rw [h1]; ring
      omega
    dsimp only
    refine ⟨by omega, by omega, ?_, ?_, neg_one_pow_natAbs_neg_of_odd_sum hdc_odd⟩
    · linarith [show (3 * k + 2 * c) ^ 2 + 3 * (k - 2 * c) ^ 2 + 16 * d ^ 2 =
        4 * (3 * k ^ 2 + 4 * d ^ 2 + 4 * c ^ 2) by ring]
    · have h4' : (3 * k + 2 * c + (k - 2 * c)) % 4 = 0 := by omega
      rw [if_pos h4']
      have hk' : (3 * k + 2 * c + (k - 2 * c)) / 4 = k := by omega
      have hd' : (3 * k + 2 * c - 3 * (k - 2 * c)) / 8 = c := by omega
      rw [hk', hd']
      ext <;> dsimp only <;> omega
  · rw [if_neg h4]
    have h4m : (x - y) % 4 = 0 := by omega
    set k := (x - y) / 4
    have hxy : x - y = 4 * k := by omega
    set w := x - 3 * k
    have hx_eq : x = 3 * k + w := by omega
    have hy_eq : y = w - k := by omega
    have hquad : 3 * k ^ 2 + w ^ 2 + 4 * c ^ 2 = 8 * (n : ℤ) + 7 := by
      have : x ^ 2 + 3 * y ^ 2 = 4 * (3 * k ^ 2 + w ^ 2) := by rw [hx_eq, hy_eq]; ring
      linarith
    have hk_odd : k % 2 = 1 := by
      by_contra hne
      have hk0 : k % 2 = 0 := by omega
      have hw1 : w % 2 = 1 := by omega
      have hk4 : (k ^ 2) % 4 = 0 := by
        let t := k / 2
        have h1 : k = 2 * t := by omega
        have h2 : k ^ 2 = 4 * (t ^ 2) := by rw [h1]; ring
        omega
      have hw4 : (w ^ 2) % 4 = 1 := by
        let t := w / 2
        have h1 : w = 2 * t + 1 := by omega
        have h2 : w ^ 2 = 4 * (t ^ 2 + t) + 1 := by rw [h1]; ring
        omega
      omega
    have hw_even : w % 2 = 0 := by omega
    set d := (x + 3 * y) / 8
    have hd_eq : x + 3 * y = 8 * d := by
      have : x + 3 * y = 4 * w := by rw [hx_eq, hy_eq]; ring
      omega
    have hw_eq : w = 2 * d := by
      have : x + 3 * y = 4 * w := by rw [hx_eq, hy_eq]; ring
      omega
    have hquad2 : 3 * k ^ 2 + 4 * d ^ 2 + 4 * c ^ 2 = 8 * (n : ℤ) + 7 := by
      rw [hw_eq] at hquad; linarith
    have hk_sq8 : k ^ 2 % 8 = 1 := odd_sq_mod_8 k hk_odd
    have hdc_odd : (c + d) % 2 = 1 := by
      have hsum4 : 4 * (d ^ 2 + c ^ 2) = 8 * (n : ℤ) + 7 - 3 * k ^ 2 := by linarith
      have hsum : (d ^ 2 + c ^ 2) % 2 = 1 := by omega
      have hsq : (c + d) ^ 2 = (d ^ 2 + c ^ 2) + 2 * (c * d) := by ring
      have hsq2 : ((c + d) ^ 2) % 2 = 1 := by omega
      by_contra hne
      have hev : (c + d) % 2 = 0 := by omega
      let t := (c + d) / 2
      have h1 : c + d = 2 * t := by omega
      have h2 : (c + d) ^ 2 = 4 * (t ^ 2) := by rw [h1]; ring
      omega
    dsimp only
    refine ⟨by omega, by omega, ?_, ?_, neg_one_pow_natAbs_neg_of_odd_sum hdc_odd⟩
    · linarith [show (3 * k + 2 * c) ^ 2 + 3 * (2 * c - k) ^ 2 + 16 * d ^ 2 =
        4 * (3 * k ^ 2 + 4 * d ^ 2 + 4 * c ^ 2) by ring]
    · have h4' : (3 * k + 2 * c + (2 * c - k)) % 4 ≠ 0 := by omega
      rw [if_neg h4']
      have hk' : (3 * k + 2 * c - (2 * c - k)) / 4 = k := by omega
      have hd' : (3 * k + 2 * c + 3 * (2 * c - k)) / 8 = c := by omega
      rw [hk', hd']
      ext <;> dsimp only <;> omega

def intIcc (B : ℕ) : Finset ℤ :=
  (Finset.range (2 * B + 1)).image (fun i : ℕ => (i : ℤ) - (B : ℤ))

lemma mem_intIcc {B : ℕ} {x : ℤ} : x ∈ intIcc B ↔ -(B : ℤ) ≤ x ∧ x ≤ (B : ℤ) := by
  unfold intIcc
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · intro ⟨h1, h2⟩; exact ⟨(x + (B : ℤ)).toNat, by omega, by omega⟩

lemma two_mul_psi_coeff_eq_sum (a B : ℕ) (hB : 2 * a + 1 ≤ B) :
    2 * psi.coeff a = ∑ x ∈ intIcc B, if x % 2 = 1 ∧ x ^ 2 = 8 * (a : ℤ) + 1 then (1 : ℤ) else 0 := by
  unfold psi
  rw [PowerSeries.coeff_mk, Finset.mul_sum]
  -- Split Icc (-B) B into positive and negative odd integers, or map k ↦ 2k+1 and -(2k+1)
  let posImg := (Finset.range (a + 1)).image (fun k : ℕ => (2 * k + 1 : ℤ))
  let negImg := (Finset.range (a + 1)).image (fun k : ℕ => -(2 * k + 1 : ℤ))
  have hsub : posImg ∪ negImg ⊆ intIcc B := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, posImg, negImg, mem_intIcc] at hx ⊢
    rcases hx with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ <;> omega
  rw [← Finset.sum_subset hsub]
  · have hdisj : Disjoint posImg negImg := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_image, Finset.mem_range, posImg, negImg] at hx1 hx2
      obtain ⟨k1, _, rfl⟩ := hx1; obtain ⟨k2, _, h⟩ := hx2; omega
    rw [Finset.sum_union hdisj,
      Finset.sum_image (by intro x _ y _ hxy; dsimp at hxy; omega),
      Finset.sum_image (by intro x _ y _ hxy; dsimp at hxy; omega),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have htri : 2 ∣ k * (k + 1) := by
      rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨t * (2 * t + 1), by ring⟩
      · exact ⟨(2 * t + 1) * (t + 1), by ring⟩
    have hiff : k * (k + 1) / 2 = a ↔ ((2 * (k : ℤ) + 1) ^ 2 = 8 * (a : ℤ) + 1) := by
      obtain ⟨t, ht⟩ := htri
      have h1 : k * (k + 1) / 2 = t := by omega
      have h2 : (2 * (k : ℤ) + 1) ^ 2 = 8 * (t : ℤ) + 1 := by
        have ht' : (k : ℤ) * ((k : ℤ) + 1) = 2 * (t : ℤ) := by exact_mod_cast ht
        nlinarith
      omega
    have hodd1 : (2 * (k : ℤ) + 1) % 2 = 1 := by omega
    have hodd2 : (-(2 * (k : ℤ) + 1)) % 2 = 1 := by omega
    have hsq : (-(2 * (k : ℤ) + 1)) ^ 2 = (2 * (k : ℤ) + 1) ^ 2 := by ring
    by_cases h : k * (k + 1) / 2 = a
    · rw [if_pos h, if_pos ⟨hodd1, hiff.mp h⟩, if_pos ⟨hodd2, hsq.trans (hiff.mp h)⟩]; ring
    · rw [if_neg h, if_neg (fun hc => h (hiff.mpr hc.2)), if_neg (fun hc => h (hiff.mpr (hsq ▸ hc.2)))]; ring
  · intro x hx hnot
    by_cases hcond : x % 2 = 1 ∧ x ^ 2 = 8 * (a : ℤ) + 1
    · exfalso; apply hnot
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, posImg, negImg]
      rcases le_or_gt 0 x with hx0 | hx0
      · left
        refine ⟨((x - 1) / 2).toNat, ?_, by omega⟩
        have hlt : x ≤ 2 * (a : ℤ) + 1 := by nlinarith [hcond.2]
        omega
      · right
        refine ⟨((-x - 1) / 2).toNat, ?_, by omega⟩
        have hlt : -x ≤ 2 * (a : ℤ) + 1 := by nlinarith [hcond.2]
        omega
    · rw [if_neg hcond]

lemma two_mul_substPow3_psi_coeff_eq_sum (b B : ℕ) (hB : 2 * b + 1 ≤ B) :
    2 * (substPow 3 psi).coeff b =
      ∑ y ∈ intIcc B, if y % 2 = 1 ∧ 3 * y ^ 2 = 8 * (b : ℤ) + 3 then (1 : ℤ) else 0 := by
  rw [substPow_coeff]
  by_cases h3 : 3 ∣ b
  · rw [if_pos h3]
    obtain ⟨m, rfl⟩ := h3
    rw [show 3 * m / 3 = m by omega, two_mul_psi_coeff_eq_sum m B (by omega)]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hiff : y ^ 2 = 8 * (m : ℤ) + 1 ↔ 3 * y ^ 2 = 8 * ((3 * m : ℕ) : ℤ) + 3 := by push_cast; omega
    by_cases h : y % 2 = 1 ∧ y ^ 2 = 8 * (m : ℤ) + 1
    · rw [if_pos h, if_pos ⟨h.1, hiff.mp h.2⟩]
    · rw [if_neg h, if_neg (fun hc => h ⟨hc.1, hiff.mpr hc.2⟩)]
  · rw [if_neg h3, mul_zero]
    symm
    refine Finset.sum_eq_zero fun y _ => ?_
    have hno : ¬ (y % 2 = 1 ∧ 3 * y ^ 2 = 8 * (b : ℤ) + 3) := by
      rintro ⟨_, heq⟩
      apply h3
      have : (b : ℤ) % 3 = 0 := by omega
      omega
    rw [if_neg hno]

lemma substPow2_phiNeg_coeff_eq_sum (r B : ℕ) (hB : r ≤ B) :
    (substPow 2 phiNeg).coeff r =
      ∑ c ∈ intIcc B, if 16 * c ^ 2 = 8 * (r : ℤ) then (-1 : ℤ) ^ c.natAbs else 0 := by
  rw [substPow_coeff]
  by_cases h2 : 2 ∣ r
  · rw [if_pos h2]
    obtain ⟨m, rfl⟩ := h2
    unfold phiNeg
    rw [PowerSeries.coeff_mk, show 2 * m / 2 = m by omega]
    let S0 : Finset ℤ := insert (0 : ℤ)
      ((Finset.Icc 1 m).image (fun k : ℕ => (k : ℤ)) ∪ (Finset.Icc 1 m).image (fun k : ℕ => -(k : ℤ)))
    have hsub : S0 ⊆ intIcc B := by
      intro c hc
      simp only [S0, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_Icc, mem_intIcc] at hc ⊢
      rcases hc with rfl | ⟨k, ⟨h1, h2⟩, rfl⟩ | ⟨k, ⟨h1, h2⟩, rfl⟩ <;> omega
    rw [← Finset.sum_subset hsub]
    · have h0not : (0 : ℤ) ∉ (Finset.Icc 1 m).image (fun k : ℕ => (k : ℤ)) ∪ (Finset.Icc 1 m).image (fun k : ℕ => -(k : ℤ)) := by
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, not_or, not_exists, not_and]
        constructor <;> intro k hk <;> omega
      have hdisj : Disjoint ((Finset.Icc 1 m).image (fun k : ℕ => (k : ℤ))) ((Finset.Icc 1 m).image (fun k : ℕ => -(k : ℤ))) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_image, Finset.mem_Icc] at hx1 hx2
        obtain ⟨k1, ⟨h1, _⟩, rfl⟩ := hx1; obtain ⟨k2, ⟨h2, _⟩, h⟩ := hx2; omega
      rw [Finset.sum_insert h0not, Finset.sum_union hdisj,
        Finset.sum_image (by intro x _ y _ hxy; dsimp at hxy; omega),
        Finset.sum_image (by intro x _ y _ hxy; dsimp at hxy; omega),
        ← Finset.sum_add_distrib]
      have hzero : (if m = 0 then (1 : ℤ) else 0) = if 16 * (0 : ℤ) ^ 2 = 8 * ((2 * m : ℕ) : ℤ) then (-1 : ℤ) ^ (0 : ℤ).natAbs else 0 := by
        by_cases hm : m = 0 <;> simp [hm]
      rw [hzero]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      have hiff : k * k = m ↔ 16 * (k : ℤ) ^ 2 = 8 * ((2 * m : ℕ) : ℤ) := by
        push_cast; constructor
        · intro h; have : (k : ℤ) * (k : ℤ) = (m : ℤ) := by exact_mod_cast h
          nlinarith
        · intro h; have : (k : ℤ) * (k : ℤ) = (m : ℤ) := by nlinarith
          exact_mod_cast this
      have hsq : 16 * (-(k : ℤ)) ^ 2 = 16 * (k : ℤ) ^ 2 := by ring
      have hna1 : ((k : ℤ)).natAbs = k := Int.natAbs_natCast k
      have hna2 : (-(k : ℤ)).natAbs = k := by rw [Int.natAbs_neg, Int.natAbs_natCast]
      by_cases h : k * k = m
      · rw [if_pos h, if_pos (hiff.mp h), if_pos (hsq.trans (hiff.mp h)), hna1, hna2]; ring
      · rw [if_neg h, if_neg (fun hc => h (hiff.mpr hc)), if_neg (fun hc => h (hiff.mpr (hsq ▸ hc)))]; ring
    · intro c hc hnot
      by_cases hcond : 16 * c ^ 2 = 8 * ((2 * m : ℕ) : ℤ)
      · exfalso; apply hnot
        simp only [S0, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
        rcases lt_trichotomy c 0 with hlt | rfl | hgt
        · right; right; refine ⟨(-c).toNat, ⟨by omega, ?_⟩, by omega⟩
          have hcm : c ^ 2 = (m : ℤ) := by push_cast at hcond; linarith
          have hle : -c ≤ c ^ 2 := by nlinarith
          omega
        · left; rfl
        · right; left; refine ⟨c.toNat, ⟨by omega, ?_⟩, by omega⟩
          have hcm : c ^ 2 = (m : ℤ) := by push_cast at hcond; linarith
          have hle : c ≤ c ^ 2 := by nlinarith
          omega
      · rw [if_neg hcond]
  · rw [if_neg h2]
    symm
    refine Finset.sum_eq_zero fun c _ => ?_
    have hno : 16 * c ^ 2 ≠ 8 * (r : ℤ) := by
      intro heq; apply h2
      have : (r : ℤ) = 2 * c ^ 2 := by linarith
      have : (r : ℤ) % 2 = 0 := by omega
      omega
    rw [if_neg hno]

lemma coeff_T_4n_plus_3 (n : ℕ) :
    (psi * substPow 3 psi * substPow 2 phiNeg).coeff (4 * n + 3) = 0 := by
  let M := 4 * n + 3
  let B : ℕ := 8 * n + 8
  let I : Finset ℤ := intIcc B
  let S : Finset (ℤ × ℤ × ℤ) := (I ×ˢ (I ×ˢ I)).filter fun p =>
    p.1 % 2 = 1 ∧ p.2.1 % 2 = 1 ∧ p.1 ^ 2 + 3 * p.2.1 ^ 2 + 16 * p.2.2 ^ 2 = 32 * (n : ℤ) + 28
  have h4 : 4 * (psi * substPow 3 psi * substPow 2 phiNeg).coeff M =
      ∑ p ∈ S, (-1 : ℤ) ^ p.2.2.natAbs := by
    rw [PowerSeries.coeff_mul, Finset.mul_sum]
    have hstep1 : ∑ ab_r ∈ Finset.HasAntidiagonal.antidiagonal M,
          4 * ((psi * substPow 3 psi).coeff ab_r.1 * (substPow 2 phiNeg).coeff ab_r.2) =
        ∑ ab_r ∈ Finset.HasAntidiagonal.antidiagonal M,
          ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal ab_r.1,
            (2 * psi.coeff ab.1) * (2 * (substPow 3 psi).coeff ab.2) * (substPow 2 phiNeg).coeff ab_r.2 := by
      refine Finset.sum_congr rfl fun ab_r _ => ?_
      rw [PowerSeries.coeff_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ab _ => by ring
    rw [hstep1]
    have hstep2 : ∑ ab_r ∈ Finset.HasAntidiagonal.antidiagonal M,
          ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal ab_r.1,
            (2 * psi.coeff ab.1) * (2 * (substPow 3 psi).coeff ab.2) * (substPow 2 phiNeg).coeff ab_r.2 =
        ∑ ab_r ∈ Finset.HasAntidiagonal.antidiagonal M,
          ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal ab_r.1,
            ∑ p ∈ I ×ˢ (I ×ˢ I),
              if (p.1 % 2 = 1 ∧ p.1 ^ 2 = 8 * (ab.1 : ℤ) + 1) ∧
                 (p.2.1 % 2 = 1 ∧ 3 * p.2.1 ^ 2 = 8 * (ab.2 : ℤ) + 3) ∧
                 (16 * p.2.2 ^ 2 = 8 * (ab_r.2 : ℤ))
              then (-1 : ℤ) ^ p.2.2.natAbs else 0 := by
      refine Finset.sum_congr rfl fun ab_r hab_r => ?_
      have hab_r' := Finset.HasAntidiagonal.mem_antidiagonal.mp hab_r
      refine Finset.sum_congr rfl fun ab hab => ?_
      have hab' := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      rw [two_mul_psi_coeff_eq_sum ab.1 B (by omega),
        two_mul_substPow3_psi_coeff_eq_sum ab.2 B (by omega),
        substPow2_phiNeg_coeff_eq_sum ab_r.2 B (by omega)]
      rw [Finset.sum_product, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_product, mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases h1 : x % 2 = 1 ∧ x ^ 2 = 8 * (ab.1 : ℤ) + 1
      · by_cases h2 : y % 2 = 1 ∧ 3 * y ^ 2 = 8 * (ab.2 : ℤ) + 3
        · by_cases h3 : 16 * c ^ 2 = 8 * (ab_r.2 : ℤ)
          · simp [h1, h2, h3]
          · simp [h1, h2, h3]
        · simp [h1, h2]
      · simp [h1]
    rw [hstep2]
    -- Swap sums: put p ∈ I ×ˢ (I ×ˢ I) outermost
    have hstep3 :
        ∑ ab_r ∈ Finset.HasAntidiagonal.antidiagonal M,
          ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal ab_r.1,
            ∑ p ∈ I ×ˢ (I ×ˢ I),
              (if (p.1 % 2 = 1 ∧ p.1 ^ 2 = 8 * (ab.1 : ℤ) + 1) ∧
                  (p.2.1 % 2 = 1 ∧ 3 * p.2.1 ^ 2 = 8 * (ab.2 : ℤ) + 3) ∧
                  (16 * p.2.2 ^ 2 = 8 * (ab_r.2 : ℤ))
               then (-1 : ℤ) ^ p.2.2.natAbs else 0) =
        ∑ p ∈ I ×ˢ (I ×ˢ I),
          ∑ ab_r ∈ Finset.HasAntidiagonal.antidiagonal M,
            ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal ab_r.1,
              (if (p.1 % 2 = 1 ∧ p.1 ^ 2 = 8 * (ab.1 : ℤ) + 1) ∧
                  (p.2.1 % 2 = 1 ∧ 3 * p.2.1 ^ 2 = 8 * (ab.2 : ℤ) + 3) ∧
                  (16 * p.2.2 ^ 2 = 8 * (ab_r.2 : ℤ))
               then (-1 : ℤ) ^ p.2.2.natAbs else 0) := by
      calc _ = ∑ ab_r ∈ Finset.HasAntidiagonal.antidiagonal M,
              ∑ p ∈ I ×ˢ (I ×ˢ I),
                ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal ab_r.1,
                  (if (p.1 % 2 = 1 ∧ p.1 ^ 2 = 8 * (ab.1 : ℤ) + 1) ∧
                      (p.2.1 % 2 = 1 ∧ 3 * p.2.1 ^ 2 = 8 * (ab.2 : ℤ) + 3) ∧
                      (16 * p.2.2 ^ 2 = 8 * (ab_r.2 : ℤ))
                   then (-1 : ℤ) ^ p.2.2.natAbs else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hstep3]
    -- Evaluate inner double sum for each p ∈ I ×ˢ (I ×ˢ I)
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    rcases p with ⟨x, y, c⟩
    dsimp only
    by_cases hp : x % 2 = 1 ∧ y % 2 = 1 ∧ x ^ 2 + 3 * y ^ 2 + 16 * c ^ 2 = 32 * (n : ℤ) + 28
    · rw [if_pos hp]
      obtain ⟨hx, hy, heq⟩ := hp
      have hx8 : x ^ 2 % 8 = 1 := odd_sq_mod_8 x hx
      have hy8 : y ^ 2 % 8 = 1 := odd_sq_mod_8 y hy
      have hx1 : 1 ≤ x ^ 2 := by
        rcases lt_or_gt_of_ne (by omega : x ≠ 0) with h | h <;> nlinarith
      have hy1 : 1 ≤ y ^ 2 := by
        rcases lt_or_gt_of_ne (by omega : y ≠ 0) with h | h <;> nlinarith
      let a0 : ℕ := ((x ^ 2 - 1) / 8).toNat
      let b0 : ℕ := ((3 * y ^ 2 - 3) / 8).toNat
      let r0 : ℕ := (2 * c ^ 2).toNat
      have ha0 : 8 * (a0 : ℤ) + 1 = x ^ 2 := by
        have hnn : 0 ≤ (x ^ 2 - 1) / 8 := by omega
        dsimp only [a0]; rw [Int.toNat_of_nonneg hnn]; omega
      have hb0 : 8 * (b0 : ℤ) + 3 = 3 * y ^ 2 := by
        have hnn : 0 ≤ (3 * y ^ 2 - 3) / 8 := by omega
        dsimp only [b0]; rw [Int.toNat_of_nonneg hnn]; omega
      have hr0 : 8 * (r0 : ℤ) = 16 * c ^ 2 := by nlinarith [sq_nonneg c, Int.toNat_of_nonneg (show 0 ≤ 2 * c ^ 2 by positivity)]
      have hsum_abr : a0 + b0 + r0 = M := by omega
      rw [Finset.sum_eq_single (a0 + b0, r0)]
      · rw [Finset.sum_eq_single (a0, b0)]
        · simp [hx, hy, ha0.symm, hb0.symm, hr0.symm]
        · intro ab hab hne
          have hab' := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
          rw [if_neg]; rintro ⟨⟨_, h1⟩, ⟨_, h2⟩, _⟩
          apply hne; ext <;> dsimp only <;> omega
        · intro hnot; exfalso; exact hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)
      · intro ab_r hab_r hne
        have hab_r' := Finset.HasAntidiagonal.mem_antidiagonal.mp hab_r
        refine Finset.sum_eq_zero fun ab hab => ?_
        have hab' := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
        rw [if_neg]; rintro ⟨⟨_, h1⟩, ⟨_, h2⟩, h3⟩
        apply hne; ext <;> dsimp only <;> omega
      · intro hnot; exfalso; exact hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr hsum_abr)
    · rw [if_neg hp]
      refine Finset.sum_eq_zero fun ab_r hab_r => ?_
      have hab_r' := Finset.HasAntidiagonal.mem_antidiagonal.mp hab_r
      refine Finset.sum_eq_zero fun ab hab => ?_
      have hab' := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      rw [if_neg]; rintro ⟨⟨hx, h1⟩, ⟨hy, h2⟩, h3⟩
      apply hp; refine ⟨hx, hy, ?_⟩; omega
  have hS0 : ∑ p ∈ S, (-1 : ℤ) ^ p.2.2.natAbs = 0 := by
    refine sum_eq_zero_of_sign_reversing_involution S invTriple (fun p => (-1 : ℤ) ^ p.2.2.natAbs) ?_ ?_ ?_
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_product, I, mem_intIcc] at hp ⊢
      obtain ⟨_, hx, hy, heq⟩ := hp
      obtain ⟨hx', hy', heq', _, _⟩ := invTriple_props n p hx hy heq
      have hBcast : (B : ℤ) = 8 * (n : ℤ) + 8 := by omega
      rw [hBcast]
      refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, hx', hy', heq'⟩
      · nlinarith [sq_nonneg (invTriple p).1, sq_nonneg (invTriple p).2.1, sq_nonneg (invTriple p).2.2]
      · nlinarith [sq_nonneg (invTriple p).1, sq_nonneg (invTriple p).2.1, sq_nonneg (invTriple p).2.2]
      · nlinarith [sq_nonneg (invTriple p).1, sq_nonneg (invTriple p).2.1, sq_nonneg (invTriple p).2.2]
      · nlinarith [sq_nonneg (invTriple p).1, sq_nonneg (invTriple p).2.1, sq_nonneg (invTriple p).2.2]
      · nlinarith [sq_nonneg (invTriple p).1, sq_nonneg (invTriple p).2.1, sq_nonneg (invTriple p).2.2]
      · nlinarith [sq_nonneg (invTriple p).1, sq_nonneg (invTriple p).2.1, sq_nonneg (invTriple p).2.2]
    · intro p hp
      simp only [S, Finset.mem_filter] at hp
      exact (invTriple_props n p hp.2.1 hp.2.2.1 hp.2.2.2).2.2.2.1
    · intro p hp
      simp only [S, Finset.mem_filter] at hp
      exact (invTriple_props n p hp.2.1 hp.2.2.1 hp.2.2.2).2.2.2.2
  have h0 : 4 * (psi * substPow 3 psi * substPow 2 phiNeg).coeff (4 * n + 3) = 0 := h4.trans hS0
  omega

theorem coeff_S_4n_plus_3 (n : ℕ) :
    (psi * substPow 3 psi * fk 2 ^ 2).coeff (4 * n + 3) = 0 := by
  have hfk2 : fk 2 ^ 2 = fk 4 * substPow 2 phiNeg := by
    have h := congr_arg (substPow 2) fk1_sq_eq_fk2_mul_phiNeg
    rw [substPow_pow (by omega), substPow_mul (by omega),
      substPow_fk (by omega) (by omega), substPow_fk (by omega) (by omega)] at h
    norm_num at h
    exact h
  rw [hfk2, show psi * substPow 3 psi * (fk 4 * substPow 2 phiNeg) =
    (psi * substPow 3 psi * substPow 2 phiNeg) * substPow 4 (fk 1) by
    rw [substPow_fk (by omega) (by omega)]; norm_num; ring]
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun xy hxy => ?_
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hxy
  rw [substPow_coeff]
  by_cases h4 : 4 ∣ xy.2
  · obtain ⟨t, ht⟩ := h4
    have hxy1 : xy.1 = 4 * (n - t) + 3 := by omega
    rw [hxy1, coeff_T_4n_plus_3 (n - t), zero_mul]
  · rw [if_neg h4, mul_zero]


-- ========== Part 6 ==========


/-! Part 4: Mod-27 Congruence and Proof of `wishpool_solution` -/

def psMod (m : ℤ) (p q : PowerSeries ℤ) : Prop :=
  ∀ d : ℕ, m ∣ (p.coeff d - q.coeff d)

lemma psMod_refl (m : ℤ) (p : PowerSeries ℤ) : psMod m p p := fun d => by simp

lemma psMod_symm {m : ℤ} {p q : PowerSeries ℤ} (h : psMod m p q) : psMod m q p := fun d => by
  have := (h d).neg_right
  rwa [neg_sub] at this

lemma psMod_trans {m : ℤ} {p q r : PowerSeries ℤ} (h1 : psMod m p q) (h2 : psMod m q r) :
    psMod m p r := fun d => by
  have := dvd_add (h1 d) (h2 d)
  rwa [sub_add_sub_cancel] at this

lemma psMod_of_dvd {m₁ m₂ : ℤ} (hd : m₁ ∣ m₂) {p q : PowerSeries ℤ} (h : psMod m₂ p q) :
    psMod m₁ p q := fun d => dvd_trans hd (h d)

lemma psMod_add {m : ℤ} {p₁ p₂ q₁ q₂ : PowerSeries ℤ}
    (h1 : psMod m p₁ p₂) (h2 : psMod m q₁ q₂) : psMod m (p₁ + q₁) (p₂ + q₂) := fun d => by
  rw [map_add, map_add, show p₁.coeff d + q₁.coeff d - (p₂.coeff d + q₂.coeff d) =
    (p₁.coeff d - p₂.coeff d) + (q₁.coeff d - q₂.coeff d) by ring]
  exact dvd_add (h1 d) (h2 d)

lemma psMod_sub {m : ℤ} {p₁ p₂ q₁ q₂ : PowerSeries ℤ}
    (h1 : psMod m p₁ p₂) (h2 : psMod m q₁ q₂) : psMod m (p₁ - q₁) (p₂ - q₂) := fun d => by
  rw [map_sub, map_sub, show p₁.coeff d - q₁.coeff d - (p₂.coeff d - q₂.coeff d) =
    (p₁.coeff d - p₂.coeff d) - (q₁.coeff d - q₂.coeff d) by ring]
  exact dvd_sub (h1 d) (h2 d)

lemma psMod_mul {m : ℤ} {p₁ p₂ q₁ q₂ : PowerSeries ℤ}
    (h1 : psMod m p₁ p₂) (h2 : psMod m q₁ q₂) : psMod m (p₁ * q₁) (p₂ * q₂) := fun d => by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun xy _ => ?_
  rw [show p₁.coeff xy.1 * q₁.coeff xy.2 - p₂.coeff xy.1 * q₂.coeff xy.2 =
    (p₁.coeff xy.1 - p₂.coeff xy.1) * q₁.coeff xy.2 + p₂.coeff xy.1 * (q₁.coeff xy.2 - q₂.coeff xy.2) by ring]
  exact dvd_add (dvd_mul_of_dvd_left (h1 xy.1) _) (dvd_mul_of_dvd_right (h2 xy.2) _)

lemma psMod_mul_left {m : ℤ} (r : PowerSeries ℤ) {p q : PowerSeries ℤ} (h : psMod m p q) :
    psMod m (r * p) (r * q) := psMod_mul (psMod_refl m r) h

lemma psMod_mul_right {m : ℤ} (r : PowerSeries ℤ) {p q : PowerSeries ℤ} (h : psMod m p q) :
    psMod m (p * r) (q * r) := psMod_mul h (psMod_refl m r)

lemma psMod_pow {m : ℤ} {p q : PowerSeries ℤ} (h : psMod m p q) (n : ℕ) :
    psMod m (p ^ n) (q ^ n) := by
  induction n with
  | zero => simp [psMod_refl]
  | succ k ih => rw [pow_succ, pow_succ]; exact psMod_mul ih h

lemma psMod_C_mul {m : ℤ} (c : ℤ) {p q : PowerSeries ℤ} (h : psMod m p q) :
    psMod (c * m) ((c : PowerSeries ℤ) * p) ((c : PowerSeries ℤ) * q) := fun d => by
  rw [show ((c : PowerSeries ℤ) * p).coeff d = c * p.coeff d by
    rw [show (c : PowerSeries ℤ) = PowerSeries.C c by simp, PowerSeries.coeff_C_mul]]
  rw [show ((c : PowerSeries ℤ) * q).coeff d = c * q.coeff d by
    rw [show (c : PowerSeries ℤ) = PowerSeries.C c by simp, PowerSeries.coeff_C_mul]]
  rw [← mul_sub]
  exact mul_dvd_mul_left c (h d)

lemma psMod_add_mul_zero (m : ℤ) (p r : PowerSeries ℤ) :
    psMod m (p + (m : PowerSeries ℤ) * r) p := fun d => by
  rw [map_add, show ((m : PowerSeries ℤ) * r).coeff d = m * r.coeff d by
    rw [show (m : PowerSeries ℤ) = PowerSeries.C m by simp, PowerSeries.coeff_C_mul],
    add_sub_cancel_left]
  exact dvd_mul_right m _

lemma psMod_substPow {m : ℤ} {p q : PowerSeries ℤ} (k : ℕ) (h : psMod m p q) :
    psMod m (substPow k p) (substPow k q) := fun d => by
  rw [substPow_coeff, substPow_coeff]
  by_cases hd : k ∣ d
  · rw [if_pos hd, if_pos hd]; exact h (d / k)
  · rw [if_neg hd, if_neg hd]; simp

lemma psMod_exists_sub {m : ℤ} {p q : PowerSeries ℤ} (h : psMod m p q) :
    ∃ r : PowerSeries ℤ, p = q + (m : PowerSeries ℤ) * r := by
  refine ⟨PowerSeries.mk fun d => (p.coeff d - q.coeff d) / m, ?_⟩
  ext d
  rw [map_add, show ((m : PowerSeries ℤ) * PowerSeries.mk (fun d => (p.coeff d - q.coeff d) / m)).coeff d =
    m * ((p.coeff d - q.coeff d) / m) by
    rw [show (m : PowerSeries ℤ) = PowerSeries.C m by simp, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]]
  obtain ⟨t, ht⟩ := h d
  by_cases hm : m = 0
  · subst hm; simp at ht; omega
  · rw [ht, Int.mul_ediv_cancel_left t hm]; omega

lemma psMod_cube_of_mod3 {a b : PowerSeries ℤ} (h : psMod 3 a b) :
    psMod 9 (a ^ 3) (b ^ 3) := by
  obtain ⟨r, rfl⟩ := psMod_exists_sub h
  have heq : (b + (3 : PowerSeries ℤ) * r) ^ 3 =
      b ^ 3 + (9 : PowerSeries ℤ) * (b ^ 2 * r + 3 * b * r ^ 2 + 3 * r ^ 3) := by ring
  push_cast; rw [heq]; exact psMod_add_mul_zero 9 _ _

lemma psMod_cube_inv27 {a b : PowerSeries ℤ} (h : psMod 3 a b) :
    psMod 27 (a ^ 3 * (4 * b - 3 * a)) (b ^ 4) := by
  obtain ⟨r, rfl⟩ := psMod_exists_sub h
  have heq : (b + (3 : PowerSeries ℤ) * r) ^ 3 * (4 * b - 3 * (b + (3 : PowerSeries ℤ) * r)) =
      b ^ 4 + (27 : PowerSeries ℤ) * (-2 * b ^ 2 * r ^ 2 - 8 * b * r ^ 3 - 9 * r ^ 4) := by ring
  push_cast; rw [heq]; exact psMod_add_mul_zero 27 _ _

lemma psMod_cancel_of_coeff_zero_eq_one {m : ℤ} {u p q : PowerSeries ℤ}
    (hu : u.coeff 0 = 1) (h : psMod m (p * u) (q * u)) : psMod m p q := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    have hd := h d
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.sum_sub_distrib] at hd
    have hmem : (d, 0) ∈ Finset.HasAntidiagonal.antidiagonal d :=
      Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero d)
    rw [← Finset.add_sum_erase _ _ hmem] at hd
    have hrest : m ∣ ∑ xy ∈ (Finset.HasAntidiagonal.antidiagonal d).erase (d, 0),
        (p.coeff xy.1 * u.coeff xy.2 - q.coeff xy.1 * u.coeff xy.2) := by
      refine Finset.dvd_sum fun xy hxy => ?_
      have hne : xy ≠ (d, 0) := (Finset.mem_erase.mp hxy).1
      have hsum : xy.1 + xy.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_erase.mp hxy).2
      have hlt : xy.1 < d := by
        by_contra hge
        have h1 : xy.1 = d := by omega
        have h2 : xy.2 = 0 := by omega
        exact hne (Prod.ext h1 h2)
      rw [← sub_mul]
      exact dvd_mul_of_dvd_left (ih xy.1 hlt) _
    have hlead := (dvd_add_left hrest).mp hd
    rw [hu, mul_one, mul_one] at hlead
    exact hlead

lemma psMod_fk_cube {k : ℕ} (hk : 1 ≤ k) : psMod 3 (fk k ^ 3) (fk (3 * k)) := by
  have htrunc : ∀ N : ℕ, psMod 3 (fkTrunc k N ^ 3) (fkTrunc (3 * k) N) := by
    intro N
    induction N with
    | zero => unfold fkTrunc; simp [psMod_refl]
    | succ m ih =>
      have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
      unfold fkTrunc at ih ⊢
      rw [hsplit, Finset.prod_insert hnot, Finset.prod_insert hnot, mul_pow]
      refine psMod_mul ?_ ih
      have hfac : (1 - (PowerSeries.X : PowerSeries ℤ) ^ (k * (m + 1))) ^ 3 =
          (1 - (PowerSeries.X : PowerSeries ℤ) ^ (3 * k * (m + 1))) +
          (3 : PowerSeries ℤ) * ((PowerSeries.X : PowerSeries ℤ) ^ (2 * (k * (m + 1))) -
            (PowerSeries.X : PowerSeries ℤ) ^ (k * (m + 1))) := by
        have h3 : (PowerSeries.X : PowerSeries ℤ) ^ (3 * k * (m + 1)) =
            ((PowerSeries.X : PowerSeries ℤ) ^ (k * (m + 1))) ^ 3 := by
          rw [← pow_mul]; congr 1; ring
        have h2 : (PowerSeries.X : PowerSeries ℤ) ^ (2 * (k * (m + 1))) =
            ((PowerSeries.X : PowerSeries ℤ) ^ (k * (m + 1))) ^ 2 := by
          rw [← pow_mul]; congr 1; ring
        rw [h3, h2]; ring
      rw [hfac]
      exact psMod_add_mul_zero 3 _ _
  intro d
  have h1 : (fk k ^ 3).coeff d = (fkTrunc k d ^ 3).coeff d := by
    rw [pow_succ, pow_succ, pow_one, pow_succ, pow_succ, pow_one]
    have hA := coeff_mul_congr (d := d)
      (fun i hi => fk_coeff_eq_trunc hk (by omega : i ≤ d))
      (fun i hi => fk_coeff_eq_trunc hk (by omega : i ≤ d))
    exact coeff_mul_congr (d := d) hA (fun i hi => fk_coeff_eq_trunc hk (by omega : i ≤ d)) d (le_refl d)
  have h2 : (fk (3 * k)).coeff d = (fkTrunc (3 * k) d).coeff d :=
    fk_coeff_eq_trunc (by omega) (le_refl d)
  rw [h1, h2]
  exact htrunc d d

/-! 3-Dissection Operator `extract3` -/

noncomputable def extract3 (r : ℕ) (p : PowerSeries ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun m => p.coeff (3 * m + r)

lemma extract3_coeff (r : ℕ) (p : PowerSeries ℤ) (m : ℕ) :
    (extract3 r p).coeff m = p.coeff (3 * m + r) := by
  unfold extract3; rw [PowerSeries.coeff_mk]

lemma extract3_add (r : ℕ) (p q : PowerSeries ℤ) :
    extract3 r (p + q) = extract3 r p + extract3 r q := by
  ext m; simp [extract3_coeff]

lemma extract3_sub (r : ℕ) (p q : PowerSeries ℤ) :
    extract3 r (p - q) = extract3 r p - extract3 r q := by
  ext m; simp [extract3_coeff]

lemma extract3_psMod {m : ℤ} {r : ℕ} {p q : PowerSeries ℤ} (h : psMod m p q) :
    psMod m (extract3 r p) (extract3 r q) := fun d => by
  rw [extract3_coeff, extract3_coeff]; exact h (3 * d + r)

lemma extract3_mul_substPow3 {r : ℕ} (hr : r < 3) (p q : PowerSeries ℤ) :
    extract3 r (p * substPow 3 q) = extract3 r p * q := by
  ext m
  rw [extract3_coeff, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  let emb : ℕ × ℕ → ℕ × ℕ := fun xy => (3 * xy.1 + r, 3 * xy.2)
  have hsub : (Finset.HasAntidiagonal.antidiagonal m).image emb ⊆
      Finset.HasAntidiagonal.antidiagonal (3 * m + r) := by
    intro uv huv
    simp only [Finset.mem_image, Finset.HasAntidiagonal.mem_antidiagonal, emb] at huv ⊢
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := huv; omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (by
      intro x _ y _ hxy; simp only [emb, Prod.mk.injEq] at hxy
      ext <;> omega)]
    refine Finset.sum_congr rfl fun xy _ => ?_
    simp only [emb, extract3_coeff, substPow_coeff_mul (by omega : 0 < 3)]
  · intro uv huv hnot
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
    rw [substPow_coeff]
    by_cases h3 : 3 ∣ uv.2
    · exfalso; apply hnot
      obtain ⟨b, hb⟩ := h3
      simp only [Finset.mem_image, Finset.HasAntidiagonal.mem_antidiagonal, emb]
      refine ⟨(m - b, b), by omega, ?_⟩
      ext <;> dsimp only <;> omega
    · rw [if_neg h3, mul_zero]

lemma extract3_0_substPow3 (p : PowerSeries ℤ) : extract3 0 (substPow 3 p) = p := by
  ext m; rw [extract3_coeff, add_zero, substPow_coeff_mul (by omega)]

lemma extract3_2_substPow3 (p : PowerSeries ℤ) : extract3 2 (substPow 3 p) = 0 := by
  ext m; rw [extract3_coeff, substPow_coeff, map_zero]
  rw [if_neg (by omega : ¬ 3 ∣ (3 * m + 2))]

lemma extract3_2_X_mul_substPow3 (p : PowerSeries ℤ) :
    extract3 2 (PowerSeries.X * substPow 3 p) = 0 := by
  ext m
  rw [extract3_coeff, map_zero, show (PowerSeries.X : PowerSeries ℤ) * substPow 3 p =
    substPow 3 p * PowerSeries.X ^ 1 by ring, PowerSeries.coeff_mul_X_pow']
  rw [if_pos (by omega : 1 ≤ 3 * m + 2), substPow_coeff, if_neg (by omega : ¬ 3 ∣ (3 * m + 2 - 1))]

lemma extract3_2_X_sq_mul_substPow3 (p : PowerSeries ℤ) :
    extract3 2 (PowerSeries.X ^ 2 * substPow 3 p) = p := by
  ext m
  rw [extract3_coeff, mul_comm (PowerSeries.X ^ 2), PowerSeries.coeff_mul_X_pow', if_pos (by omega : 2 ≤ 3 * m + 2),
    show 3 * m + 2 - 2 = 3 * m by omega, substPow_coeff_mul (by omega)]

lemma extract3_2_X_cube_mul_substPow3 (p : PowerSeries ℤ) :
    extract3 2 (PowerSeries.X ^ 3 * substPow 3 p) = 0 := by
  have : PowerSeries.X ^ 3 * substPow 3 p = substPow 3 (PowerSeries.X * p) := by
    rw [substPow_mul (by omega), show PowerSeries.X = (PowerSeries.X : PowerSeries ℤ) ^ 1 by simp,
      substPow_X_pow (by omega) 1]; norm_num
  rw [this, extract3_2_substPow3]

/-! Exact 3-Dissections of `psi` and `jacobiCube` -/

lemma tri_mod_3_cases (k : ℕ) :
    (k % 3 = 0 → k * (k + 1) / 2 = 3 * ((k / 3) * (3 * (k / 3) + 1) / 2)) ∧
    (k % 3 = 2 → k * (k + 1) / 2 = 3 * (((k + 1) / 3) * (3 * ((k + 1) / 3) - 1) / 2)) ∧
    (k % 3 = 1 → k * (k + 1) / 2 = 3 * (3 * ((k / 3) * (k / 3 + 1) / 2)) + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    set j := k / 3
    have hk : k = 3 * j := by omega
    have hev : 2 ∣ j * (3 * j + 1) := by
      rcases Nat.even_or_odd j with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact ⟨t * (6 * t + 1), by rw [ht]; ring⟩
      · exact ⟨(2 * t + 1) * (3 * t + 2), by rw [ht]; ring⟩
    obtain ⟨t, ht⟩ := hev
    rw [hk, show 3 * j * (3 * j + 1) = 2 * (3 * t) by linarith [ht]]
    omega
  · intro h2
    set j := (k + 1) / 3
    have hj1 : 1 ≤ j := by omega
    have hk : k = 3 * j - 1 := by omega
    have hev : 2 ∣ j * (3 * j - 1) := two_dvd_mul_three_sub_one j hj1
    obtain ⟨t, ht⟩ := hev
    have hmul : k * (k + 1) = 3 * (j * (3 * j - 1)) := by
      rw [hk, show 3 * j - 1 + 1 = 3 * j by omega]; ring
    rw [hmul, ht]; omega
  · intro h1
    set j := k / 3
    have hk : k = 3 * j + 1 := by omega
    have hev : 2 ∣ j * (j + 1) := by
      rcases Nat.even_or_odd j with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact ⟨t * (2 * t + 1), by rw [ht]; ring⟩
      · exact ⟨(2 * t + 1) * (t + 1), by rw [ht]; ring⟩
    obtain ⟨t, ht⟩ := hev
    have hmul : k * (k + 1) = 2 * (9 * t + 1) := by
      rw [hk]; linarith [show (3 * j + 1) * (3 * j + 1 + 1) = 9 * (j * (j + 1)) + 2 by ring, ht]
    rw [hmul, show j * (j + 1) / 2 = t by omega]; omega

lemma psi_dissect : psi = substPow 3 psi0 + PowerSeries.X * substPow 9 psi := by
  ext d
  rw [map_add, substPow_coeff, mul_comm PowerSeries.X, show (PowerSeries.X : PowerSeries ℤ) = PowerSeries.X ^ 1 by simp,
    PowerSeries.coeff_mul_X_pow']
  have hmod : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · -- d = 3 * m
    set m := d / 3
    have hd : d = 3 * m := by omega
    have h3d : 3 ∣ d := ⟨m, hd⟩
    rw [if_pos h3d]
    have hX0 : (if 1 ≤ d then (substPow 9 psi).coeff (d - 1) else 0) = 0 := by
      by_cases hd1 : 1 ≤ d
      · rw [if_pos hd1, substPow_coeff, if_neg (by omega : ¬ 9 ∣ (d - 1))]
      · rw [if_neg hd1]
    rw [hX0, add_zero]
    unfold psi psi0
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    -- Partition range (d+1) into k = 0, k = 3j (j=1..m), k = 3j-1 (j=1..m), and rest
    let S0 : Finset ℕ := insert 0 ((Finset.Icc 1 m).image (fun j => 3 * j) ∪ (Finset.Icc 1 m).image (fun j => 3 * j - 1))
    have hsub : S0 ⊆ Finset.range (d + 1) := by
      intro k hk
      simp only [S0, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_Icc, Finset.mem_range] at hk ⊢
      rcases hk with rfl | ⟨j, ⟨h1, h2⟩, rfl⟩ | ⟨j, ⟨h1, h2⟩, rfl⟩ <;> omega
    rw [← Finset.sum_subset hsub]
    · have h0not : 0 ∉ (Finset.Icc 1 m).image (fun j => 3 * j) ∪ (Finset.Icc 1 m).image (fun j => 3 * j - 1) := by
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, not_or, not_exists, not_and]
        constructor <;> intro j hj <;> omega
      have hdisj : Disjoint ((Finset.Icc 1 m).image (fun j => 3 * j)) ((Finset.Icc 1 m).image (fun j => 3 * j - 1)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_image, Finset.mem_Icc] at hx1 hx2
        obtain ⟨a, ⟨ha1, _⟩, rfl⟩ := hx1; obtain ⟨b, ⟨hb1, _⟩, hb⟩ := hx2; omega
      rw [Finset.sum_insert h0not, Finset.sum_union hdisj,
        Finset.sum_image (by intro x _ y _ hxy; dsimp at hxy; omega),
        Finset.sum_image (by intro x hx y hy hxy; simp only [Finset.mem_coe, Finset.mem_Icc] at hx hy; dsimp at hxy; omega)]
      have hbase : (if 0 * (0 + 1) / 2 = d then (1 : ℤ) else 0) = if m = 0 then 1 else 0 := by
        by_cases hm : m = 0 <;> simp [hm, hd]
      have hs1 : ∑ j ∈ Finset.Icc 1 m, (if (3 * j) * (3 * j + 1) / 2 = d then (1 : ℤ) else 0) =
          ∑ j ∈ Finset.Icc 1 m, (if j * (3 * j + 1) / 2 = m then (1 : ℤ) else 0) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have htri := (tri_mod_3_cases (3 * j)).1 (by omega)
        rw [show 3 * j / 3 = j by omega] at htri
        rw [htri, hd]
        by_cases h : j * (3 * j + 1) / 2 = m <;> simp [h]
      have hs2 : ∑ j ∈ Finset.Icc 1 m, (if (3 * j - 1) * (3 * j - 1 + 1) / 2 = d then (1 : ℤ) else 0) =
          ∑ j ∈ Finset.Icc 1 m, (if j * (3 * j - 1) / 2 = m then (1 : ℤ) else 0) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj1 := (Finset.mem_Icc.mp hj).1
        have htri := (tri_mod_3_cases (3 * j - 1)).2.1 (by omega)
        rw [show (3 * j - 1 + 1) / 3 = j by omega] at htri
        rw [htri, hd]
        by_cases h : j * (3 * j - 1) / 2 = m <;> simp [h]
      rw [hbase, hs1, hs2]; ring
    · intro k hk hnot
      by_cases heq : k * (k + 1) / 2 = d
      · exfalso; apply hnot
        simp only [S0, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
        rcases eq_or_ne k 0 with rfl | hk0
        · left; rfl
        · have hkm : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
          rcases hkm with hk0' | hk1' | hk2'
          · right; left
            have htri := (tri_mod_3_cases k).1 hk0'
            refine ⟨k / 3, ⟨by omega, ?_⟩, by omega⟩
            have hle : k / 3 ≤ (k / 3) * (3 * (k / 3) + 1) / 2 := by
              have hk3 : 1 ≤ k / 3 := by omega
              have : 2 * (k / 3) ≤ (k / 3) * (3 * (k / 3) + 1) := by nlinarith
              omega
            omega
          · have htri := (tri_mod_3_cases k).2.2 hk1'; omega
          · right; right
            have htri := (tri_mod_3_cases k).2.1 hk2'
            refine ⟨(k + 1) / 3, ⟨by omega, ?_⟩, by omega⟩
            have hj1 : 1 ≤ (k + 1) / 3 := by omega
            have hle : (k + 1) / 3 ≤ ((k + 1) / 3) * (3 * ((k + 1) / 3) - 1) / 2 := by
              have : 2 * ((k + 1) / 3) ≤ ((k + 1) / 3) * (3 * ((k + 1) / 3) - 1) := by
                have h3 : 2 ≤ 3 * ((k + 1) / 3) - 1 := by omega
                nlinarith
              omega
            omega
      · rw [if_neg heq]
  · -- d = 3 * m + 1
    rw [if_neg (by omega : ¬ 3 ∣ d), zero_add, if_pos (by omega : 1 ≤ d), substPow_coeff]
    by_cases h9 : 9 ∣ (d - 1)
    · rw [if_pos h9]
      obtain ⟨r, hr⟩ := h9
      have hd : d = 9 * r + 1 := by omega
      rw [show (d - 1) / 9 = r by omega]
      unfold psi; rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      let img := (Finset.range (r + 1)).image (fun j => 3 * j + 1)
      have hsub : img ⊆ Finset.range (d + 1) := by
        intro k hk; simp only [img, Finset.mem_image, Finset.mem_range] at hk ⊢
        obtain ⟨j, hj, rfl⟩ := hk; omega
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image (by intro x _ y _ hxy; dsimp at hxy; omega)]
        refine Finset.sum_congr rfl fun j _ => ?_
        have htri := (tri_mod_3_cases (3 * j + 1)).2.2 (by omega)
        rw [show (3 * j + 1) / 3 = j by omega] at htri
        rw [htri, hd]
        by_cases h : j * (j + 1) / 2 = r
        · rw [if_pos (by omega), if_pos h]
        · rw [if_neg (by omega), if_neg h]
      · intro k hk hnot
        by_cases heq : k * (k + 1) / 2 = d
        · exfalso; apply hnot
          simp only [img, Finset.mem_image, Finset.mem_range]
          have hkm : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
          rcases hkm with hk0' | hk1' | hk2'
          · have htri := (tri_mod_3_cases k).1 hk0'; omega
          · have htri := (tri_mod_3_cases k).2.2 hk1'
            refine ⟨k / 3, ?_, by omega⟩
            have hle : k / 3 ≤ (k / 3) * (k / 3 + 1) / 2 := by
              rcases Nat.eq_zero_or_pos (k / 3) with h0 | hpos
              · simp [h0]
              · have : 2 * (k / 3) ≤ (k / 3) * (k / 3 + 1) := by nlinarith
                omega
            omega
          · have htri := (tri_mod_3_cases k).2.1 hk2'; omega
        · rw [if_neg heq]
    · rw [if_neg h9]
      unfold psi; rw [PowerSeries.coeff_mk]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hne : k * (k + 1) / 2 ≠ d := by
        intro heq
        have hkm : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
        rcases hkm with hk0' | hk1' | hk2'
        · have htri := (tri_mod_3_cases k).1 hk0'; omega
        · have htri := (tri_mod_3_cases k).2.2 hk1'
          apply h9; exact ⟨(k / 3) * (k / 3 + 1) / 2, by omega⟩
        · have htri := (tri_mod_3_cases k).2.1 hk2'; omega
      rw [if_neg hne]
  · -- d = 3 * m + 2
    rw [if_neg (by omega : ¬ 3 ∣ d), zero_add, if_pos (by omega : 1 ≤ d),
      substPow_coeff, if_neg (by omega : ¬ 9 ∣ (d - 1))]
    unfold psi; rw [PowerSeries.coeff_mk]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne : k * (k + 1) / 2 ≠ d := by
      intro heq
      have hkm : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hkm with hk0' | hk1' | hk2'
      · have htri := (tri_mod_3_cases k).1 hk0'; omega
      · have htri := (tri_mod_3_cases k).2.2 hk1'; omega
      · have htri := (tri_mod_3_cases k).2.1 hk2'; omega
    rw [if_neg hne]

lemma jacobiCube_dissect :
    jacobiCube = substPow 3 (extract3 0 jacobiCube) - 3 * PowerSeries.X * substPow 9 jacobiCube := by
  ext d
  rw [map_sub, substPow_coeff, show (3 : PowerSeries ℤ) * PowerSeries.X * substPow 9 jacobiCube =
    PowerSeries.C (3 : ℤ) * (substPow 9 jacobiCube * PowerSeries.X ^ 1) by simp; ring,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow']
  have hmod : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · have h3d : 3 ∣ d := ⟨d / 3, by omega⟩
    rw [if_pos h3d, extract3_coeff, add_zero, show 3 * (d / 3) = d by omega]
    have hX0 : (if 1 ≤ d then (substPow 9 jacobiCube).coeff (d - 1) else 0) = 0 := by
      by_cases hd1 : 1 ≤ d
      · rw [if_pos hd1, substPow_coeff, if_neg (by omega : ¬ 9 ∣ (d - 1))]
      · rw [if_neg hd1]
    rw [hX0, mul_zero, sub_zero]
  · rw [if_neg (by omega : ¬ 3 ∣ d), zero_sub, if_pos (by omega : 1 ≤ d), substPow_coeff]
    by_cases h9 : 9 ∣ (d - 1)
    · rw [if_pos h9]
      obtain ⟨r, hr⟩ := h9
      have hd : d = 9 * r + 1 := by omega
      rw [show (d - 1) / 9 = r by omega]
      unfold jacobiCube; rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, Finset.mul_sum, ← Finset.sum_neg_distrib]
      let img := (Finset.range (r + 1)).image (fun j => 3 * j + 1)
      have hsub : img ⊆ Finset.range (d + 1) := by
        intro k hk; simp only [img, Finset.mem_image, Finset.mem_range] at hk ⊢
        obtain ⟨j, hj, rfl⟩ := hk; omega
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image (by intro x _ y _ hxy; dsimp at hxy; omega)]
        refine Finset.sum_congr rfl fun j _ => ?_
        have htri := (tri_mod_3_cases (3 * j + 1)).2.2 (by omega)
        rw [show (3 * j + 1) / 3 = j by omega] at htri
        rw [htri, hd]
        have hsign : (-1 : ℤ) ^ (3 * j + 1) = -((-1 : ℤ) ^ j) := by
          rw [pow_succ, show 3 * j = j + 2 * j by omega, pow_add, pow_mul]
          norm_num
        by_cases h : j * (j + 1) / 2 = r
        · rw [if_pos (by omega), if_pos h, hsign]; push_cast; ring
        · rw [if_neg (by omega), if_neg h]; ring
      · intro k hk hnot
        by_cases heq : k * (k + 1) / 2 = d
        · exfalso; apply hnot
          simp only [img, Finset.mem_image, Finset.mem_range]
          have hkm : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
          rcases hkm with hk0' | hk1' | hk2'
          · have htri := (tri_mod_3_cases k).1 hk0'; omega
          · have htri := (tri_mod_3_cases k).2.2 hk1'
            refine ⟨k / 3, ?_, by omega⟩
            have hle : k / 3 ≤ (k / 3) * (k / 3 + 1) / 2 := by
              rcases Nat.eq_zero_or_pos (k / 3) with h0 | hpos
              · simp [h0]
              · have : 2 * (k / 3) ≤ (k / 3) * (k / 3 + 1) := by nlinarith
                omega
            omega
          · have htri := (tri_mod_3_cases k).2.1 hk2'; omega
        · rw [if_neg heq]
    · rw [if_neg h9, mul_zero, neg_zero]
      unfold jacobiCube; rw [PowerSeries.coeff_mk]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hne : k * (k + 1) / 2 ≠ d := by
        intro heq
        have hkm : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
        rcases hkm with hk0' | hk1' | hk2'
        · have htri := (tri_mod_3_cases k).1 hk0'; omega
        · have htri := (tri_mod_3_cases k).2.2 hk1'
          apply h9; exact ⟨(k / 3) * (k / 3 + 1) / 2, by omega⟩
        · have htri := (tri_mod_3_cases k).2.1 hk2'; omega
      rw [if_neg hne]
  · rw [if_neg (by omega : ¬ 3 ∣ d), zero_sub, if_pos (by omega : 1 ≤ d),
      substPow_coeff, if_neg (by omega : ¬ 9 ∣ (d - 1)), mul_zero, neg_zero]
    unfold jacobiCube; rw [PowerSeries.coeff_mk]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne : k * (k + 1) / 2 ≠ d := by
      intro heq
      have hkm : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hkm with hk0' | hk1' | hk2'
      · have htri := (tri_mod_3_cases k).1 hk0'; omega
      · have htri := (tri_mod_3_cases k).2.2 hk1'; omega
      · have htri := (tri_mod_3_cases k).2.1 hk2'; omega
    rw [if_neg hne]

/-! Main Mod-27 Theorem and `wishpool_solution` -/

theorem extract3_Akps7_mod27 :
    psMod 27 (extract3 2 (Akps 7)) (15 * (psi * substPow 3 psi * fk 2 ^ 2)) := by
  let J0 : PowerSeries ℤ := extract3 0 jacobiCube
  have hJ0_mod3 : psMod 3 J0 (fk 1) := by
    have h := extract3_psMod (r := 0) (psMod_fk_cube (k := 1) (by omega))
    rw [fk1_cube_eq_jacobiCube, show fk (3 * 1) = substPow 3 (fk 1) by
      rw [substPow_fk (by omega) (by omega)], extract3_0_substPow3] at h
    exact h
  have hJ02_mod3 : psMod 3 (substPow 2 J0) (fk 2) := by
    have h := psMod_substPow 2 hJ0_mod3
    rw [substPow_fk (by omega) (by omega)] at h; norm_num at h; exact h
  have hfk1_3 : fk 1 ^ 3 = substPow 3 J0 - 3 * PowerSeries.X * substPow 3 (fk 3 ^ 3) := by
    rw [fk1_cube_eq_jacobiCube, jacobiCube_dissect]
    congr 2
    rw [← fk1_cube_eq_jacobiCube, substPow_pow (by omega), substPow_fk (by omega) (by omega),
      substPow_pow (by omega), substPow_fk (by omega) (by omega)]
  have hfk2_3 : fk 2 ^ 3 = substPow 3 (substPow 2 J0) - 3 * PowerSeries.X ^ 2 * substPow 3 (fk 6 ^ 3) := by
    have h := congr_arg (substPow 2) hfk1_3
    rw [substPow_pow (by omega), substPow_fk (by omega) (by omega), substPow_sub,
      substPow_mul (by omega), substPow_mul (by omega)] at h
    have h3c : substPow 2 (3 : PowerSeries ℤ) = 3 := by
      ext d; rw [substPow_coeff]
      by_cases hd : 2 ∣ d
      · rw [if_pos hd]
        obtain ⟨m, rfl⟩ := hd
        rw [show 2 * m / 2 = m by omega, show (3 : PowerSeries ℤ) = PowerSeries.C 3 by simp,
          PowerSeries.coeff_C, PowerSeries.coeff_C]
        by_cases hm : m = 0 <;> simp [hm]
      · rw [if_neg hd, show (3 : PowerSeries ℤ) = PowerSeries.C 3 by simp, PowerSeries.coeff_C,
          if_neg (by intro h0; exact hd (h0 ▸ dvd_zero 2))]
    have hX2 : substPow 2 (PowerSeries.X : PowerSeries ℤ) = PowerSeries.X ^ 2 := by
      rw [show (PowerSeries.X : PowerSeries ℤ) = PowerSeries.X ^ 1 by simp, substPow_X_pow (by omega) 1]
      norm_num
    have hcomm : ∀ p : PowerSeries ℤ, substPow 2 (substPow 3 p) = substPow 3 (substPow 2 p) := by
      intro p; ext d
      conv_lhs => rw [substPow_coeff]
      conv_rhs => rw [substPow_coeff]
      by_cases h2 : 2 ∣ d
      · obtain ⟨q2, rfl⟩ := h2
        rw [if_pos (dvd_mul_right 2 q2), show 2 * q2 / 2 = q2 by omega, substPow_coeff]
        by_cases h3 : 3 ∣ q2
        · obtain ⟨m, rfl⟩ := h3
          rw [if_pos (dvd_mul_right 3 m), if_pos ⟨2 * m, by ring⟩,
            show 2 * (3 * m) / 3 = 2 * m by omega, substPow_coeff,
            if_pos (dvd_mul_right 2 m), show 3 * m / 3 = m by omega, show 2 * m / 2 = m by omega]
        · have h3' : ¬ 3 ∣ (2 * q2) := by omega
          rw [if_neg h3, if_neg h3']
      · rw [if_neg h2]
        by_cases h3 : 3 ∣ d
        · obtain ⟨q3, rfl⟩ := h3
          have h2' : ¬ 2 ∣ q3 := by omega
          rw [if_pos (dvd_mul_right 3 q3), show 3 * q3 / 3 = q3 by omega, substPow_coeff, if_neg h2']
        · rw [if_neg h3]
    rw [h3c, hX2, hcomm, hcomm, substPow_pow (by omega), substPow_fk (by omega) (by omega)] at h
    norm_num at h
    exact h
  have hpsi3 : psi = substPow 3 psi0 + PowerSeries.X * substPow 3 (substPow 3 psi) := by
    rw [psi_dissect]; congr 2
    ext d
    conv_lhs => rw [substPow_coeff]
    conv_rhs => rw [substPow_coeff]
    by_cases h3 : 3 ∣ d
    · obtain ⟨q, rfl⟩ := h3
      rw [if_pos (dvd_mul_right 3 q), show 3 * q / 3 = q by omega, substPow_coeff]
      by_cases h3q : 3 ∣ q
      · obtain ⟨m, rfl⟩ := h3q
        rw [if_pos ⟨m, by ring⟩, if_pos (dvd_mul_right 3 m),
          show 3 * (3 * m) / 9 = m by omega, show 3 * m / 3 = m by omega, ← psi_dissect]
      · have h9 : ¬ 9 ∣ (3 * q) := by omega
        rw [if_neg h9, if_neg h3q]
    · have h9 : ¬ 9 ∣ d := by omega
      rw [if_neg h9, if_neg h3]
  -- Step 1: Akps 7 * fk 3 ^ 11 ≡ fk 6 ^ 3 * (fk 1 ^ 3 * psi * (4 * fk 3 - 3 * fk 1 ^ 3) * (4 * fk 6 - 3 * fk 2 ^ 3)) (mod 27)
  have hinv1 : psMod 27 (fk 1 ^ 9 * (4 * fk 3 - 3 * fk 1 ^ 3)) (fk 3 ^ 4) := by
    have h := psMod_cube_inv27 (psMod_fk_cube (k := 1) (by omega))
    norm_num at h
    rwa [← pow_mul] at h
  have hinv2 : psMod 27 (fk 2 ^ 9 * (4 * fk 6 - 3 * fk 2 ^ 3)) (fk 6 ^ 4) := by
    have h := psMod_cube_inv27 (psMod_fk_cube (k := 2) (by omega))
    norm_num at h
    rwa [← pow_mul] at h
  have hmain1 : psMod 27 (Akps 7 * fk 3 ^ 11)
      (fk 6 ^ 3 * (fk 1 ^ 3 * psi * (4 * fk 3 - 3 * fk 1 ^ 3) * (4 * fk 6 - 3 * fk 2 ^ 3))) := by
    have hu : (fk 6 ^ 4).coeff 0 = 1 := by
      have h0 : ∀ n, (fk 6 ^ n).coeff 0 = 1 := by
        intro n; induction n with
        | zero => simp
        | succ k ih => rw [pow_succ, PowerSeries.coeff_mul]; simp [ih, fk_coeff_zero]
      exact h0 4
    apply psMod_cancel_of_coeff_zero_eq_one hu
    have hbase : Akps 7 * (fk 1 ^ 9 * (4 * fk 3 - 3 * fk 1 ^ 3)) * (fk 2 ^ 9 * (4 * fk 6 - 3 * fk 2 ^ 3)) * fk 3 ^ 7 =
        fk 6 ^ 7 * (fk 1 ^ 2 * fk 2 ^ 2) * (4 * fk 3 - 3 * fk 1 ^ 3) * (4 * fk 6 - 3 * fk 2 ^ 3) := by
      have h7 := Akps7_mul_fk
      calc Akps 7 * (fk 1 ^ 9 * (4 * fk 3 - 3 * fk 1 ^ 3)) * (fk 2 ^ 9 * (4 * fk 6 - 3 * fk 2 ^ 3)) * fk 3 ^ 7
          = (Akps 7 * (fk 1 * fk 2 * fk 3) ^ 7) * (fk 1 ^ 2 * fk 2 ^ 2) * (4 * fk 3 - 3 * fk 1 ^ 3) * (4 * fk 6 - 3 * fk 2 ^ 3) := by ring
        _ = fk 6 ^ 7 * (fk 1 ^ 2 * fk 2 ^ 2) * (4 * fk 3 - 3 * fk 1 ^ 3) * (4 * fk 6 - 3 * fk 2 ^ 3) := by rw [h7]
    have h12 : fk 1 ^ 2 * fk 2 ^ 2 = fk 1 ^ 3 * psi := by
      rw [fk2_sq_eq_fk1_mul_psi]; ring
    rw [h12] at hbase
    have hlhs : psMod 27 (Akps 7 * (fk 1 ^ 9 * (4 * fk 3 - 3 * fk 1 ^ 3)) * (fk 2 ^ 9 * (4 * fk 6 - 3 * fk 2 ^ 3)) * fk 3 ^ 7)
        (Akps 7 * fk 3 ^ 11 * fk 6 ^ 4) := by
      have h := psMod_mul_right (fk 3 ^ 7) (psMod_mul (psMod_mul_left (Akps 7) hinv1) hinv2)
      convert h using 1; ring
    have hrhs_eq : fk 6 ^ 7 * (fk 1 ^ 3 * psi) * (4 * fk 3 - 3 * fk 1 ^ 3) * (4 * fk 6 - 3 * fk 2 ^ 3) =
        fk 6 ^ 3 * (fk 1 ^ 3 * psi * (4 * fk 3 - 3 * fk 1 ^ 3) * (4 * fk 6 - 3 * fk 2 ^ 3)) * fk 6 ^ 4 := by ring
    rw [← hrhs_eq, ← hbase]
    exact psMod_symm hlhs
  -- Step 2: Expand RHS mod 27 in powers of X with substPow 3 coefficients
  let C0' : PowerSeries ℤ := 4 * fk 1 - 3 * J0
  let D0' : PowerSeries ℤ := 4 * fk 2 - 3 * substPow 2 J0
  have hC0_subst : substPow 3 C0' = 4 * fk 3 - 3 * substPow 3 J0 := by
    dsimp only [C0']
    rw [substPow_sub, substPow_mul (by omega), substPow_mul (by omega), substPow_fk (by omega) (by omega)]
    have hc : ∀ c : ℤ, substPow 3 (c : PowerSeries ℤ) = (c : PowerSeries ℤ) := by
      intro c; ext d; rw [substPow_coeff]
      by_cases h3 : 3 ∣ d
      · rw [if_pos h3]; obtain ⟨m, rfl⟩ := h3
        rw [show 3 * m / 3 = m by omega, show (c : PowerSeries ℤ) = PowerSeries.C c by simp,
          PowerSeries.coeff_C, PowerSeries.coeff_C]
        by_cases hm : m = 0 <;> simp [hm]
      · rw [if_neg h3, show (c : PowerSeries ℤ) = PowerSeries.C c by simp, PowerSeries.coeff_C,
          if_neg (by intro h0; exact h3 (h0 ▸ dvd_zero 3))]
    rw [show (4 : PowerSeries ℤ) = ((4 : ℤ) : PowerSeries ℤ) by norm_num,
      show (3 : PowerSeries ℤ) = ((3 : ℤ) : PowerSeries ℤ) by norm_num, hc 4, hc 3]
  have hD0_subst : substPow 3 D0' = 4 * fk 6 - 3 * substPow 3 (substPow 2 J0) := by
    dsimp only [D0']
    rw [substPow_sub, substPow_mul (by omega), substPow_mul (by omega), substPow_fk (by omega) (by omega)]
    have hc : ∀ c : ℤ, substPow 3 (c : PowerSeries ℤ) = (c : PowerSeries ℤ) := by
      intro c; ext d; rw [substPow_coeff]
      by_cases h3 : 3 ∣ d
      · rw [if_pos h3]; obtain ⟨m, rfl⟩ := h3
        rw [show 3 * m / 3 = m by omega, show (c : PowerSeries ℤ) = PowerSeries.C c by simp,
          PowerSeries.coeff_C, PowerSeries.coeff_C]
        by_cases hm : m = 0 <;> simp [hm]
      · rw [if_neg h3, show (c : PowerSeries ℤ) = PowerSeries.C c by simp, PowerSeries.coeff_C,
          if_neg (by intro h0; exact h3 (h0 ▸ dvd_zero 3))]
    rw [show (4 : PowerSeries ℤ) = ((4 : ℤ) : PowerSeries ℤ) by norm_num,
      show (3 : PowerSeries ℤ) = ((3 : ℤ) : PowerSeries ℤ) by norm_num, hc 4, hc 3]
  have hexpand : psMod 27
      (fk 1 ^ 3 * psi * (4 * fk 3 - 3 * fk 1 ^ 3) * (4 * fk 6 - 3 * fk 2 ^ 3))
      (substPow 3 (J0 * psi0 * C0' * D0')
        + PowerSeries.X * substPow 3 (J0 * substPow 3 psi * C0' * D0' - 3 * fk 3 ^ 3 * psi0 * C0' * D0' + 9 * J0 * psi0 * fk 3 ^ 3 * D0')
        + PowerSeries.X ^ 2 * substPow 3 (-3 * fk 3 ^ 3 * substPow 3 psi * C0' * D0' + 9 * J0 * substPow 3 psi * fk 3 ^ 3 * D0' + 9 * J0 * psi0 * C0' * fk 6 ^ 3)
        + PowerSeries.X ^ 3 * substPow 3 (9 * J0 * substPow 3 psi * C0' * fk 6 ^ 3)) := by
    have h4f3 : 4 * fk 3 - 3 * fk 1 ^ 3 = substPow 3 C0' + 9 * PowerSeries.X * substPow 3 (fk 3 ^ 3) := by
      rw [hfk1_3, hC0_subst]; ring
    have h4f6 : 4 * fk 6 - 3 * fk 2 ^ 3 = substPow 3 D0' + 9 * PowerSeries.X ^ 2 * substPow 3 (fk 6 ^ 3) := by
      rw [hfk2_3, hD0_subst]; ring
    conv_lhs => rw [h4f3, h4f6, hfk1_3, hpsi3]
    have hc : ∀ c : ℤ, substPow 3 (c : PowerSeries ℤ) = (c : PowerSeries ℤ) := by
      intro c; ext d; rw [substPow_coeff]
      by_cases h3 : 3 ∣ d
      · rw [if_pos h3]; obtain ⟨m, rfl⟩ := h3
        rw [show 3 * m / 3 = m by omega, show (c : PowerSeries ℤ) = PowerSeries.C c by simp,
          PowerSeries.coeff_C, PowerSeries.coeff_C]
        by_cases hm : m = 0 <;> simp [hm]
      · rw [if_neg h3, show (c : PowerSeries ℤ) = PowerSeries.C c by simp, PowerSeries.coeff_C,
          if_neg (by intro h0; exact h3 (h0 ▸ dvd_zero 3))]
    set A0 := substPow 3 J0
    set A1 := substPow 3 (fk 3 ^ 3)
    set B0 := substPow 3 psi0
    set B1 := substPow 3 (substPow 3 psi)
    set C0 := substPow 3 C0'
    set D0 := substPow 3 D0'
    set D2 := substPow 3 (fk 6 ^ 3)
    have hr0 : substPow 3 (J0 * psi0 * C0' * D0') = A0 * B0 * C0 * D0 := by
      simp only [substPow_mul (by omega : 0 < 3), A0, B0, C0, D0]
    have hr1 : substPow 3 (J0 * substPow 3 psi * C0' * D0' - 3 * fk 3 ^ 3 * psi0 * C0' * D0' + 9 * J0 * psi0 * fk 3 ^ 3 * D0') =
        A0 * B1 * C0 * D0 - 3 * A1 * B0 * C0 * D0 + 9 * A0 * B0 * A1 * D0 := by
      simp only [substPow_add, substPow_sub, substPow_mul (by omega : 0 < 3), A0, A1, B0, B1, C0, D0]
      rw [show (3 : PowerSeries ℤ) = ((3 : ℤ) : PowerSeries ℤ) by norm_num,
        show (9 : PowerSeries ℤ) = ((9 : ℤ) : PowerSeries ℤ) by norm_num, hc 3, hc 9]
    have hr2 : substPow 3 (-3 * fk 3 ^ 3 * substPow 3 psi * C0' * D0' + 9 * J0 * substPow 3 psi * fk 3 ^ 3 * D0' + 9 * J0 * psi0 * C0' * fk 6 ^ 3) =
        -3 * A1 * B1 * C0 * D0 + 9 * A0 * B1 * A1 * D0 + 9 * A0 * B0 * C0 * D2 := by
      simp only [substPow_add, substPow_sub, substPow_mul (by omega : 0 < 3), A0, A1, B0, B1, C0, D0, D2]
      rw [show (-3 : PowerSeries ℤ) = ((-3 : ℤ) : PowerSeries ℤ) by norm_num,
        show (9 : PowerSeries ℤ) = ((9 : ℤ) : PowerSeries ℤ) by norm_num, hc (-3), hc 9]
    have hr3 : substPow 3 (9 * J0 * substPow 3 psi * C0' * fk 6 ^ 3) = 9 * A0 * B1 * C0 * D2 := by
      simp only [substPow_mul (by omega : 0 < 3), A0, B1, C0, D2]
      rw [show (9 : PowerSeries ℤ) = ((9 : ℤ) : PowerSeries ℤ) by norm_num, hc 9]
    rw [hr0, hr1, hr2, hr3]
    have hrem : (A0 - 3 * PowerSeries.X * A1) * (B0 + PowerSeries.X * B1) * (C0 + 9 * PowerSeries.X * A1) * (D0 + 9 * PowerSeries.X ^ 2 * D2) =
        (A0 * B0 * C0 * D0
          + PowerSeries.X * (A0 * B1 * C0 * D0 - 3 * A1 * B0 * C0 * D0 + 9 * A0 * B0 * A1 * D0)
          + PowerSeries.X ^ 2 * (-3 * A1 * B1 * C0 * D0 + 9 * A0 * B1 * A1 * D0 + 9 * A0 * B0 * C0 * D2)
          + PowerSeries.X ^ 3 * (9 * A0 * B1 * C0 * D2))
        + (27 : PowerSeries ℤ) * (
          -PowerSeries.X ^ 2 * A1 ^ 2 * B0 * D0
          - PowerSeries.X ^ 3 * A1 ^ 2 * B1 * D0
          - PowerSeries.X ^ 3 * A1 * B0 * C0 * D2
          - PowerSeries.X ^ 4 * A1 * B1 * C0 * D2
          + 3 * PowerSeries.X ^ 3 * A0 * B0 * A1 * D2
          + 3 * PowerSeries.X ^ 4 * A0 * B1 * A1 * D2
          - 9 * PowerSeries.X ^ 4 * A1 ^ 2 * B0 * D2
          - 9 * PowerSeries.X ^ 5 * A1 ^ 2 * B1 * D2) := by ring
    rw [hrem]
    exact psMod_add_mul_zero 27 _ _
  -- Step 3: Apply extract3 2 to hmain1 ∘ hexpand
  have hmain2 : psMod 27 (extract3 2 (Akps 7) * fk 1 ^ 11)
      (fk 2 ^ 3 * (-3 * fk 3 ^ 3 * substPow 3 psi * C0' * D0' +
        9 * J0 * substPow 3 psi * fk 3 ^ 3 * D0' +
        9 * J0 * psi0 * C0' * fk 6 ^ 3)) := by
    have hcomb := psMod_trans hmain1 (psMod_mul_left (fk 6 ^ 3) hexpand)
    have hex := extract3_psMod (r := 2) hcomb
    have hlhs_ex : extract3 2 (Akps 7 * fk 3 ^ 11) = extract3 2 (Akps 7) * fk 1 ^ 11 := by
      rw [show fk 3 ^ 11 = substPow 3 (fk 1 ^ 11) by
        rw [substPow_pow (by omega), substPow_fk (by omega) (by omega)]]
      exact extract3_mul_substPow3 (by omega) _ _
    have hrhs_ex : extract3 2 (fk 6 ^ 3 * (substPow 3 (J0 * psi0 * C0' * D0')
          + PowerSeries.X * substPow 3 (J0 * substPow 3 psi * C0' * D0' - 3 * fk 3 ^ 3 * psi0 * C0' * D0' + 9 * J0 * psi0 * fk 3 ^ 3 * D0')
          + PowerSeries.X ^ 2 * substPow 3 (-3 * fk 3 ^ 3 * substPow 3 psi * C0' * D0' + 9 * J0 * substPow 3 psi * fk 3 ^ 3 * D0' + 9 * J0 * psi0 * C0' * fk 6 ^ 3)
          + PowerSeries.X ^ 3 * substPow 3 (9 * J0 * substPow 3 psi * C0' * fk 6 ^ 3))) =
        fk 2 ^ 3 * (-3 * fk 3 ^ 3 * substPow 3 psi * C0' * D0' +
          9 * J0 * substPow 3 psi * fk 3 ^ 3 * D0' +
          9 * J0 * psi0 * C0' * fk 6 ^ 3) := by
      rw [mul_comm (fk 6 ^ 3), show fk 6 ^ 3 = substPow 3 (fk 2 ^ 3) by
        rw [substPow_pow (by omega), substPow_fk (by omega) (by omega)],
        extract3_mul_substPow3 (by omega), extract3_add, extract3_add, extract3_add,
        extract3_2_substPow3, extract3_2_X_mul_substPow3, extract3_2_X_sq_mul_substPow3,
        extract3_2_X_cube_mul_substPow3]
      ring
    rwa [hlhs_ex, hrhs_ex] at hex
  -- Step 4: Simplify the 3 terms mod 27 into 15 * (psi * substPow 3 psi * fk 2 ^ 2) * fk 1 ^ 11
  have hC0_mod9 : psMod 9 C0' (fk 1) := by
    have h := psMod_C_mul (-3) hJ0_mod3
    have h2 : psMod 9 (4 * fk 1 + ((-3 : ℤ) : PowerSeries ℤ) * J0) (4 * fk 1 + ((-3 : ℤ) : PowerSeries ℤ) * fk 1) :=
      psMod_add (psMod_refl 9 _) (psMod_of_dvd (by omega : (9 : ℤ) ∣ -3 * 3) h)
    convert h2 using 1 <;> (try dsimp only [C0']) <;> push_cast <;> ring
  have hD0_mod9 : psMod 9 D0' (fk 2) := by
    have h := psMod_C_mul (-3) hJ02_mod3
    have h2 : psMod 9 (4 * fk 2 + ((-3 : ℤ) : PowerSeries ℤ) * substPow 2 J0)
        (4 * fk 2 + ((-3 : ℤ) : PowerSeries ℤ) * fk 2) :=
      psMod_add (psMod_refl 9 _) (psMod_of_dvd (by omega : (9 : ℤ) ∣ -3 * 3) h)
    convert h2 using 1 <;> (try dsimp only [D0']) <;> push_cast <;> ring
  have hfk3_3_mod9 : psMod 9 (fk 3 ^ 3) (fk 1 ^ 9) := by
    have h := psMod_symm (psMod_cube_of_mod3 (psMod_fk_cube (k := 1) (by omega)))
    norm_num at h
    rwa [← pow_mul] at h
  have hT1 : psMod 27 (-3 * fk 3 ^ 3 * substPow 3 psi * C0' * D0')
      (-3 * fk 1 ^ 10 * fk 2 * substPow 3 psi) := by
    have hCD : psMod 9 (fk 3 ^ 3 * C0' * D0') (fk 1 ^ 9 * fk 1 * fk 2) :=
      psMod_mul (psMod_mul hfk3_3_mod9 hC0_mod9) hD0_mod9
    have h3 := psMod_of_dvd (by omega : (27 : ℤ) ∣ -3 * 9)
      (psMod_mul_right (substPow 3 psi) (psMod_C_mul (-3) hCD))
    convert h3 using 1 <;> push_cast <;> ring
  have hT2 : psMod 27 (9 * J0 * substPow 3 psi * fk 3 ^ 3 * D0')
      (9 * fk 1 ^ 10 * fk 2 * substPow 3 psi) := by
    have hJD : psMod 3 (J0 * fk 3 ^ 3 * D0') (fk 1 * fk 1 ^ 9 * fk 2) :=
      psMod_mul (psMod_mul hJ0_mod3 (psMod_of_dvd (by omega : (3 : ℤ) ∣ 9) hfk3_3_mod9))
        (psMod_of_dvd (by omega : (3 : ℤ) ∣ 9) hD0_mod9)
    have h9 := psMod_mul_right (substPow 3 psi) (psMod_C_mul 9 hJD)
    convert h9 using 1 <;> push_cast <;> ring
  have hT3 : psMod 27 (fk 2 ^ 3 * (9 * J0 * psi0 * C0' * fk 6 ^ 3))
      (9 * (psi * substPow 3 psi * fk 2 ^ 2) * fk 1 ^ 11) := by
    have hJC : psMod 3 (J0 * C0') (fk 1 * fk 1) :=
      psMod_mul hJ0_mod3 (psMod_of_dvd (by omega : (3 : ℤ) ∣ 9) hC0_mod9)
    have hstep1 : psMod 27 (fk 2 ^ 3 * (9 * J0 * psi0 * C0' * fk 6 ^ 3))
        (9 * (fk 1 * fk 6 * psi0) * fk 1 * fk 2 ^ 3 * fk 6 ^ 2) := by
      have h9 := psMod_mul_right (fk 2 ^ 3 * psi0 * fk 6 ^ 3) (psMod_C_mul 9 hJC)
      convert h9 using 1 <;> push_cast <;> ring
    have hfk6_sq : fk 6 ^ 2 = fk 3 * substPow 3 psi := by
      have h := congr_arg (substPow 3) fk2_sq_eq_fk1_mul_psi
      rw [substPow_pow (by omega), substPow_mul (by omega),
        substPow_fk (by omega) (by omega), substPow_fk (by omega) (by omega)] at h
      norm_num at h; exact h
    have halg : 9 * (fk 1 * fk 6 * psi0) * fk 1 * fk 2 ^ 3 * fk 6 ^ 2 =
        9 * fk 3 ^ 3 * (fk 1 * fk 2 ^ 4 * substPow 3 psi) := by
      rw [fk1_fk6_psi0_eq_fk2_fk3_sq, hfk6_sq]; ring
    have hstep2 : psMod 27 (9 * fk 3 ^ 3 * (fk 1 * fk 2 ^ 4 * substPow 3 psi))
        (9 * fk 1 ^ 9 * (fk 1 * fk 2 ^ 4 * substPow 3 psi)) := by
      have h9 := psMod_mul_right (fk 1 * fk 2 ^ 4 * substPow 3 psi)
        (psMod_C_mul 9 (psMod_of_dvd (by omega : (3 : ℤ) ∣ 9) hfk3_3_mod9))
      convert h9 using 1 <;> push_cast <;> ring
    have halg2 : 9 * fk 1 ^ 9 * (fk 1 * fk 2 ^ 4 * substPow 3 psi) =
        9 * (psi * substPow 3 psi * fk 2 ^ 2) * fk 1 ^ 11 := by
      have hpsi : fk 2 ^ 2 = fk 1 * psi := fk2_sq_eq_fk1_mul_psi
      calc 9 * fk 1 ^ 9 * (fk 1 * fk 2 ^ 4 * substPow 3 psi)
          = 9 * (fk 2 ^ 2) * fk 2 ^ 2 * substPow 3 psi * fk 1 ^ 10 := by ring
        _ = 9 * (fk 1 * psi) * fk 2 ^ 2 * substPow 3 psi * fk 1 ^ 10 := by rw [hpsi]
        _ = 9 * (psi * substPow 3 psi * fk 2 ^ 2) * fk 1 ^ 11 := by ring
    rw [halg] at hstep1
    rw [halg2] at hstep2
    exact psMod_trans hstep1 hstep2
  have hT12 : psMod 27 (fk 2 ^ 3 * (-3 * fk 3 ^ 3 * substPow 3 psi * C0' * D0' +
        9 * J0 * substPow 3 psi * fk 3 ^ 3 * D0'))
      (6 * (psi * substPow 3 psi * fk 2 ^ 2) * fk 1 ^ 11) := by
    have hadd := psMod_mul_left (fk 2 ^ 3) (psMod_add hT1 hT2)
    have halg : fk 2 ^ 3 * (-3 * fk 1 ^ 10 * fk 2 * substPow 3 psi + 9 * fk 1 ^ 10 * fk 2 * substPow 3 psi) =
        6 * (psi * substPow 3 psi * fk 2 ^ 2) * fk 1 ^ 11 := by
      have hpsi : fk 2 ^ 2 = fk 1 * psi := fk2_sq_eq_fk1_mul_psi
      calc fk 2 ^ 3 * (-3 * fk 1 ^ 10 * fk 2 * substPow 3 psi + 9 * fk 1 ^ 10 * fk 2 * substPow 3 psi)
          = 6 * (fk 2 ^ 2) * fk 2 ^ 2 * substPow 3 psi * fk 1 ^ 10 := by ring
        _ = 6 * (fk 1 * psi) * fk 2 ^ 2 * substPow 3 psi * fk 1 ^ 10 := by rw [hpsi]
        _ = 6 * (psi * substPow 3 psi * fk 2 ^ 2) * fk 1 ^ 11 := by ring
    rwa [halg] at hadd
  have hsum : psMod 27 (extract3 2 (Akps 7) * fk 1 ^ 11)
      ((15 * (psi * substPow 3 psi * fk 2 ^ 2)) * fk 1 ^ 11) := by
    have hsplit : fk 2 ^ 3 * (-3 * fk 3 ^ 3 * substPow 3 psi * C0' * D0' +
          9 * J0 * substPow 3 psi * fk 3 ^ 3 * D0' +
          9 * J0 * psi0 * C0' * fk 6 ^ 3) =
        fk 2 ^ 3 * (-3 * fk 3 ^ 3 * substPow 3 psi * C0' * D0' +
          9 * J0 * substPow 3 psi * fk 3 ^ 3 * D0') +
        fk 2 ^ 3 * (9 * J0 * psi0 * C0' * fk 6 ^ 3) := by ring
    rw [hsplit] at hmain2
    have hcomb := psMod_trans hmain2 (psMod_add hT12 hT3)
    convert hcomb using 1; ring
  have hu : (fk 1 ^ 11).coeff 0 = 1 := by
    have h0 : ∀ n, (fk 1 ^ n).coeff 0 = 1 := by
      intro n; induction n with
      | zero => simp
      | succ k ih => rw [pow_succ, PowerSeries.coeff_mul]; simp [ih, fk_coeff_zero]
    exact h0 11
  exact psMod_cancel_of_coeff_zero_eq_one hu hsum

theorem wishpool_solution : wishpool_target_prop := by
  intro n
  have hmod := extract3_Akps7_mod27 (4 * n + 3)
  rw [extract3_coeff, show 3 * (4 * n + 3) + 2 = 12 * n + 11 by omega] at hmod
  have hS0 : ((15 : PowerSeries ℤ) * (psi * substPow 3 psi * fk 2 ^ 2)).coeff (4 * n + 3) = 0 := by
    rw [show (15 : PowerSeries ℤ) = PowerSeries.C 15 by simp, PowerSeries.coeff_C_mul,
      coeff_S_4n_plus_3 n, mul_zero]
  rw [hS0, sub_zero] at hmod
  unfold Akps at hmod
  rw [PowerSeries.coeff_mk] at hmod
  exact Int.ofNat_dvd.mp (by norm_num; exact hmod)

