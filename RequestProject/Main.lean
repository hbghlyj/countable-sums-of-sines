import Mathlib
import RequestProject.SineBound
import RequestProject.Key
import RequestProject.Moments

open scoped BigOperators
open scoped Classical
open Complex Filter Topology

set_option maxHeartbeats 4000000
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-!
# Sums of countably many sines

Let `A : ℕ → ℂ` with `∑ ‖A i‖ < ∞`.

* **Part 1 (Entirety).** `f(z) = ∑ sin (A i z)` is entire (`fSum_differentiable`, proved in
  `SineBound.lean`).
* **Part 2 (Non-collapsing).** Grouping the `A i` by the value of `A i ^ 2`, set
  `S(λ) = ∑_{i : A i ^ 2 = λ} A i`. If `S(λ) ≠ 0` for infinitely many distinct nonzero `λ`,
  then `f` is **not** a finite sum of sines (`not_finite_sine_sum`).
-/

/-- The "no-cancellation" sum `S(λ) = ∑_{i : A i ^ 2 = λ} A i`. -/
noncomputable def Ssum (A : ℕ → ℂ) (l : ℂ) : ℂ := ∑' i, if A i ^ 2 = l then A i else 0

/-
For each `ε > 0`, only finitely many indices have `ε ≤ ‖A i‖ ^ 2`.
-/
lemma finite_large_index (A : ℕ → ℂ) (hA : Summable fun i => ‖A i‖) (ε : ℝ) (hε : 0 < ε) :
    {i : ℕ | ε ≤ ‖A i‖ ^ 2}.Finite := by
  have h_finite : Summable (fun i => ‖A i‖) := by
    exact hA;
  have := h_finite.tendsto_cofinite_zero;
  have := this.eventually ( gt_mem_nhds <| show 0 < Real.sqrt ε by positivity ) ; simp_all +decide [ Real.sqrt_le_iff ] ;

/-
`S` is absolutely summable, with `∑ ‖S l‖ ≤ ∑ ‖A i‖`.
-/
lemma summable_Ssum (A : ℕ → ℂ) (hA : Summable fun i => ‖A i‖) :
    Summable fun l => ‖Ssum A l‖ := by
  -- Define the equivalence `e` between the sigma type and ℕ.
  set e : (Σl : ℂ, {i : ℕ // A i ^ 2 = l}) → ℕ := fun p => p.2.val
  have he : Function.Bijective e := by
    exact ⟨ fun p q h => by aesop, fun i => ⟨ ⟨ A i ^ 2, ⟨ i, rfl ⟩ ⟩, by aesop ⟩ ⟩;
  have h_summable : Summable (fun p : Σl : ℂ, {i : ℕ // A i ^ 2 = l} => ‖A (p.2)‖) := by
    convert hA.comp_injective he.injective using 1;
  have h_summable : Summable (fun l : ℂ => ∑' (i : {i : ℕ // A i ^ 2 = l}), ‖A i‖) := by
    convert h_summable.sigma;
  refine' .of_nonneg_of_le ( fun l => norm_nonneg _ ) ( fun l => _ ) h_summable;
  convert norm_tsum_le_tsum_norm _;
  · rw [ tsum_eq_tsum_of_ne_zero_bij ];
    use fun x => ⟨ x, by
      aesop ⟩
    all_goals generalize_proofs at *;
    · intro x y; aesop;
    · exact fun x hx => ⟨ ⟨ x, by aesop ⟩, rfl ⟩;
    · aesop;
  · exact Summable.of_nonneg_of_le ( fun i => norm_nonneg _ ) ( fun i => by split_ifs <;> norm_num ) hA

/-
If `S(l) ≠ 0` then `l` is actually attained as some `A i ^ 2`.
-/
lemma Ssum_ne_zero_imp_mem_range (A : ℕ → ℂ) (l : ℂ) (hl : Ssum A l ≠ 0) :
    ∃ i, A i ^ 2 = l := by
  contrapose! hl; unfold Ssum at *; aesop;

/-
The support of `S` lies in a bounded set: `‖l‖ ≤ (sup ‖A i‖) ^ 2` when `S l ≠ 0`.
-/
lemma Ssum_bounded_support (A : ℕ → ℂ) (hA : Summable fun i => ‖A i‖) :
    ∃ C : ℝ, ∀ l, Ssum A l ≠ 0 → ‖l‖ ≤ C := by
  have h_bounded : ∃ C, ∀ l, Ssum A l ≠ 0 → ‖l‖ ≤ C := by
    have h_bound : ∃ C, ∀ i, ‖A i‖ ≤ C := by
      exact ⟨ _, fun i => Summable.le_tsum hA i ( fun _ _ => norm_nonneg _ ) ⟩
    obtain ⟨ C, hC ⟩ := h_bound; use C^2; intro l hl; rcases Ssum_ne_zero_imp_mem_range A l hl with ⟨ i, rfl ⟩ ; simpa using pow_le_pow_left₀ ( by positivity ) ( hC i ) 2;
  exact h_bounded

/-- Group a summable family over `ℕ` by the value of an arbitrary function `g`. -/
lemma tsum_group_by (F : ℕ → ℂ) (g : ℕ → ℂ) (hF : Summable F) :
    ∑' i, F i = ∑' l, ∑' (i : {i // g i = l}), F i := by
  have hinj := (hF.comp_injective (Equiv.sigmaFiberEquiv g).injective)
  calc ∑' i, F i = ∑' c, F ((Equiv.sigmaFiberEquiv g) c) :=
        ((Equiv.sigmaFiberEquiv g).tsum_eq F).symm
    _ = ∑' l, ∑' (i : {i // g i = l}), F i := hinj.tsum_sigma

/-- A sum over a fiber `{i // g i = l}` is the same as a sum with an indicator. -/
lemma tsum_subtype_if (g A : ℕ → ℂ) (l : ℂ) :
    ∑' (i : {i // g i = l}), A i = ∑' i, if g i = l then A i else 0 := by
  have := tsum_subtype {i | g i = l} A
  simp only [Set.indicator_apply, Set.mem_setOf_eq] at this
  exact this

/-
**Grouping by value.** `∑ i, A i ^ (2m+1) = ∑ l, S(l) * l ^ m`.
-/
lemma grouping (A : ℕ → ℂ) (hA : Summable fun i => ‖A i‖) (m : ℕ) :
    ∑' i, (A i) ^ (2 * m + 1) = ∑' l, Ssum A l * l ^ m := by
  -- Let `g i = A i ^ 2` and `F i = A i * (A i ^ 2) ^ m`.
  set g : ℕ → ℂ := fun i => A i ^ 2
  set F : ℕ → ℂ := fun i => A i * (A i ^ 2) ^ m;
  convert ( tsum_group_by F g _ ) using 1;
  · exact tsum_congr fun i => by ring;
  · refine' tsum_congr fun l => _;
    rw [ tsum_subtype_if, Ssum ];
    rw [ ← tsum_mul_right ] ; congr ; ext i ; aesop;
  · refine' .of_norm _;
    simp +zetaDelta at *;
    refine' .of_nonneg_of_le ( fun i => by positivity ) ( fun i => mul_le_mul_of_nonneg_left ( pow_le_pow_left₀ ( by positivity ) ( show ‖A i‖ ^ 2 ≤ ( ∑' i, ‖A i‖ ) ^ 2 by exact pow_le_pow_left₀ ( by positivity ) ( Summable.le_tsum ( hA ) i ( by norm_num ) ) _ ) _ ) ( by positivity ) ) ( hA.mul_right _ )

/-
For a weight `a` that is absolutely summable and bounded on its support, the moment series
`∑ l, a l * l ^ m` is summable.
-/
lemma summable_weight_pow (a : ℂ → ℂ) (C : ℝ)
    (ha : Summable fun l => ‖a l‖) (hCb : ∀ l, a l ≠ 0 → ‖l‖ ≤ C) (m : ℕ) :
    Summable fun l => a l * l ^ m := by
  refine' .of_norm _;
  refine' .of_nonneg_of_le ( fun l => norm_nonneg _ ) ( fun l => _ ) ( ha.mul_right ( C ^ m ) ) ; by_cases hl : a l = 0 <;> simp_all +decide [ norm_mul, norm_pow ] ; gcongr ; aesop;

/-
**Polynomial filter (linear-recurrence reduction).** If the moments of a weight `a` match a
finite exponential sum `∑_{j ∈ s} T j * (μ j) ^ m`, then multiplying `a` by `∏_{j ∈ s} (· - μ j)`
annihilates all the moments.
-/
lemma filter_moments {N : ℕ} (μ : Fin N → ℂ) (C : ℝ) (hC0 : 0 ≤ C) :
    ∀ (s : Finset (Fin N)) (a : ℂ → ℂ) (T : Fin N → ℂ),
      (Summable fun l => ‖a l‖) → (∀ l, a l ≠ 0 → ‖l‖ ≤ C) →
      (∀ m, ∑' l, a l * l ^ m = ∑ j ∈ s, T j * (μ j) ^ m) →
      ∀ m, ∑' l, (a l * ∏ j ∈ s, (l - μ j)) * l ^ m = 0 := by
  intro s;
  induction' s using Finset.induction with j₀ t hj₀ ih;
  · aesop;
  · intro a T ha hC hT m
    set a' : ℂ → ℂ := fun l => a l * (l - μ j₀)
    set T' : Fin N → ℂ := fun j => T j * (μ j - μ j₀);
    -- Apply the induction hypothesis to `a'` and `T'`.
    have h_ind : ∀ m, ∑' l, a' l * l ^ m = ∑ j ∈ t, T' j * μ j ^ m := by
      intro m
      have h_sum : ∑' l, a' l * l ^ m = (∑' l, a l * l ^ (m + 1)) - μ j₀ * (∑' l, a l * l ^ m) := by
        rw [ ← tsum_mul_left ] ; rw [ ← Summable.tsum_sub ] ; congr ; ext l ; ring;
        · convert summable_weight_pow a C ha hC ( m + 1 ) using 1;
        · have := summable_weight_pow a C ha hC m;
          exact this.mul_left _;
      simp_all +decide [ Finset.sum_insert hj₀, mul_sub, sub_mul, pow_succ, mul_assoc, mul_comm, mul_left_comm, tsum_mul_left, tsum_mul_right ];
      convert congr_arg ( fun x : ℂ => x - μ j₀ * ( T j₀ * μ j₀ ^ m + ∑ j ∈ t, T j * μ j ^ m ) ) ( hT ( m + 1 ) ) using 1 <;> ring!;
      · simpa only [ mul_assoc, mul_comm, mul_left_comm ] using by ring;
      · simp +decide [ mul_assoc, mul_comm, mul_left_comm, Finset.mul_sum _ _ _, Finset.sum_add_distrib ] ; ring;
    convert ih a' T' _ _ h_ind m using 1;
    · grind +qlia;
    · refine' .of_nonneg_of_le ( fun l => norm_nonneg _ ) ( fun l => _ ) ( ha.mul_right ( C + ‖μ j₀‖ ) );
      by_cases hl : a l = 0 <;> simp_all +decide;
      · grind +qlia;
      · exact le_trans ( norm_mul_le _ _ ) ( mul_le_mul_of_nonneg_left ( le_trans ( norm_sub_le _ _ ) ( add_le_add ( hC l hl ) le_rfl ) ) ( norm_nonneg _ ) );
    · exact fun l hl => hC l <| by aesop;

/-- **Part 1 (Entirety).** `f(z) = ∑ sin (A i z)` is entire. -/
theorem entire (A : ℕ → ℂ) (hA : Summable fun i => ‖A i‖) :
    Differentiable ℂ (fSum A) :=
  fSum_differentiable A hA

/-
**Part 2 (Non-collapsing).** If `S(λ) ≠ 0` for infinitely many distinct nonzero `λ`, then
`f(z) = ∑ sin (A i z)` cannot be written as a finite sum of sines.
-/
theorem not_finite_sine_sum (A : ℕ → ℂ) (hA : Summable fun i => ‖A i‖)
    (hinf : {l : ℂ | l ≠ 0 ∧ Ssum A l ≠ 0}.Infinite) :
    ¬ ∃ (N : ℕ) (c B : Fin N → ℂ), ∀ z, fSum A z = ∑ j, c j * Complex.sin (B j * z) := by
  by_contra h
  obtain ⟨N, c, B, h_contra⟩ := h
  set μ := fun j => (B j) ^ 2
  set T := fun j => c j * B j
  set S' := fun l => (Ssum A l) * (∏ j, (l - μ j)) with hS';
  -- By `filter_moments`, we have `∀ m, ∑' l, S' l * l ^ m = 0`.
  have h_filter : ∀ m : ℕ, ∑' l, S' l * l ^ m = 0 := by
    have h_filter : ∀ m : ℕ, ∑' l, (Ssum A l) * l ^ m = ∑ j, T j * (μ j) ^ m := by
      intro m
      have := Moments.moment_eq A hA h_contra m
      have := grouping A hA m
      simp_all +decide [ pow_succ ];
      convert this.symm using 2 ; ring!;
    convert filter_moments μ ( Max.max ( Classical.choose ( Ssum_bounded_support A hA ) ) 0 ) ( le_max_right _ _ ) Finset.univ ( Ssum A ) T ( summable_Ssum A hA ) ( fun l hl => le_trans ( Classical.choose_spec ( Ssum_bounded_support A hA ) l hl ) ( le_max_left _ _ ) ) _ using 1;
    assumption;
  -- By `KeyVanish.key_vanish`, we have `∀ l, S' l = 0`.
  have h_key_vanish : ∀ l, S' l = 0 := by
    apply KeyVanish.key_vanish;
    · obtain ⟨ C, hC ⟩ := Ssum_bounded_support A hA;
      have h_summable_S' : Summable (fun l => ‖Ssum A l‖ * (∏ j, (C + ‖μ j‖))) := by
        exact Summable.mul_right _ ( summable_Ssum A hA );
      refine' .of_nonneg_of_le ( fun l => norm_nonneg _ ) ( fun l => _ ) h_summable_S';
      by_cases hl : Ssum A l = 0 <;> simp_all +decide;
      exact Finset.prod_le_prod ( fun _ _ => norm_nonneg _ ) fun _ _ => le_trans ( norm_sub_le _ _ ) ( add_le_add ( hC _ hl ) le_rfl );
    · intro ε hε;
      refine' Set.Finite.subset ( Set.Finite.image ( fun i => A i ^ 2 ) ( finite_large_index A hA ε hε ) ) _;
      intro l hl; obtain ⟨ i, hi ⟩ := Ssum_ne_zero_imp_mem_range A l ( show Ssum A l ≠ 0 from fun h => hl.2 <| by aesop ) ; use i; aesop;
    · assumption;
  -- If `S' l = 0`, then since `S' l = Ssum A l * ∏ j, (l - μ j)`, we get `∏ j, (l - μ j) = 0`, so by `Finset.prod_eq_zero_iff` there is `j` with `l - μ j = 0`, i.e. `l = μ j ∈ Set.range _`.
  have h_range : ∀ l, Ssum A l ≠ 0 → ∃ j, l = μ j := by
    intro l hl; specialize h_key_vanish l; simp_all +decide [ Finset.prod_eq_zero_iff, sub_eq_zero ] ;
  exact hinf ( Set.Finite.subset ( Set.toFinite ( Set.range μ ) ) fun l hl => by obtain ⟨ j, rfl ⟩ := h_range l hl.2; exact Set.mem_range_self j )