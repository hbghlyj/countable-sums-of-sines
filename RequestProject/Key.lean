import Mathlib

open scoped BigOperators
open scoped Classical
open Complex Filter Topology

set_option maxHeartbeats 4000000
set_option relaxedAutoImplicit false
set_option autoImplicit false

namespace KeyVanish

/-
A nonzero, summable, "discrete away from 0" family of complex weights has an element of
maximal modulus.
-/
lemma exists_max_modulus (S : ℂ → ℂ)
    (hfin : ∀ ε : ℝ, 0 < ε → {l : ℂ | ε ≤ ‖l‖ ∧ S l ≠ 0}.Finite)
    (l₁ : ℂ) (hl₁ : S l₁ ≠ 0) (hl₁0 : l₁ ≠ 0) :
    ∃ l₀, S l₀ ≠ 0 ∧ ∀ l, S l ≠ 0 → ‖l‖ ≤ ‖l₀‖ := by
  -- Consider the set $F := \{ l \mid \|l₁\| \leq \|l\| \land S(l) \neq 0 \}$. Since $\|l₁\| > 0$, $hfin \|l₁\|$ shows $F$ is finite.
  set F := {l : ℂ | ‖l₁‖ ≤ ‖l‖ ∧ S l ≠ 0} with hF_def
  have hF_finite : F.Finite := by
    exact hfin _ ( norm_pos_iff.mpr hl₁0 );
  -- Since $F$ is finite, it must have a maximal element with respect to the norm.
  obtain ⟨l₀, hl₀⟩ : ∃ l₀ ∈ F, ∀ l ∈ F, ‖l‖ ≤ ‖l₀‖ := by
    apply_rules [ Set.exists_max_image ] ; aesop;
    exact ⟨ l₁, le_rfl, hl₁ ⟩;
  exact ⟨ l₀, hl₀.1.2, fun l hl => if h : ‖l₁‖ ≤ ‖l‖ then hl₀.2 l ⟨ h, hl ⟩ else by linarith [ hl₀.1.1, norm_nonneg l₁, norm_nonneg l ] ⟩

/-
The generating function `∑ S l / (1 - l b r)` vanishes, because all moments `∑ S l * l^m`
vanish and the geometric series can be summed termwise (Fubini).
-/
lemma Phi_eq_zero (S : ℂ → ℂ) (hS : Summable fun l => ‖S l‖) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ l, S l ≠ 0 → ‖l‖ ≤ C) (hmom : ∀ m : ℕ, ∑' l, S l * l ^ m = 0)
    (b : ℂ) (r : ℝ) (hr : 0 ≤ r) (hlt : C * ‖b‖ * r < 1) :
    ∑' l, S l / (1 - l * b * (r : ℂ)) = 0 := by
  -- By Fubini's theorem, we can interchange the order of summation.
  have h_fubini : ∑' l, S l / (1 - l * b * r) = ∑' m : ℕ, ∑' l, S l * (l * b * r) ^ m := by
    rw [ ← Summable.tsum_comm ];
    · refine' tsum_congr fun l => _;
      by_cases hl : S l = 0 <;> by_cases hl' : l = 0 <;> simp_all +decide [ div_eq_mul_inv, tsum_mul_left, tsum_geometric_of_norm_lt_one ];
      rw [ tsum_geometric_of_norm_lt_one ];
      simpa [ abs_of_nonneg hr ] using lt_of_le_of_lt ( mul_le_mul_of_nonneg_right ( mul_le_mul_of_nonneg_right ( hC l hl ) ( norm_nonneg _ ) ) hr ) hlt;
    · have h_summable : Summable (fun p : ℕ × ℂ => ‖S p.2‖ * (C * ‖b‖ * r) ^ p.1) := by
        have h_summable : Summable (fun m : ℕ => (C * ‖b‖ * r) ^ m) := by
          exact summable_geometric_of_lt_one ( by positivity ) hlt;
        exact .of_norm <| by simpa [ mul_comm ] using Summable.mul_norm ( h_summable.norm ) ( hS.norm ) ;
      refine' .of_norm <| h_summable.of_nonneg_of_le ( fun p => norm_nonneg _ ) ( fun p => _ );
      by_cases h : S p.2 = 0 <;> simp_all +decide [ mul_pow ];
      · aesop;
      · simp [Function.uncurry];
        rw [ abs_of_nonneg hr ] ; gcongr ; aesop;
  simp_all +decide [ mul_pow, ← mul_assoc, tsum_mul_right ]

/-
For a non-top element `l ≠ l₀` (of modulus `≤ ‖l₀‖`), the denominator `1 - l (conj l₀) r`
stays bounded away from `0` over `r ∈ [0, 1/‖l₀‖²]`.
-/
lemma denom_pos (S : ℂ → ℂ) (l₀ : ℂ) (hl₀0 : l₀ ≠ 0)
    (hC : ∀ l, S l ≠ 0 → ‖l‖ ≤ ‖l₀‖)
    (l : ℂ) (hl : S l ≠ 0) (hne : l ≠ l₀) :
    ∃ d : ℝ, 0 < d ∧ ∀ r : ℝ, 0 ≤ r → r ≤ 1 / ‖l₀‖ ^ 2 →
      d ≤ ‖1 - l * (starRingEnd ℂ l₀) * (r : ℂ)‖ := by
  -- First show `φ r > 0` for every `r ∈ K`, i.e. `1 - l * c * (r:ℂ) ≠ 0`.
  have hφ_pos : ∀ r : ℝ, 0 ≤ r → r ≤ 1 / ‖l₀‖^2 → 1 - l * starRingEnd ℂ l₀ * r ≠ 0 := by
    intro r hr₁ hr₂;
    by_contra h_contra
    have h_eq : l * starRingEnd ℂ l₀ = 1 / r := by
      exact eq_one_div_of_mul_eq_one_left <| by linear_combination' -h_contra;
    have h_norm : ‖l‖ * ‖l₀‖ = 1 / r := by
      simpa [ abs_of_nonneg hr₁ ] using congr_arg Norm.norm h_eq
    have h_r : r = 1 / (‖l‖ * ‖l₀‖) := by
      rw [ h_norm, one_div_one_div ]
    have h_r_le : r ≤ 1 / ‖l₀‖^2 := by
      exact hr₂
    have h_eq_r : r = 1 / ‖l₀‖^2 := by
      exact le_antisymm h_r_le ( h_r.symm ▸ one_div_le_one_div_of_le ( mul_pos ( norm_pos_iff.mpr ( show l ≠ 0 from by rintro rfl; simp_all +decide [ sq ] ) ) ( norm_pos_iff.mpr hl₀0 ) ) ( by nlinarith [ hC l hl, norm_nonneg l, norm_nonneg l₀ ] ) )
    have h_eq_l : l = l₀ := by
      have h_eq_l : l * starRingEnd ℂ l₀ = l₀ * starRingEnd ℂ l₀ := by
        convert h_eq using 1 ; norm_num [ h_eq_r ] ; ring;
        simp +decide [ Complex.mul_conj, Complex.normSq_eq_norm_sq ];
      exact mul_right_cancel₀ ( show starRingEnd ℂ l₀ ≠ 0 from by simpa [ hl₀0 ] ) h_eq_l
    contradiction;
  -- Consider the continuous real function `φ r = ‖1 - l * c * (r:ℂ)‖` on the compact interval `K = Set.Icc (0:ℝ) (1/ρ^2)` (nonempty since `0 ≤ 1/ρ^2`).
  set φ : ℝ → ℝ := fun r => ‖1 - l * starRingEnd ℂ l₀ * r‖
  have hφ_cont : ContinuousOn φ (Set.Icc (0 : ℝ) (1 / ‖l₀‖^2)) := by
    fun_prop;
  obtain ⟨ x, hx₁, hx₂ ⟩ := IsCompact.exists_isMinOn ( CompactIccSpace.isCompact_Icc ) ⟨ 0, Set.left_mem_Icc.mpr <| by positivity ⟩ hφ_cont;
  exact ⟨ φ x, norm_pos_iff.mpr ( hφ_pos x hx₁.1 hx₁.2 ), fun r hr₁ hr₂ => hx₂ ⟨ hr₁, hr₂ ⟩ ⟩

/-- A single positive lower bound `d` on all denominators `1 - l (conj l₀) r`, uniformly over
non-top support elements `l ≠ l₀` and over `r ∈ [0, 1/‖l₀‖²]`. -/
lemma exists_uniform_denom (S : ℂ → ℂ) (l₀ : ℂ) (hl₀0 : l₀ ≠ 0)
    (hfin : ∀ ε : ℝ, 0 < ε → {l : ℂ | ε ≤ ‖l‖ ∧ S l ≠ 0}.Finite)
    (hC : ∀ l, S l ≠ 0 → ‖l‖ ≤ ‖l₀‖) :
    ∃ d : ℝ, 0 < d ∧ ∀ l, S l ≠ 0 → l ≠ l₀ → ∀ r : ℝ, 0 ≤ r → r ≤ 1 / ‖l₀‖ ^ 2 →
      d ≤ ‖1 - l * (starRingEnd ℂ l₀) * (r : ℂ)‖ := by
  have h_denom_pos : ∃ d₁ : ℝ, 0 < d₁ ∧ ∀ l : ℂ, S l ≠ 0 → l ≠ l₀ → ‖l‖ ≥ ‖l₀‖ / 2 → ∀ r : ℝ, 0 ≤ r → r ≤ 1 / ‖l₀‖^2 → d₁ ≤ ‖1 - l * (starRingEnd ℂ l₀) * r‖ := by
    have h_denom_pos : ∀ l : ℂ, S l ≠ 0 → l ≠ l₀ → ‖l‖ ≥ ‖l₀‖ / 2 → ∃ d : ℝ, 0 < d ∧ ∀ r : ℝ, 0 ≤ r → r ≤ 1 / ‖l₀‖^2 → d ≤ ‖1 - l * (starRingEnd ℂ l₀) * r‖ := by
      exact fun l hl hl' hl'' => denom_pos S l₀ hl₀0 hC l hl hl';
    have h_finite : Set.Finite {l : ℂ | S l ≠ 0 ∧ l ≠ l₀ ∧ ‖l‖ ≥ ‖l₀‖ / 2} := by
      exact Set.Finite.subset ( hfin ( ‖l₀‖ / 2 ) ( half_pos ( norm_pos_iff.mpr hl₀0 ) ) ) fun x hx => ⟨ hx.2.2, hx.1 ⟩;
    choose! d hd₁ hd₂ using h_denom_pos;
    by_cases h_empty : {l : ℂ | S l ≠ 0 ∧ l ≠ l₀ ∧ ‖l‖ ≥ ‖l₀‖ / 2}.Nonempty;
    · obtain ⟨l₁, hl₁⟩ : ∃ l₁ ∈ {l : ℂ | S l ≠ 0 ∧ l ≠ l₀ ∧ ‖l‖ ≥ ‖l₀‖ / 2}, ∀ l ∈ {l : ℂ | S l ≠ 0 ∧ l ≠ l₀ ∧ ‖l‖ ≥ ‖l₀‖ / 2}, d l₁ ≤ d l := by
        apply_rules [ Set.exists_min_image ];
      exact ⟨ d l₁, hd₁ l₁ hl₁.1.1 hl₁.1.2.1 hl₁.1.2.2, fun l hl hl' hl'' r hr₁ hr₂ => le_trans ( hl₁.2 l ⟨ hl, hl', hl'' ⟩ ) ( hd₂ l hl hl' hl'' r hr₁ hr₂ ) ⟩;
    · exact ⟨ 1, zero_lt_one, fun l hl hl' hl'' r hr₁ hr₂ => False.elim <| h_empty ⟨ l, hl, hl', hl'' ⟩ ⟩;
  have h_denom_pos_small : ∀ l : ℂ, S l ≠ 0 → l ≠ l₀ → ‖l‖ < ‖l₀‖ / 2 → ∀ r : ℝ, 0 ≤ r → r ≤ 1 / ‖l₀‖^2 → 1 / 2 ≤ ‖1 - l * (starRingEnd ℂ l₀) * (r : ℂ)‖ := by
    intros l hl hl' hl'' r hr₁ hr₂
    have hnorm : ‖l * (starRingEnd ℂ l₀) * (r : ℂ)‖ = ‖l‖ * ‖l₀‖ * r := by
      simp [ Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr₁ ]
    have hb : (0:ℝ) < ‖l₀‖ := norm_pos_iff.mpr hl₀0
    have h_bound : ‖l * (starRingEnd ℂ l₀) * (r : ℂ)‖ ≤ 1 / 2 := by
      rw [ hnorm ]
      have h1 : ‖l‖ * ‖l₀‖ * r ≤ (‖l₀‖ / 2) * ‖l₀‖ * r :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_of_lt hl'') (norm_nonneg l₀)) hr₁
      have hbr : ‖l₀‖ ^ 2 * r ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hr₂ (le_of_lt (pow_pos hb 2))
        rwa [ mul_one_div, div_self (ne_of_gt (pow_pos hb 2)) ] at this
      nlinarith [ h1, hbr, hb ];
    have hkey := norm_sub_norm_le ( 1 : ℂ ) ( l * ( starRingEnd ℂ l₀ ) * (r : ℂ) )
    rw [ norm_one ] at hkey
    linarith [ h_bound, hkey ];
  obtain ⟨ d₁, hd₁₀, hd₁ ⟩ := h_denom_pos; exact ⟨ Min.min d₁ ( 1 / 2 ), lt_min hd₁₀ ( by norm_num ), fun l hl hl' r hr₁ hr₂ => if h : ‖l‖ ≥ ‖l₀‖ / 2 then le_trans ( min_le_left _ _ ) ( hd₁ l hl hl' h r hr₁ hr₂ ) else le_trans ( min_le_right _ _ ) ( h_denom_pos_small l hl hl' ( lt_of_not_ge h ) r hr₁ hr₂ ) ⟩

/-
A uniform (in `r ∈ [0, 1/‖l₀‖²]`) bound on the "remaining" sum (everything but the top term).
-/
lemma rest_bounded (S : ℂ → ℂ) (hS : Summable fun l => ‖S l‖) (l₀ : ℂ) (hl₀0 : l₀ ≠ 0)
    (hfin : ∀ ε : ℝ, 0 < ε → {l : ℂ | ε ≤ ‖l‖ ∧ S l ≠ 0}.Finite)
    (hC : ∀ l, S l ≠ 0 → ‖l‖ ≤ ‖l₀‖) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r : ℝ, 0 ≤ r → r ≤ 1 / ‖l₀‖ ^ 2 →
      ‖∑' l, (if l = l₀ then 0 else S l / (1 - l * (starRingEnd ℂ l₀) * (r : ℂ)))‖ ≤ B := by
  obtain ⟨ d, hd_pos, hd ⟩ := exists_uniform_denom S l₀ hl₀0 hfin hC;
  refine' ⟨ ∑' l, ‖S l‖ / d, _, _ ⟩;
  · exact tsum_nonneg fun _ => div_nonneg ( norm_nonneg _ ) hd_pos.le;
  · intro r hr₁ hr₂
    have h_le : ∀ l : ℂ, ‖if l = l₀ then 0 else S l / (1 - l * (starRingEnd ℂ) l₀ * (r : ℂ))‖ ≤ ‖S l‖ / d := by
      intro l; split_ifs <;> simp_all +decide [ div_eq_mul_inv ] ;
      exact if h : S l = 0 then by simp +decide [ h ] else by gcongr ; exact hd l h ‹_› r hr₁ hr₂;
    refine' le_trans ( norm_tsum_le_tsum_norm _ ) ( Summable.tsum_le_tsum h_le _ _ );
    · exact Summable.of_nonneg_of_le ( fun l => norm_nonneg _ ) h_le ( hS.div_const d );
    · exact Summable.of_nonneg_of_le ( fun l => norm_nonneg _ ) h_le ( hS.div_const d );
    · exact hS.div_const d

/-
The top term `‖S l₀‖ / (1 - ‖l₀‖² r)` is bounded uniformly over `r ∈ [0, 1/‖l₀‖²)`. This
combines `Phi_eq_zero` (the generating function vanishes) with `rest_bounded`.
-/
lemma top_term_le (S : ℂ → ℂ) (hS : Summable fun l => ‖S l‖)
    (hfin : ∀ ε : ℝ, 0 < ε → {l : ℂ | ε ≤ ‖l‖ ∧ S l ≠ 0}.Finite)
    (hmom : ∀ m : ℕ, ∑' l, S l * l ^ m = 0)
    (l₀ : ℂ) (hl₀0 : l₀ ≠ 0) (hl₀ : S l₀ ≠ 0)
    (hC : ∀ l, S l ≠ 0 → ‖l‖ ≤ ‖l₀‖) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r : ℝ, 0 ≤ r → ‖l₀‖ ^ 2 * r < 1 →
      ‖S l₀‖ / (1 - ‖l₀‖ ^ 2 * r) ≤ B := by
  obtain ⟨d, hd_pos, hd_bound⟩ : ∃ d > 0, ∀ l, S l ≠ 0 → l ≠ l₀ → ∀ r : ℝ, 0 ≤ r → r ≤ 1 / ‖l₀‖ ^ 2 → d ≤ ‖1 - l * (starRingEnd ℂ l₀) * (r : ℂ)‖ := by
    convert exists_uniform_denom S l₀ hl₀0 hfin hC using 1;
  obtain ⟨B, hB_pos, hB_bound⟩ : ∃ B > 0, ∀ r : ℝ, 0 ≤ r → r ≤ 1 / ‖l₀‖ ^ 2 → ‖∑' l, (if l = l₀ then 0 else S l / (1 - l * (starRingEnd ℂ l₀) * (r : ℂ)))‖ ≤ B := by
    obtain ⟨ B, hB₁, hB₂ ⟩ := rest_bounded S hS l₀ hl₀0 hfin hC; exact ⟨ Max.max B 1, by positivity, fun r hr₁ hr₂ => le_trans ( hB₂ r hr₁ hr₂ ) ( le_max_left _ _ ) ⟩ ;
  refine' ⟨ B, hB_pos.le, fun r hr₁ hr₂ => _ ⟩;
  have h_split : ∑' l, S l / (1 - l * (starRingEnd ℂ l₀) * (r : ℂ)) = S l₀ / (1 - l₀ * (starRingEnd ℂ l₀) * (r : ℂ)) + ∑' l, (if l = l₀ then 0 else S l / (1 - l * (starRingEnd ℂ l₀) * (r : ℂ))) := by
    rw [ Summable.tsum_eq_add_tsum_ite ];
    have h_summable : Summable (fun l => ‖S l‖ / ‖1 - l * (starRingEnd ℂ l₀) * (r : ℂ)‖) := by
      have h_summable : ∀ l, S l ≠ 0 → ‖1 - l * (starRingEnd ℂ l₀) * (r : ℂ)‖ ≥ min d (1 - ‖l₀‖ ^ 2 * r) := by
        intro l hl; by_cases hl' : l = l₀ <;> simp_all +decide ;
        · norm_num [ Complex.mul_conj, Complex.normSq_eq_norm_sq ];
          norm_cast;
          exact Or.inr ( by rw [ Real.norm_of_nonneg ] <;> nlinarith );
        · exact Or.inl <| hd_bound l hl hl' r hr₁ <| by rw [ inv_eq_one_div, le_div_iff₀ <| by positivity ] ; nlinarith;
      refine' .of_nonneg_of_le ( fun l => div_nonneg ( norm_nonneg _ ) ( norm_nonneg _ ) ) ( fun l => _ ) ( hS.mul_right ( 1 / min d ( 1 - ‖l₀‖ ^ 2 * r ) ) );
      by_cases hl : S l = 0 <;> simp_all +decide [ div_eq_mul_inv ];
      exact inv_anti₀ ( lt_min hd_pos ( by linarith ) ) ( by cases h_summable l hl <;> cases min_cases d ( 1 - ‖l₀‖ ^ 2 * r ) <;> linarith );
    exact .of_norm <| by simpa using h_summable;
  have h_zero : ∑' l, S l / (1 - l * (starRingEnd ℂ l₀) * (r : ℂ)) = 0 := by
    convert Phi_eq_zero S hS ‖l₀‖ ( by positivity ) hC hmom ( starRingEnd ℂ l₀ ) r hr₁ _ using 1;
    grind +suggestions;
  convert hB_bound r hr₁ ( by rw [ le_div_iff₀ ( by positivity ) ] ; nlinarith ) using 1;
  rw [ eq_neg_of_add_eq_zero_right ( h_split.symm.trans h_zero ) ] ; norm_num;
  norm_num [ Complex.mul_conj, Complex.normSq_eq_norm_sq ];
  norm_cast ; norm_num [ abs_of_nonneg ( sub_nonneg_of_le hr₂.le ) ]

/-
**The KEY lemma.** Let `S : ℂ → ℂ` be summable, supported on a set whose only possible
accumulation point is `0` (`hfin`), and suppose all moments vanish: `∑ l, S l * l^m = 0` for all
`m`. Then `S` is identically zero.
-/
theorem key_vanish (S : ℂ → ℂ) (hS : Summable fun l => ‖S l‖)
    (hfin : ∀ ε : ℝ, 0 < ε → {l : ℂ | ε ≤ ‖l‖ ∧ S l ≠ 0}.Finite)
    (hmom : ∀ m : ℕ, ∑' l, S l * l ^ m = 0) :
    ∀ l, S l = 0 := by
  -- Suppose `S` is not identically zero. We'll derive a contradiction.
  by_contra h_nonzero
  obtain ⟨l₁, hl₁⟩ : ∃ l₁ : ℂ, S l₁ ≠ 0 ∧ l₁ ≠ 0 := by
    contrapose! h_nonzero;
    intro l; specialize hmom 0; simp_all +decide [ tsum_eq_single 0 ] ;
    rw [ tsum_eq_single 0 ] at hmom;
    · grind +splitImp;
    · exact fun l hl => Classical.not_not.1 fun h => hl <| h_nonzero l h
  obtain ⟨l₀, hl₀, hC⟩ : ∃ l₀ : ℂ, S l₀ ≠ 0 ∧ ∀ l, S l ≠ 0 → ‖l‖ ≤ ‖l₀‖ := by
    apply exists_max_modulus S hfin l₁ hl₁.left hl₁.right;
  -- Apply `top_term_le` to get `B ≥ 0` such that `‖S l₀‖ / (1 - ‖l₀‖^2 * r) ≤ B` for all `r` with `0 ≤ r` and `‖l₀‖^2 * r < 1`.
  obtain ⟨B, hB_nonneg, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ r : ℝ, 0 ≤ r → ‖l₀‖^2 * r < 1 → ‖S l₀‖ / (1 - ‖l₀‖^2 * r) ≤ B := by
    apply_rules [ top_term_le ];
    intro h; specialize hC l₁ hl₁.1; aesop;
  -- Choose `η := ‖S l₀‖ / (‖S l₀‖ + B + 1)`. Then `0 < η < 1` (numerator `> 0`, denominator `> numerator` since `B + 1 > 0`).
  set η := ‖S l₀‖ / (‖S l₀‖ + B + 1) with hη_def
  have hη_pos : 0 < η := by
    exact div_pos ( norm_pos_iff.mpr hl₀ ) ( by positivity )
  have hη_lt_one : η < 1 := by
    rw [ div_lt_iff₀ ] <;> linarith [ norm_pos_iff.mpr hl₀ ];
  -- Put `r := (1 - η) / ‖l₀‖^2`. Then `0 ≤ r` (as `η ≤ 1`) and `‖l₀‖^2 * r = 1 - η < 1` (since `‖l₀‖^2 ≠ 0`), so the bound applies: `‖S l₀‖ / (1 - ‖l₀‖^2*r) ≤ B`, i.e. `‖S l₀‖ / η ≤ B`.
  set r := (1 - η) / ‖l₀‖^2 with hr_def
  have hr_nonneg : 0 ≤ r := by
    exact div_nonneg ( sub_nonneg.2 hη_lt_one.le ) ( sq_nonneg _ )
  have hr_lt_one : ‖l₀‖^2 * r < 1 := by
    rw [ mul_div_cancel₀ ] <;> aesop
  have hr_bound : ‖S l₀‖ / η ≤ B := by
    convert hB r hr_nonneg hr_lt_one using 1 ; rw [ mul_div_cancel₀ _ ( pow_ne_zero 2 <| norm_ne_zero_iff.mpr <| show l₀ ≠ 0 from by aesop ) ] ; ring;
  rw [ div_div_eq_mul_div, div_le_iff₀ ] at hr_bound <;> nlinarith [ norm_pos_iff.mpr hl₀ ]

end KeyVanish