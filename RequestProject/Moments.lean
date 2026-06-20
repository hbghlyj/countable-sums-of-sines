import Mathlib
import RequestProject.SineBound

open scoped BigOperators
open scoped Classical
open Complex Filter Topology Metric

set_option maxHeartbeats 4000000
set_option relaxedAutoImplicit false
set_option autoImplicit false

namespace Moments

/-
Every iterated derivative of `Complex.sin` is one of `±sin, ±cos`, hence bounded by `exp ‖w‖`.
-/
lemma norm_iteratedDeriv_sin_le (n : ℕ) (w : ℂ) :
    ‖iteratedDeriv n Complex.sin w‖ ≤ Real.exp ‖w‖ := by
  rcases Nat.even_or_odd' n with ⟨ k, rfl | rfl ⟩;
  · rw [ iteratedDeriv_eq_iterate ];
    -- By definition of $f$, we know that its $2k$-th derivative is $(-1)^k \sin$.
    have h_deriv : deriv^[2 * k] Complex.sin = fun z => (-1 : ℂ) ^ k * Complex.sin z := by
      induction k <;> simp_all +decide [ Nat.mul_succ, pow_succ, Function.iterate_succ_apply' ];
    norm_num [ h_deriv, Complex.sin, Complex.exp_re, Complex.exp_im ];
    refine' le_trans ( div_le_div_of_nonneg_right ( norm_sub_le _ _ ) zero_le_two ) _ ; norm_num [ Complex.norm_exp ];
    linarith [ Real.exp_le_exp.2 ( show w.im ≤ ‖w‖ by exact le_trans ( Complex.im_le_norm _ ) ( by norm_num ) ), Real.exp_le_exp.2 ( show -w.im ≤ ‖w‖ by exact le_trans ( neg_le_abs _ ) ( Complex.abs_im_le_norm _ ) ) ];
  · convert norm_cos_le w using 1 ; rw [ Complex.iteratedDeriv_odd_sin ] ; norm_num

/-
The odd derivatives of sine at `0`: `sin^{(2m+1)}(0) = (-1)^m`.
-/
lemma iteratedDeriv_sin_zero (m : ℕ) :
    iteratedDeriv (2 * m + 1) Complex.sin 0 = (-1) ^ m := by
  induction m <;> simp_all +decide [ Nat.mul_succ, pow_succ', Complex.sin_add, Complex.cos_add, iteratedDeriv_succ' ]

/-
Chain rule for iterated derivatives of `z ↦ sin (a z)`.
-/
lemma hasDerivAt_iteratedDeriv_sin_comp (n : ℕ) (a z : ℂ) :
    HasDerivAt (fun z => iteratedDeriv n Complex.sin (a * z))
      (a * iteratedDeriv (n + 1) Complex.sin (a * z)) z := by
  rw [ iteratedDeriv_succ ];
  convert HasDerivAt.comp z ( Complex.differentiable_iteratedDeriv_sin n |> Differentiable.differentiableAt |> DifferentiableAt.hasDerivAt ) ( hasDerivAt_id z |> HasDerivAt.const_mul a ) using 1 ; ring;
  rfl

/-
The summands of the `n`-th derivative series are summable, for every `n` and `z`.
-/
lemma summable_Gterm (A : ℕ → ℂ) (hA : Summable fun i => ‖A i‖) (n : ℕ) (z : ℂ) :
    Summable fun i => (A i) ^ n * iteratedDeriv n Complex.sin (A i * z) := by
  rcases n with ( _ | n ) <;> simp_all +decide [ iteratedDeriv_succ ];
  · convert summable_sin_terms A hA z using 1;
  · -- Let's choose any $M$ such that $|A_i| \leq M$ for all $i$.
    obtain ⟨M, hM⟩ : ∃ M, ∀ i, ‖A i‖ ≤ M := by
      exact ⟨ _, fun i => Summable.le_tsum hA i <| fun _ _ => norm_nonneg _ ⟩;
    -- Using the bound on the norm of the iterated derivative, we get:
    have h_bound : ∀ i, ‖A i ^ (n + 1) * deriv (iteratedDeriv n Complex.sin) (A i * z)‖ ≤ ‖A i‖ * (M ^ n * Real.exp (M * ‖z‖)) := by
      intro i
      have h_bound : ‖deriv (iteratedDeriv n Complex.sin) (A i * z)‖ ≤ Real.exp (M * ‖z‖) := by
        have h_bound : ‖deriv (iteratedDeriv n Complex.sin) (A i * z)‖ ≤ Real.exp (‖A i * z‖) := by
          convert norm_iteratedDeriv_sin_le ( n + 1 ) ( A i * z ) using 1 ; norm_num [ iteratedDeriv_succ ];
        exact h_bound.trans ( Real.exp_le_exp.mpr ( by simpa using mul_le_mul_of_nonneg_right ( hM i ) ( norm_nonneg z ) ) );
      simp_all +decide [ pow_succ', mul_assoc, mul_left_comm ];
      nlinarith [ show 0 ≤ ‖A i‖ * ‖A i‖ ^ n by positivity, show ‖A i‖ ^ n ≤ M ^ n by exact pow_le_pow_left₀ ( norm_nonneg _ ) ( hM i ) _, show 0 ≤ ‖A i‖ * Real.exp ( M * ‖z‖ ) by positivity ];
    exact Summable.of_norm <| Summable.of_nonneg_of_le ( fun i => norm_nonneg _ ) h_bound <| hA.mul_right _

/-
**Termwise iterated differentiation.** The `n`-th derivative of `f(z) = ∑ sin (A i z)` is the
sum of the `n`-th derivatives of the summands.
-/
lemma iteratedDeriv_fSum (A : ℕ → ℂ) (hA : Summable fun i => ‖A i‖) (n : ℕ) (z : ℂ) :
    iteratedDeriv n (fSum A) z
      = ∑' i, (A i) ^ n * iteratedDeriv n Complex.sin (A i * z) := by
  rw [ iteratedDeriv_eq_iterate ];
  revert z;
  induction' n with n ih <;> simp_all +decide [ Function.iterate_succ_apply' ];
  · -- By definition of `fSum`, we know that `fSum A z = ∑' i, Complex.sin (A i * z)`.
    simp [fSum];
  · have h_apply_hasDerivAt_tsum_of_isPreconnected : ∀ z : ℂ, deriv (fun w => ∑' i, (A i) ^ n * iteratedDeriv n Complex.sin (A i * w)) z = ∑' i, (A i) ^ (n + 1) * iteratedDeriv (n + 1) Complex.sin (A i * z) := by
      intro z;
      -- Apply the hypothesis `h_apply_hasDerivAt_tsum_of_isPreconnected` to the open ball `t = Metric.ball (0:ℂ) R`, `R = ‖z‖ + 1`.
      obtain ⟨M, hM⟩ : ∃ M, ∀ i, ‖A i‖ ≤ M := by
        exact ⟨ _, fun i => Summable.le_tsum hA i fun _ _ => norm_nonneg _ ⟩;
      have := @hasDerivAt_tsum_of_isPreconnected;
      specialize @this ℕ ℂ ℂ _ _ _ _ ( fun i => ‖A i‖ ^ ( n + 1 ) * Real.exp ( M * ( ‖z‖ + 1 ) ) ) _ ( fun i w => A i ^ n * iteratedDeriv n Complex.sin ( A i * w ) ) ( fun i w => A i ^ ( n + 1 ) * iteratedDeriv ( n + 1 ) Complex.sin ( A i * w ) ) ( Metric.ball 0 ( ‖z‖ + 1 ) ) 0 z;
      refine' HasDerivAt.deriv ( this _ _ _ _ _ _ _ _ );
      any_goals norm_num;
      any_goals positivity;
      · refine' Summable.mul_right _ _;
        refine' .of_nonneg_of_le ( fun i => pow_nonneg ( norm_nonneg _ ) _ ) ( fun i => _ ) ( hA.mul_left ( M ^ n ) );
        rw [ pow_succ ] ; exact mul_le_mul_of_nonneg_right ( pow_le_pow_left₀ ( norm_nonneg _ ) ( hM i ) _ ) ( norm_nonneg _ );
      · exact convex_ball _ _ |> Convex.isPreconnected;
      · intro i w hw; convert HasDerivAt.const_mul ( A i ^ n ) ( hasDerivAt_iteratedDeriv_sin_comp n ( A i ) w ) using 1; ring;
        rw [ add_comm, iteratedDeriv_succ' ] ; norm_num;
      · intro i y hy;
        gcongr;
        refine' le_trans _ ( Real.exp_le_exp.mpr _ );
        convert norm_iteratedDeriv_sin_le ( n + 1 ) ( A i * y ) using 1;
        · rw [ iteratedDeriv_succ' ];
          rw [ show deriv sin = cos from funext fun _ => by simp +decide ];
        · simpa only [ norm_mul ] using mul_le_mul ( hM i ) hy.le ( by positivity ) ( by linarith [ norm_nonneg ( A i ), hM i ] );
      · convert summable_Gterm A hA n 0 using 1;
        norm_num;
    convert h_apply_hasDerivAt_tsum_of_isPreconnected using 3;
    · exact funext ih;
    · norm_num [ iteratedDeriv_succ' ]

/-
Iterated derivative of a single scaled sine `z ↦ sin (a z)`.
-/
lemma iteratedDeriv_sin_comp (n : ℕ) (a z : ℂ) :
    iteratedDeriv n (fun z => Complex.sin (a * z)) z
      = a ^ n * iteratedDeriv n Complex.sin (a * z) := by
  -- We proceed by induction on $n$.
  induction' n with n ih generalizing z;
  · norm_num;
  · convert HasDerivAt.deriv ( HasDerivAt.const_mul ( a ^ n ) ( hasDerivAt_iteratedDeriv_sin_comp n a z ) ) using 1 ; ring!;
    · rw [ add_comm, iteratedDeriv_succ ] ; congr ; ext ; aesop;
    · grind

/-
**Moment equality.** If `f(z) = ∑ sin (A i z)` collapses to the finite sine sum
`∑ j, c j * sin (B j z)`, then all odd "power sums" agree:
`∑ i, A i ^ (2m+1) = ∑ j, c j * B j ^ (2m+1)`.
-/
lemma moment_eq (A : ℕ → ℂ) (hA : Summable fun i => ‖A i‖)
    {N : ℕ} {c B : Fin N → ℂ}
    (h : ∀ z, fSum A z = ∑ j, c j * Complex.sin (B j * z)) (m : ℕ) :
    ∑' i, (A i) ^ (2 * m + 1) = ∑ j, c j * (B j) ^ (2 * m + 1) := by
  -- Apply the chain rule for iterated derivatives to each term in the sum.
  have h_chain : ∀ j, iteratedDeriv (2 * m + 1) (fun z => c j * Complex.sin (B j * z)) 0 = c j * (B j) ^ (2 * m + 1) * iteratedDeriv (2 * m + 1) Complex.sin (B j * 0) := by
    intro j
    have h_chain : iteratedDeriv (2 * m + 1) (fun z => c j * Complex.sin (B j * z)) 0 = c j * iteratedDeriv (2 * m + 1) (fun z => Complex.sin (B j * z)) 0 := by
      rw [ iteratedDeriv_const_mul ];
      exact Complex.contDiff_sin.contDiffAt.comp _ ( contDiffAt_const.mul contDiffAt_id );
    rw [ h_chain, mul_assoc, iteratedDeriv_sin_comp ];
  convert congr_arg ( fun x : ℂ => x / ( -1 ) ^ m ) ( show ( ∑' i : ℕ, A i ^ ( 2 * m + 1 ) * ( -1 ) ^ m ) = ∑ j : Fin N, c j * B j ^ ( 2 * m + 1 ) * ( -1 ) ^ m from ?_ ) using 1;
  · rw [ tsum_mul_right, mul_div_cancel_right₀ _ ( by norm_num ) ];
  · rw [ Finset.sum_div _ _ _, Finset.sum_congr rfl fun _ _ => mul_div_cancel_right₀ _ ( pow_ne_zero _ ( by norm_num ) ) ];
  · convert congr_arg ( fun x : ℂ => x ) ( show ( ∑' i : ℕ, A i ^ ( 2 * m + 1 ) * iteratedDeriv ( 2 * m + 1 ) Complex.sin ( A i * 0 ) ) = ∑ j : Fin N, c j * B j ^ ( 2 * m + 1 ) * iteratedDeriv ( 2 * m + 1 ) Complex.sin ( B j * 0 ) from ?_ ) using 1;
    · norm_num [ iteratedDeriv_sin_zero ];
    · simp +decide [ iteratedDeriv_sin_zero ];
    · convert congr_arg ( fun x : ℂ => x ) ( show ( iteratedDeriv ( 2 * m + 1 ) ( fSum A ) 0 ) = iteratedDeriv ( 2 * m + 1 ) ( fun z => ∑ j, c j * Complex.sin ( B j * z ) ) 0 from ?_ ) using 1;
      · rw [ iteratedDeriv_fSum A hA ];
      · rw [ ← funext h_chain, ← iteratedDeriv_fun_sum ];
        fun_prop;
      · rw [ show fSum A = _ from funext h ]

end Moments