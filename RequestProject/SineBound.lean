import Mathlib

open scoped BigOperators
open scoped Classical
open Complex Filter Topology Metric

set_option maxHeartbeats 4000000
set_option relaxedAutoImplicit false
set_option autoImplicit false

/-- The infinite sum of sines defining the entire function `f`. -/
noncomputable def fSum (A : ℕ → ℂ) (z : ℂ) : ℂ := ∑' i, Complex.sin (A i * z)

/-
Norm bound on the complex sine: `‖sin w‖ ≤ ‖w‖ * exp ‖w‖`.
-/
lemma norm_sin_le (w : ℂ) : ‖Complex.sin w‖ ≤ ‖w‖ * Real.exp ‖w‖ := by
  -- Setting $r = ‖w‖$, we have $‖sin w‖ ≤ ∑' n, ‖w‖^(2n+1) / (2n+1)! = Real.sinh ‖w‖$.
  have h_sinh : ‖sin w‖ ≤ Real.sinh ‖w‖ := by
    rw [ Complex.sin_eq_tsum ];
    have h_sinh : ‖∑' n : ℕ, (-1) ^ n * w ^ (2 * n + 1) / (2 * n + 1).factorial‖ ≤ ∑' n : ℕ, ‖w‖ ^ (2 * n + 1) / (2 * n + 1).factorial := by
      convert norm_tsum_le_tsum_norm _ <;> norm_num;
      exact Real.summable_pow_div_factorial _ |> Summable.comp_injective <| by aesop_cat;
    convert h_sinh using 1;
    exact Real.sinh_eq_tsum ‖w‖;
  refine le_trans h_sinh ?_;
  rw [ Real.sinh_eq ];
  nlinarith [ Real.exp_pos ‖w‖, Real.exp_neg ‖w‖, mul_inv_cancel₀ ( ne_of_gt ( Real.exp_pos ‖w‖ ) ), Real.add_one_le_exp ‖w‖, Real.add_one_le_exp ( -‖w‖ ), norm_nonneg w ]

/-
Norm bound on the complex cosine: `‖cos w‖ ≤ exp ‖w‖`.
-/
lemma norm_cos_le (w : ℂ) : ‖Complex.cos w‖ ≤ Real.exp ‖w‖ := by
  -- By definition of cosine, we have $\cos(z) = \frac{e^{iz} + e^{-iz}}{2}$.
  rw [Complex.cos];
  norm_num [ Complex.norm_exp ];
  exact le_trans ( div_le_div_of_nonneg_right ( norm_add_le _ _ ) zero_le_two ) ( by norm_num [ Complex.norm_exp ] ; linarith [ Real.exp_le_exp.mpr ( show ‖w‖ ≥ -w.im by linarith [ abs_le.mp ( Complex.abs_im_le_norm w ) ] ), Real.exp_le_exp.mpr ( show ‖w‖ ≥ w.im by linarith [ abs_le.mp ( Complex.abs_im_le_norm w ) ] ) ] )

/-
For each `z`, the series defining `f` is summable.
-/
lemma summable_sin_terms (A : ℕ → ℂ) (hA : Summable fun i => ‖A i‖) (z : ℂ) :
    Summable fun i => Complex.sin (A i * z) := by
  -- Since ‖A i‖ is summable, there exists an M such that ‖A i‖ ≤ M for all i.
  obtain ⟨M, hM⟩ : ∃ M, ∀ i, ‖A i‖ ≤ M := by
    exact ⟨ _, fun i => Summable.le_tsum hA i fun _ _ => norm_nonneg _ ⟩;
  -- By the bound on the norm of the sine function, we have ‖sin (A i * z)‖ ≤ ‖A i‖ * ‖z‖ * Real.exp (‖A i‖ * ‖z‖).
  have h_sin_bound : ∀ i, ‖Complex.sin (A i * z)‖ ≤ ‖A i‖ * ‖z‖ * Real.exp (M * ‖z‖) := by
    intro i
    have := norm_sin_le (A i * z)
    simp at this;
    exact this.trans ( mul_le_mul_of_nonneg_left ( Real.exp_le_exp.mpr ( mul_le_mul_of_nonneg_right ( hM i ) ( norm_nonneg _ ) ) ) ( by positivity ) );
  exact .of_norm <| Summable.of_nonneg_of_le ( fun i => norm_nonneg _ ) ( fun i => h_sin_bound i ) <| Summable.mul_right _ <| hA.mul_right _

/-
**Part 1 (Entirety).** If `∑ ‖A i‖ < ∞`, then `f(z) = ∑ sin (A i * z)` is entire
(differentiable on all of `ℂ`).
-/
theorem fSum_differentiable (A : ℕ → ℂ) (hA : Summable fun i => ‖A i‖) :
    Differentiable ℂ (fSum A) := by
  intro z₀;
  -- Let $R = \|z₀\| + 1$ and work on the open ball $t = \text{Metric.ball } 0 R$, which is open and preconnected (convex).
  set R := ‖z₀‖ + 1 with hR
  set t := Metric.ball (0 : ℂ) R with ht;
  -- Choose $M$ with $\|A i\| \leq M$ for all $i$ (terms of a summable series are bounded).
  obtain ⟨M, hM⟩ : ∃ M, ∀ i, ‖A i‖ ≤ M := by
    exact ⟨ _, fun i => Summable.le_tsum hA i <| fun _ _ => norm_nonneg _ ⟩;
  -- Apply `hasDerivAt_tsum_of_isPreconnected` with:
  -- - `g i z = Complex.sin (A i * z)`, whose derivative is `g' i z = A i * Complex.cos (A i * z)` (chain rule: `HasDerivAt (fun z => Complex.sin (A i * z)) (Complex.cos (A i * z) * A i) z`; rearrange).
  have h_deriv : ∀ i, ∀ z ∈ t, HasDerivAt (fun z => Complex.sin (A i * z)) (A i * Complex.cos (A i * z)) z := by
    exact fun i z hz => by simpa [ mul_comm ] using HasDerivAt.comp z ( Complex.hasDerivAt_sin _ ) ( HasDerivAt.const_mul ( A i ) ( hasDerivAt_id z ) ) ;
  -- - bound `u i = ‖A i‖ * Real.exp (M * R)`, which is summable (`hA.mul_right _`). Indeed for `z ∈ ball 0 R`, `‖A i * Complex.cos (A i * z)‖ = ‖A i‖ * ‖Complex.cos (A i * z)‖ ≤ ‖A i‖ * Real.exp ‖A i * z‖ ≤ ‖A i‖ * Real.exp (M * R)` using `norm_cos_le` and `‖A i * z‖ = ‖A i‖ * ‖z‖ ≤ M * R`.
  have h_bound : ∀ i, ∀ z ∈ t, ‖A i * Complex.cos (A i * z)‖ ≤ ‖A i‖ * Real.exp (M * R) := by
    intros i z hz
    have h_cos_bound : ‖Complex.cos (A i * z)‖ ≤ Real.exp (‖A i * z‖) := by
      grind +suggestions;
    simp_all +decide;
    exact mul_le_mul_of_nonneg_left ( h_cos_bound.trans ( Real.exp_le_exp.mpr ( by nlinarith [ hM i, norm_nonneg ( A i ), norm_nonneg z ] ) ) ) ( norm_nonneg _ );
  have := @hasDerivAt_tsum_of_isPreconnected;
  specialize @this ℕ ℂ ℂ _ _ _ _ ( fun i => ‖A i‖ * Real.exp ( M * R ) ) _ ( fun i z => Complex.sin ( A i * z ) ) ( fun i z => A i * Complex.cos ( A i * z ) ) t 0 z₀;
  simp +zetaDelta at *;
  exact this ( hA.mul_right _ ) ( convex_ball _ _ |> Convex.isPreconnected ) h_deriv h_bound ( by positivity ) |> HasDerivAt.differentiableAt