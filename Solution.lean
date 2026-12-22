module

public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Analytic.OfScalars

@[expose] public section

/-!
# Cumulants of the centered unit uniform law

The measure is Lebesgue measure restricted to (−1/2,1/2].
The proof uses derivatives of the log moment generating function.
The parity theorems cover every positive integer order.
Lean proof developed with OpenAI ChatGPT and Codex. The mathematical identities are classical.
-/
noncomputable section
namespace UniformCumulants
open Real
/-- Real inverse-power sum over the positive integers. Used only for m ≥ 1. -/
def zEven (m : ℕ) : ℝ := ∑' n : ℕ, 1 / ((n:ℝ)+1)^(2*m)
end UniformCumulants
end

section UniformLaw

/-! # The centered uniform distribution and its cumulants
Use Lebesgue measure on a unit interval, with the null left endpoint omitted.
The cumulants are derivatives of the log moment generating function at zero. -/

namespace UniformCumulants
open Real MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section

/-- Lebesgue measure restricted to the half-open interval (−1/2, 1/2]. -/
def uniformMeasure : Measure ℝ := volume.restrict (Ioc (-(1/2:ℝ)) (1/2))
/-- Log moment generating function of the identity under the restricted measure. -/
def K := cgf (fun u : ℝ => u) uniformMeasure
/-- The jth derivative of the log moment generating function at zero. Orders start at one. -/
def cumulant (j : ℕ) := iteratedDeriv j K 0

def evenCoeff (m : ℕ) : ℝ := (bernoulli (2*m) : ℝ) / (2*(m:ℝ))
def evenTerm (m : ℕ) (t : ℝ) : ℝ :=
  (2*(m:ℝ)) * evenCoeff m * t^(2*m) / ((2*m).factorial : ℝ)

/-- The interval has length one, so the restricted measure has total mass one. -/
theorem uniform_probability : uniformMeasure Set.univ = 1 := by
  simp [uniformMeasure, Real.volume_Ioc]
  norm_num

/-- The log moment generating function is real analytic at every real argument. -/
theorem analytic_K (t : ℝ) : AnalyticAt ℝ K t := by
  apply analyticAt_cgf
  rw [mem_interior_iff_mem_nhds]
  apply Filter.Eventually.of_forall
  intro s
  exact (show Continuous (fun u : ℝ => exp (s*u)) by fun_prop).integrableOn_Ioc

/-- The integral of exp(tu) over the unit interval, evaluated for nonzero t. -/
theorem uniform_mgf (t : ℝ) (ht : t ≠ 0) :
    mgf (fun u : ℝ => u) uniformMeasure t = exp (-(t/2)) * (exp t - 1) / t := by
  unfold mgf uniformMeasure
  rw [← intervalIntegral.integral_of_le (by norm_num : -(1/2:ℝ) ≤ 1/2),
    intervalIntegral.integral_comp_mul_left Real.exp ht, integral_exp, smul_eq_mul]
  rw [mul_sub (exp (-(t/2))), ← exp_add, show -(t/2)+t = t*(1/2) by ring, show t*(-(1/2)) = -(t/2) by ring]
  ring

/-- An expression for t K′(t) away from zero, suitable for a coefficient comparison. -/
theorem scaled_deriv_cgf (t : ℝ) (ht : t ≠ 0) :
    t * deriv K t = t/2 * ((exp t+1)/(exp t-1)) - 1 := by
  let G (s : ℝ) := exp (-(s/2)) * (exp s - 1) / s
  have hn : exp t - 1 ≠ 0 := sub_ne_zero.mpr (mt (exp_eq_one_iff _).mp ht)
  have hnG : G t ≠ 0 := div_ne_zero (mul_ne_zero (exp_pos _).ne' hn) ht
  have hd := (((((hasDerivAt_id' t).div_const 2).neg.exp).mul
    ((hasDerivAt_id' t).exp.sub_const 1)).div (hasDerivAt_id' t) ht).log hnG
  have he : K =ᶠ[𝓝 t] (fun s => log (G s)) := by
    filter_upwards [eventually_ne_nhds ht] with s hs
    exact congrArg Real.log (uniform_mgf s hs)
  rw [(hd.congr_of_eventuallyEq he).deriv]
  simp only [Pi.neg_apply, Pi.mul_apply, Pi.div_apply]
  field_simp [Real.exp_ne_zero]
  ring

/-- Coefficients of tK′ obtained directly from the Taylor expansion of K′. -/
def fromCGF : ℕ → ℝ
  | 0 => 0
  | n+1 => cumulant (n+1) / (n.factorial:ℝ)

/-- The proposed even cumulant sequence, with its zero constant term. -/
def fromBern (n : ℕ) : ℝ :=
  if Even n then (n:ℝ) * evenCoeff (n/2) / (n.factorial:ℝ) else 0

theorem series_cgf : HasFPowerSeriesAt (fun t => t * deriv K t)
    (FormalMultilinearSeries.ofScalars ℝ fromCGF) 0 := by
  have h := hasFPowerSeriesAt_iff.mp (analytic_K 0).deriv.hasFPowerSeriesAt
  refine hasFPowerSeriesAt_iff.mpr ?_
  filter_upwards [h] with t ht
  simp only [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, zero_add] at ht ⊢
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, fromCGF, mul_zero, sub_zero]
  refine (ht.mul_left t).congr_fun fun n => ?_
  simp only [cumulant, iteratedDeriv_succ', pow_succ]
  ring

theorem series_bern (hs : ∀ t : ℝ, |t| < 2*π →
    HasSum (fun k : ℕ => evenTerm (k+1) t) (t * deriv K t)) :
    HasFPowerSeriesAt (fun t => t * deriv K t)
      (FormalMultilinearSeries.ofScalars ℝ fromBern) 0 := by
  refine hasFPowerSeriesAt_iff.mpr ?_
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) (show 0 < 2*π by positivity)] with t ht
  simp only [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  simp only [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, zero_add]
  let F (n : ℕ) := t^n * fromBern n
  have he : HasSum (fun k => F (2*k)) (t * deriv K t) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, F, fromBern, Nat.cast_zero, mul_zero, zero_mul,
      zero_div, ite_self, sub_zero]
    refine (hs t ht).congr_fun fun n => ?_
    rw [ite_eq_left (even_two_mul _), Nat.mul_div_cancel_left _ (by decide : 0 < 2), evenTerm]
    push_cast
    ring
  have ho : HasSum (fun k => F (2*k+1)) 0 := by
    refine hasSum_zero.congr_fun fun k => ?_
    simp [F, fromBern]
  simpa only [add_zero] using HasSum.even_add_odd (f := F) he ho

theorem cumulants_of_series (hs : ∀ t : ℝ, |t| < 2*π →
    HasSum (fun k : ℕ => evenTerm (k+1) t) (t * deriv K t)) (m : ℕ) (hm : 0 < m) :
    cumulant (2*m) = evenCoeff m := by
  have h := FormalMultilinearSeries.ofScalars_series_injective ℝ ℝ
    (series_cgf.eq_formalMultilinearSeries (series_bern hs))
  have he := congrFun h (2*m)
  simp only [fromBern, ite_eq_left (even_two_mul m), Nat.mul_div_cancel_left m
    (by decide : 0 < 2)] at he
  obtain ⟨k,hk⟩ : ∃ k, 2*m = k+1 := ⟨2*m-1, by omega⟩
  rw [hk, fromCGF, Nat.factorial_succ] at he
  push_cast at he
  rw [hk]
  have hkf : (k.factorial:ℝ) ≠ 0 := by positivity
  field_simp at he
  linarith

end
end UniformCumulants

end UniformLaw

section GeneratingFunction

/-!
# Evaluation of the full even cumulant series

Convergence enters through the given HasSum hypothesis. The Cauchy product
with the exponential series is justified by absolute summability over ℝ.
-/

noncomputable section
namespace UniformCumulants
open Real Nat

private def psWeight (P : PowerSeries ℝ) (t : ℝ) (n : ℕ) :=
  PowerSeries.coeff n P * t^n

private theorem psWeight_product (A B : PowerSeries ℝ) (t a b : ℝ)
    (ha : HasSum (psWeight A t) a) (hb : HasSum (psWeight B t) b) :
    a * b = ∑' n, psWeight (A * B) t n := by
  rw [← ha.tsum_eq, ← hb.tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha.summable.norm hb.summable.norm]
  apply tsum_congr
  intro n
  unfold psWeight
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro p hp
  have he : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
  rw [← he, pow_add]
  ring

private theorem psWeight_exp_sub_one (t : ℝ) :
    HasSum (psWeight (PowerSeries.exp ℝ - 1) t) (exp t - 1) := by
  rw [Real.exp_eq_exp_ℝ]
  refine ((NormedSpace.expSeries_div_hasSum_exp t).sub (hasSum_ite_eq 0 (1:ℝ))).congr_fun ?_
  intro n
  simp only [psWeight, map_sub, PowerSeries.coeff_exp, PowerSeries.coeff_one]
  by_cases hn : n = 0
  · simp [hn]
  · simp [hn, div_eq_mul_inv, mul_comm]

private theorem psWeight_bernoulli (t L : ℝ)
    (hs : HasSum (fun k : ℕ => evenTerm (k+1) t) L) :
    HasSum (psWeight (bernoulliPowerSeries ℝ) t) (1 + L + -t / 2) := by
  have he : HasSum (fun k : ℕ => psWeight (bernoulliPowerSeries ℝ) t (2*k)) (1 + L) := by
    have hh : HasSum (fun k : ℕ => psWeight (bernoulliPowerSeries ℝ) t (2*(k+1))) L := by
      refine hs.congr_fun ?_
      intro k
      simp only [psWeight, bernoulliPowerSeries, PowerSeries.coeff_mk, evenTerm, evenCoeff]
      rw [mul_div_cancel₀ _ (by positivity : 2 * ((k + 1 : ℕ) : ℝ) ≠ 0)]
      simp [div_mul_eq_mul_div]
    simpa [psWeight, bernoulliPowerSeries] using
      (HasSum.zero_add (f := fun k : ℕ => psWeight (bernoulliPowerSeries ℝ) t (2*k)) hh)
  have ho : HasSum (fun k : ℕ => psWeight (bernoulliPowerSeries ℝ) t (2*k+1)) (-t / 2) := by
    apply (hasSum_ite_eq 0 (-t/2)).congr_fun
    intro k
    by_cases hk : k = 0
    · simp [hk, psWeight, bernoulliPowerSeries]
      ring
    · have hodd : Odd (2*k+1) := ⟨k, rfl⟩
      have hb : bernoulli (2*k+1) = 0 := by
        exact bernoulli_eq_zero_of_odd hodd (by omega)
      simp [psWeight, bernoulliPowerSeries, hk, hb]
  exact HasSum.even_add_odd he ho

/-- All positive even orders of the centered uniform cumulant series
determine its logarithmic derivative, multiplied by t. -/
theorem bernoulli_eval (t L : ℝ) (ht : t ≠ 0)
    (hs : HasSum (fun k : ℕ => evenTerm (k+1) t) L) :
    L = t/2 * ((exp t+1)/(exp t-1)) - 1 := by
  have hh := psWeight_product _ _ _ _ _ (psWeight_bernoulli t L hs) (psWeight_exp_sub_one t)
  rw [bernoulliPowerSeries_mul_exp_sub_one] at hh
  have hx : HasSum (psWeight PowerSeries.X t) t := by
    apply (hasSum_ite_eq 1 t).congr_fun
    intro n
    by_cases hn : n = 1 <;> simp [psWeight, PowerSeries.coeff_X, hn]
  rw [hx.tsum_eq] at hh
  have ht' : exp t - 1 ≠ 0 := sub_ne_zero.mpr (fun h => ht (Real.exp_injective
    (h.trans Real.exp_zero.symm)))
  field_simp
  linarith

end UniformCumulants
end

end GeneratingFunction

section Convergence

/-! ## Convergence of the Bernoulli expansion

Mathlib evaluates the even inverse-power sums. A product of summable
bounds then controls the double series on the open interval |t| < 2π.
-/

namespace UniformCumulants
open Real MeasureTheory Set

theorem zEven_eq (m : ℕ) (hm : 0 < m) :
    zEven m = (-1:ℝ)^(m+1) * 2^(2*m-1) * π^(2*m) * (2*(m:ℝ)*evenCoeff m) /
      ((2*m).factorial : ℝ) := by
  have he := (hasSum_nat_add_iff' 1).mpr (hasSum_zeta_nat hm.ne')
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hu : 2*(m:ℝ)*evenCoeff m = (bernoulli (2*m) : ℝ) := by
    unfold evenCoeff
    field_simp
  rw [hu]
  simpa [zEven, hm.ne'] using he.tsum_eq

private theorem scaled_coeff (x : ℝ) (k : ℕ) :
    (2*x^2*(-x^2)^k)*zEven (k+1) = evenTerm (k+1) (2*π*x) := by
  have h2 : (2:ℝ)^(2*(k+1)-1) = (2:ℝ)^(2*(k+1)) / 2 := by
    rw [eq_div_iff two_ne_zero, ← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [zEven_eq _ (by omega), h2, evenTerm, ← neg_one_mul (x^2), mul_pow (-1)]
  simp only [mul_pow, pow_add, pow_mul]
  ring_nf
  rw [pow_mul (-1:ℝ), ← pow_mul' (-1:ℝ)]
  norm_num

private theorem abs_lt_one_sq_lt_one {x : ℝ} (hx : |x| < 1) : x^2 < 1 := by
  nlinarith [sq_abs x, abs_nonneg x]

/-- Absolute convergence on the open unit interval after scaling by 2π. -/
theorem summable_scaled (x : ℝ) (hx : |x| < 1) :
    Summable (fun k : ℕ => evenTerm (k+1) (2*π*x)) := by
  let f (k n : ℕ) := (2*x^2*(-x^2)^k)*(1 / ((n:ℝ)+1)^(2*(k+1)))
  have hg : Summable (fun k : ℕ => 2*x^2*(x^2)^k) :=
    (hasSum_geometric_of_lt_one (sq_nonneg _) (abs_lt_one_sq_lt_one hx)).summable.mul_left _
  have hn : Summable (fun n : ℕ => 1 / ((n:ℝ)+1)^2) := by
    simpa using (summable_nat_add_iff 1).mpr hasSum_zeta_two.summable
  have hp : Summable (Function.uncurry f) := by
    apply (hg.mul_of_nonneg hn (fun _ => by dsimp; positivity)
      (fun _ => by dsimp; positivity)).of_norm_bounded
    rintro ⟨k, n⟩
    simp only [Function.uncurry, f, norm_mul, norm_pow, norm_neg, Real.norm_of_nonneg
      (show (0:ℝ) ≤ 2 by norm_num), Real.norm_eq_abs, sq_abs,
      abs_of_nonneg (show 0 ≤ 1 / ((n:ℝ)+1)^(2*(k+1)) by positivity)]
    gcongr
    · linarith [Nat.cast_nonneg (α := ℝ) n]
    · omega
  have hrow : (fun k : ℕ => evenTerm (k+1) (2*π*x)) = fun k => ∑' n, f k n := by
    funext k
    unfold f
    rw [tsum_mul_left]
    exact (scaled_coeff x k).symm
  rw [hrow]
  exact hp.prod

end UniformCumulants

end Convergence
section MainResults

noncomputable section
namespace UniformCumulants
open Real MeasureTheory Set

/-- Only convergence is needed from the inverse-power sums here.
The value of the series follows from the Bernoulli generating function. -/
theorem bern_series (t : ℝ) (ht : |t| < 2*π) :
    HasSum (fun k : ℕ => evenTerm (k+1) t) (t * deriv K t) := by
  by_cases h : t = 0
  · subst t
    simp [evenTerm, hasSum_zero]
  have hs := (summable_scaled (t/(2*π)) (by
    rw [abs_div, abs_of_pos (show 0<2*π by positivity), div_lt_one (by positivity)]
    exact ht))
  rw [mul_div_cancel₀ _ (show 2*π ≠0 by positivity)] at hs
  rw [scaled_deriv_cgf t h, ← bernoulli_eval t _ h hs.hasSum]
  exact hs.hasSum

/-- Cumulants of positive even order are Bernoulli numbers divided by the order. -/
theorem cumulant_even (m : ℕ) (hm : 0 < m) :
    cumulant (2*m) = (bernoulli (2*m) : ℝ) / (2*(m:ℝ)) :=
  cumulants_of_series bern_series m hm

/-- All odd cumulants vanish, including the mean. -/
theorem cumulant_odd (m : ℕ) : cumulant (2*m+1) = 0 := by
  have h := FormalMultilinearSeries.ofScalars_series_injective ℝ ℝ
    (series_cgf.eq_formalMultilinearSeries (series_bern bern_series))
  have he := congrFun h (2*m+1)
  have hn : ¬ Even (2*m+1) := by simp
  simp only [fromCGF, fromBern, ite_eq_right hn] at he
  exact (div_eq_zero_iff.mp he).resolve_right (by positivity)

/-- The absolutely convergent inverse-power form for positive even orders. -/
theorem cumulant_even_zeta (m : ℕ) (hm : 0 < m) :
    cumulant (2*m) =
      (-1:ℝ)^(m+1) * ((2*m).factorial : ℝ) / ((m:ℝ)*(2*π)^(2*m)) * zEven m := by
  have h2 : (2:ℝ)^(2*m-1) = (2:ℝ)^(2*m) / 2 := by
    rw [eq_div_iff two_ne_zero, ← pow_succ, Nat.sub_add_cancel (by omega)]
  have hm' : (m:ℝ) ≠ 0 := by positivity
  rw [cumulant_even _ hm, zEven_eq _ hm, h2, mul_pow (2:ℝ) π]
  change evenCoeff m = _
  field_simp
  ring_nf
  simp

/-- No cumulant of positive even order vanishes. -/
theorem cumulant_even_ne_zero (m : ℕ) (hm : 0 < m) : cumulant (2*m) ≠ 0 := by
  have hs := (hasSum_nat_add_iff' 1).mpr (hasSum_zeta_nat hm.ne')
  have hz : 0 < zEven m := by
    unfold zEven
    have hsum : Summable (fun n : ℕ => 1 / ((n:ℝ)+1)^(2*m)) := by
      simpa using hs.summable
    exact hsum.tsum_pos (fun _ => by positivity) 0 (by positivity)
  rw [cumulant_even_zeta m hm]
  exact mul_ne_zero (div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity))
    (by positivity)) hz.ne'

/-- Equivalent nonvanishing statement for the successor of an odd order. -/
theorem cumulant_succ_ne_zero (k : ℕ) (hk : Odd k) : cumulant (k+1) ≠ 0 := by
  obtain ⟨m, rfl⟩ := hk
  rw [show 2*m+1+1 = 2*(m+1) by omega]
  exact cumulant_even_ne_zero _ (by omega)

/-- Logarithmic derivative of the moment generating function away from zero. -/
theorem deriv_cgf (t : ℝ) (ht : t ≠ 0) :
    deriv K t = 1/(exp t - 1) - 1/t + 1/2 := by
  have hn : exp t - 1 ≠ 0 := sub_ne_zero.mpr (mt (exp_eq_one_iff _).mp ht)
  apply mul_left_cancel₀ ht
  rw [scaled_deriv_cgf t ht]
  field_simp
  ring

end UniformCumulants
end
end MainResults
