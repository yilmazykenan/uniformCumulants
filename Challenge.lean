module

public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

@[expose] public section

/-!
# Cumulants of the centered uniform distribution

For the identity random variable on a unit interval, the two even-order
formulas express every positive even cumulant in terms of Bernoulli numbers
and an absolutely convergent real series. The remaining orders are odd.
All derivatives below are ordinary real derivatives.
-/

noncomputable section
namespace UniformCumulants
open Real MeasureTheory ProbabilityTheory Set

/-- Real inverse-power sum over the positive integers. Used only for m ≥ 1. -/
def zEven (m : ℕ) : ℝ := ∑' n : ℕ, 1 / ((n:ℝ)+1)^(2*m)

/-- Lebesgue measure restricted to the half-open interval (−1/2, 1/2]. -/
def uniformMeasure : Measure ℝ := volume.restrict (Ioc (-(1/2:ℝ)) (1/2))

/-- Log moment generating function of the identity under the restricted measure. -/
def K := cgf (fun u : ℝ => u) uniformMeasure

/-- The jth derivative of the log moment generating function at zero. Orders start at one. -/
def cumulant (j : ℕ) := iteratedDeriv j K 0

/-- The interval has length one, so the restricted measure has total mass one. -/
theorem uniform_probability : uniformMeasure Set.univ = 1 := by
  sorry

/-- The log moment generating function is real analytic at every real argument. -/
theorem analytic_K (t : ℝ) : AnalyticAt ℝ K t := by
  sorry

/-- The integral of exp(tu) over the unit interval, evaluated for nonzero t. -/
theorem uniform_mgf (t : ℝ) (ht : t ≠ 0) :
    mgf (fun u : ℝ => u) uniformMeasure t = exp (-(t/2)) * (exp t - 1) / t := by
  sorry

/-- An expression for t K′(t) away from zero, suitable for a coefficient comparison. -/
theorem scaled_deriv_cgf (t : ℝ) (ht : t ≠ 0) :
    t * deriv K t = t/2 * ((exp t+1)/(exp t-1)) - 1 := by
  sorry

/-- The logarithmic derivative of the moment generating function away from zero. -/
theorem deriv_cgf (t : ℝ) (ht : t ≠ 0) :
    deriv K t = 1/(exp t - 1) - 1/t + 1/2 := by
  sorry

/-- Every positive even cumulant is the corresponding Bernoulli number divided by its order. -/
theorem cumulant_even (m : ℕ) (hm : 0 < m) :
    cumulant (2*m) = (bernoulli (2*m) : ℝ) / (2*(m:ℝ)) := by
  sorry

/-- All odd cumulants vanish, including the first. -/
theorem cumulant_odd (m : ℕ) : cumulant (2*m+1) = 0 := by
  sorry

/-- The cumulant of every positive even order is nonzero. -/
theorem cumulant_even_ne_zero (m : ℕ) (hm : 0 < m) : cumulant (2*m) ≠ 0 := by
  sorry

/-- For odd k, the cumulant of order k + 1 can be used as a nonzero denominator. -/
theorem cumulant_succ_ne_zero (k : ℕ) (hk : Odd k) : cumulant (k+1) ≠ 0 := by
  sorry

/-- Euler’s even zeta values give a signed inverse-power formula for all positive even orders. -/
theorem cumulant_even_zeta (m : ℕ) (hm : 0 < m) :
    cumulant (2*m) =
      (-1:ℝ)^(m+1) * ((2*m).factorial : ℝ) / ((m:ℝ)*(2*π)^(2*m)) * zEven m := by
  sorry

end UniformCumulants
end
