import Mathlib

/-!
# Finite-photon risk guarantees for two-stage binary SPADE

Formal solution of Physics Commons PC-1422 (PC-001422), one-dimensional Gaussian model.
https://openrsi.foundation/openrsi-physics/#commons/p/PC-1422
The definitions and the final statement are from the challenge. Earlier written work
on this task includes https://github.com/OpenRSI-Foundation/physics-commons/issues/402 .
Here the receiver uses sqrt (K+1), and the proof controls its risk with exact
central moments. Direct imaging is bounded from below via a product likelihood
and Hellinger affinity. No simulation or asymptotic limit is used.

Theorem uniform_risk gives the adaptive MSE upper bound 0.00001425.
Theorem sharp_lower gives the direct-imaging lower bound 0.000678.
The final theorem uses the same risk bounds to establish both targets.
-/

-- Official

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PhysicsCommons.PC001422

noncomputable section

def centroidPhotons : ℕ := 250000
def sorterPhotons : ℕ := 750000
def incidentPhotons : ℕ := centroidPhotons + sorterPhotons

abbrev Positions (n : ℕ) := Fin n → ℝ

def centroidField : Set ℝ := Set.Icc (-1) 1
def separationInterval : Set ℝ := Set.Icc (1 / 50) (2 / 25)

def positionLaw (centroid separation : ℝ) : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • gaussianReal (centroid - separation / 2) 1 +
    (1 / 2 : ℝ≥0∞) • gaussianReal (centroid + separation / 2) 1

def imageLaw (n : ℕ) (centroid separation : ℝ) : Measure (Positions n) :=
  Measure.pi fun _ : Fin n => positionLaw centroid separation

def centroidEstimate (x : Positions centroidPhotons) : ℝ :=
  (∑ i : Fin centroidPhotons, x i) / (centroidPhotons : ℝ)

def gaussianOverlap (displacement : ℝ) : ℝ := Real.exp (-(displacement ^ 2) / 4)

theorem gaussianOverlap_bounds (displacement : ℝ) :
    0 ≤ gaussianOverlap displacement ∧ gaussianOverlap displacement ≤ 1 := by
  unfold gaussianOverlap
  exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg displacement)) (by norm_num))⟩

def complementClick (displacement separation : ℝ) (transmission : Set.Icc (0 : ℝ) 1) :
    Set.Icc (0 : ℝ) 1 := by
  let left := gaussianOverlap (displacement - separation / 2)
  let right := gaussianOverlap (displacement + separation / 2)
  have hLeft := gaussianOverlap_bounds (displacement - separation / 2)
  have hRight := gaussianOverlap_bounds (displacement + separation / 2)
  change 0 ≤ left ∧ left ≤ 1 at hLeft
  change 0 ≤ right ∧ right ≤ 1 at hRight
  refine ⟨(transmission : ℝ) * (1 - (left + right) / 2), ?_⟩
  constructor
  · exact mul_nonneg transmission.property.1 (by linarith [hLeft.2, hRight.2])
  · calc
      _ ≤ (transmission : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left (by linarith [hLeft.1, hRight.1]) transmission.property.1
      _ ≤ 1 := by simpa using transmission.property.2

def squaredError (estimate separation : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((estimate - separation) ^ 2)

def directMSE (estimate : Positions incidentPhotons → ℝ) (centroid separation : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, squaredError (estimate x) separation ∂(imageLaw incidentPhotons centroid separation)

def adaptiveMSE (estimate : ℕ → ℝ) (transmission : Set.Icc (0 : ℝ) 1)
    (centroid separation offset : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, (∫⁻ k, squaredError (estimate k) separation
      ∂(binomial sorterPhotons
        (complementClick (centroidEstimate x + offset - centroid) separation transmission)))
    ∂(imageLaw centroidPhotons centroid separation)

def quantumBenchmark : ℝ≥0∞ := 4 / (incidentPhotons : ℝ≥0∞)

end

end PhysicsCommons.PC001422

-- CentroidA

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace PhysicsCommons.PC001422.Centroid
noncomputable section

/-- A jet with witnesses for the four derivatives on the whole line. -/
def Jet (f : ℝ → ℝ) (a b c d e : ℝ) : Prop :=
  ∃ g h i j : ℝ → ℝ, (∀ t, HasDerivAt f (g t) t) ∧ (∀ t, HasDerivAt g (h t) t) ∧
    (∀ t, HasDerivAt h (i t) t) ∧ (∀ t, HasDerivAt i (j t) t) ∧
    f 0 = a ∧ g 0 = b ∧ h 0 = c ∧ i 0 = d ∧ j 0 = e

variable {f F : ℝ → ℝ} {a b c d e A B C D E : ℝ}

lemma Jet.fourth (hf : Jet f a b c d e) : iteratedDeriv 4 f 0 = e := by
  rcases hf with ⟨g,h,i,j,hf,hg,hh,hi,_,_,_,_,he⟩
  have df : deriv f = g := funext fun t => (hf t).deriv
  have dg : deriv g = h := funext fun t => (hg t).deriv
  have dh : deriv h = i := funext fun t => (hh t).deriv
  have di : deriv i = j := funext fun t => (hi t).deriv
  rw [iteratedDeriv_succ', df, iteratedDeriv_succ', dg, iteratedDeriv_succ', dh,
    iteratedDeriv_succ', di, iteratedDeriv_zero, he]

lemma Jet.avg (hf : Jet f a b c d e) (hF : Jet F A B C D E) :
    Jet (fun t => (f t + F t) / 2) ((a+A)/2) ((b+B)/2) ((c+C)/2) ((d+D)/2) ((e+E)/2) := by
  rcases hf with ⟨g,h,i,j,hf,hg,hh,hi,rfl,rfl,rfl,rfl,rfl⟩
  rcases hF with ⟨G,H,I,J,hF,hG,hH,hI,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨_,_,_,_, fun t => ((hf t).add (hF t)).div_const 2,
    fun t => ((hg t).add (hG t)).div_const 2,
    fun t => ((hh t).add (hH t)).div_const 2,
    fun t => ((hi t).add (hI t)).div_const 2, rfl,rfl,rfl,rfl,rfl⟩

lemma Jet.prod (hf : Jet f a b c d e) (hF : Jet F A B C D E) :
    Jet (fun t => f t * F t) (a*A) (b*A+a*B) (c*A+2*b*B+a*C)
      (d*A+3*c*B+3*b*C+a*D) (e*A+4*d*B+6*c*C+4*b*D+a*E) := by
  rcases hf with ⟨g,h,i,j,hf,hg,hh,hi,rfl,rfl,rfl,rfl,rfl⟩
  rcases hF with ⟨G,H,I,J,hF,hG,hH,hI,rfl,rfl,rfl,rfl,rfl⟩
  refine ⟨fun t => g t*F t + f t*G t,
    fun t => h t*F t + 2*g t*G t + f t*H t,
    fun t => i t*F t + 3*h t*G t + 3*g t*H t + f t*I t,
    fun t => j t*F t + 4*i t*G t + 6*h t*H t + 4*g t*I t + f t*J t,
    fun t => (hf t).mul (hF t), ?_, ?_, ?_, rfl,rfl,rfl,rfl,rfl⟩
  · intro t
    convert! ((hg t).mul (hF t)).add ((hf t).mul (hG t)) using 1
    ring
  · intro t
    convert! (((hh t).mul (hF t)).add (((hg t).const_mul 2).mul (hG t))).add
      ((hf t).mul (hH t)) using 1
    ring
  · intro t
    convert! ((((hi t).mul (hF t)).add (((hh t).const_mul 3).mul (hG t))).add
      (((hg t).const_mul 3).mul (hH t))).add ((hf t).mul (hI t)) using 1
    ring

def gm (a t : ℝ) : ℝ := Real.exp (a*t + t^2/2)

lemma jet_gm (a : ℝ) : Jet (gm a) 1 a (a^2+1) (a^3+3*a) (a^4+6*a^2+3) := by
  have hd (t : ℝ) : HasDerivAt (fun x => a+x) 1 t := (hasDerivAt_id' t).const_add a
  have hp (t : ℝ) : HasDerivAt (gm a) ((a+t)*gm a t) t := by
    unfold gm
    convert! (((hasDerivAt_id' t).const_mul a).add
      (((hasDerivAt_id' t).pow 2).div_const 2)).exp using 1
    simp; ring
  refine ⟨fun t => (a+t)*gm a t, fun t => ((a+t)^2+1)*gm a t,
    fun t => ((a+t)^3+3*(a+t))*gm a t, fun t => ((a+t)^4+6*(a+t)^2+3)*gm a t,
    hp, ?_, ?_, ?_, ?_⟩
  · intro t
    convert! (hd t).mul (hp t) using 1
    ring
  · intro t
    convert! (((hd t).pow 2).add_const 1).mul (hp t) using 1
    norm_num; ring
  · intro t
    convert! (((hd t).pow 3).add ((hd t).const_mul 3)).mul (hp t) using 1
    norm_num; ring
  · simp [gm]


def mix (δ s t : ℝ) : ℝ := (gm (δ-s/2) t + gm (δ+s/2) t) / 2

def spread (s : ℝ) : ℝ := 1+s^2/4

/-- Each photon contributes a fourth cumulant of −s⁴/8. -/
lemma jet_mix (δ s : ℝ) :
    Jet (mix δ s) 1 δ (δ^2+spread s) (δ^3+3*δ*spread s)
      (δ^4+6*δ^2*spread s+3*spread s^2-s^4/8) := by
  unfold mix spread
  convert! (jet_gm (δ-s/2)).avg (jet_gm (δ+s/2)) using 1 <;> ring

lemma jet_sum (δ s : ℝ) (n : ℕ) :
    Jet (fun t => mix δ s t ^ n) 1 (n*δ) ((n*δ)^2+n*spread s)
      ((n*δ)^3+3*(n*δ)*(n*spread s))
      ((n*δ)^4+6*(n*δ)^2*(n*spread s)+3*(n*spread s)^2-n*s^4/8) := by
  induction n with
  | zero =>
    norm_num
    exact ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
      fun t => hasDerivAt_const t 1, fun t => hasDerivAt_const t 0,
      fun t => hasDerivAt_const t 0, fun t => hasDerivAt_const t 0, rfl,rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    simp only [pow_succ (mix δ s _) n, Nat.cast_succ]
    convert! ih.prod (jet_mix δ s) using 1 <;> ring

end
end PhysicsCommons.PC001422.Centroid

-- Centroid

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace PhysicsCommons.PC001422
noncomputable section
namespace Centroid

lemma one_mgf (c s δ t : ℝ) :
    mgf (fun x => (δ - c) + x) (positionLaw c s) t = mix δ s t := by
  rw [mgf_const_add (X := fun x => x), positionLaw, mgf_add_measure,
    mgf_smul_measure, mgf_smul_measure, mgf_fun_id_gaussianReal, mgf_fun_id_gaussianReal]
  · simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
      NNReal.coe_one, one_mul, mix, gm]
    rw [mul_add, mul_left_comm, mul_left_comm (Real.exp _), ← Real.exp_add, ← Real.exp_add]
    ring_nf
  · exact (integrable_exp_mul_gaussianReal _).smul_measure (by norm_num)
  · exact (integrable_exp_mul_gaussianReal _).smul_measure (by norm_num)

def raw (n : ℕ) (c δ : ℝ) (x : Positions n) : ℝ :=
  ∑ i, ((δ - c) + x i)

lemma sum_mgf (n : ℕ) (c s δ : ℝ) :
    mgf (raw n c δ) (imageLaw n c s) = fun t => mix δ s t ^ n := by
  have : IsFiniteMeasure (positionLaw c s) := by
    constructor
    simp [positionLaw]
  funext t
  simp only [mgf, raw, imageLaw, Finset.mul_sum, Real.exp_sum]
  rw [integral_fintype_prod_eq_pow (fun x => Real.exp (t * ((δ - c) + x))), Fintype.card_fin]
  exact congrArg (fun y : ℝ => y ^ n) (one_mgf c s δ t)

lemma sum_exp (n : ℕ) (c s δ : ℝ) :
    0 ∈ interior (integrableExpSet (raw n c δ) (imageLaw n c s)) := by
  suffices integrableExpSet (raw n c δ) (imageLaw n c s) = Set.univ by simp [this]
  apply Set.eq_univ_of_forall
  intro t
  by_contra h
  have h0 : mgf (raw n c δ) (imageLaw n c s) t = 0 := mgf_undef h
  rw [sum_mgf] at h0
  exact (show 0 < mix δ s t ^ n by unfold mix gm; positivity).ne' h0

lemma raw_four (n : ℕ) (c s δ : ℝ) :
    (∫ x, raw n c δ x ^ 4 ∂imageLaw n c s) =
      (n*δ)^4+6*(n*δ)^2*(n*spread s)+3*(n*spread s)^2-n*s^4/8 := by
  have h := iteratedDeriv_mgf_zero (sum_exp n c s δ) 4
  rw [sum_mgf, (jet_sum δ s n).fourth] at h
  exact h.symm


lemma mean_four (n : ℕ) (hn : (n : ℝ) ≠ 0) (c s δ : ℝ) :
    (∫⁻ x, ENNReal.ofReal (((∑ i, x i) / (n : ℝ) + δ - c)^4) ∂imageLaw n c s) =
      ENNReal.ofReal (((n*δ)^4 + 6*(n*δ)^2*(n*spread s) + 3*(n*spread s)^2 - n*s^4/8)
        / (n : ℝ)^4) := by
  have h (x : Positions n) :
      ((∑ i, x i) / (n : ℝ) + δ - c)^4 = raw n c δ x ^ 4 / (n : ℝ) ^ 4 := by
    rw [← div_pow, raw, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, Fintype.card_fin]
    congr 1
    field_simp
    ring
  have hi := (integrable_pow_of_mem_interior_integrableExpSet
    (sum_exp n c s δ) 4).div_const ((n : ℝ)^4)
  simp_rw [h]
  rw [← ofReal_integral_eq_lintegral_ofReal hi, integral_div, raw_four]
  exact Filter.Eventually.of_forall fun x => show 0 ≤ raw n c δ x ^ 4 / (n : ℝ)^4 by positivity

lemma numeric_four (s δ : ℝ) (hs : s ∈ separationInterval) (hδ : |δ| ≤ 1 / 500) :
    ((250000*δ)^4+6*(250000*δ)^2*(250000*spread s)+3*(250000*spread s)^2-250000*s^4/8)
      / 250000^4 ≤ 17/100000000000 := by
  have h₁ : (250000 * δ)^2 ≤ (500:ℝ)^2 := by
    rw [← sq_abs, abs_mul, abs_of_pos (show (0:ℝ) < 250000 by norm_num)]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have h₂ : 250000 * spread s ≤ 250400 := by
    obtain ⟨hl,hu⟩ := hs
    unfold spread
    nlinarith [mul_nonneg (show 0 ≤ s by linarith) (sub_nonneg.mpr hu)]
  have h₃ : 0 ≤ 250000 * spread s := by unfold spread; positivity
  calc
    _ ≤ ((500:ℝ)^4+6*500^2*250400+3*250400^2-0) / 250000^4 := by
      rw [pow_mul (250000*δ) 2 2, pow_mul (500:ℝ) 2 2]
      gcongr
      positivity
    _ ≤ _ := by norm_num

end Centroid

theorem centroid_four (c s δ : ℝ) (hs : s ∈ separationInterval) (hδ : |δ| ≤ 1 / 500) :
    (∫⁻ x, ENNReal.ofReal ((centroidEstimate x + δ - c)^4) ∂(imageLaw centroidPhotons c s)) ≤
      ENNReal.ofReal ((17:ℝ)/100000000000) := by
  unfold centroidEstimate
  rw [Centroid.mean_four centroidPhotons (by norm_num [centroidPhotons])]
  apply ENNReal.ofReal_le_ofReal
  rw [show (centroidPhotons : ℝ) = 250000 by norm_num [centroidPhotons]]
  exact Centroid.numeric_four s δ hs hδ

end
end PhysicsCommons.PC001422

-- CentroidSharp

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace PhysicsCommons.PC001422
noncomputable section
namespace Centroid

lemma Jet.second {f : ℝ → ℝ} {a b c d e : ℝ} (hf : Jet f a b c d e) :
    iteratedDeriv 2 f 0 = c := by
  rcases hf with ⟨g,h,i,j,hf,hg,_,_,_,_,hc,_,_⟩
  have df : deriv f = g := funext fun t => (hf t).deriv
  have dg : deriv g = h := funext fun t => (hg t).deriv
  rw [iteratedDeriv_succ', df, iteratedDeriv_succ', dg, iteratedDeriv_zero, hc]

lemma raw_two (n : ℕ) (c s δ : ℝ) :
    (∫ x, raw n c δ x ^ 2 ∂imageLaw n c s) = (n*δ)^2+n*spread s := by
  have h := iteratedDeriv_mgf_zero (sum_exp n c s δ) 2
  rw [sum_mgf, (jet_sum δ s n).second] at h
  exact h.symm

lemma mean_cost (n : ℕ) (hn : (n : ℝ) ≠ 0) (c s δ : ℝ) :
    (∫⁻ x, ENNReal.ofReal (10000 * (((∑ i, x i) / (n : ℝ) + δ - c)^4) +
      (4/25) * (((∑ i, x i) / (n : ℝ) + δ - c)^2)) ∂imageLaw n c s) =
      ENNReal.ofReal (10000 * (((n*δ)^4 + 6*(n*δ)^2*(n*spread s) + 3*(n*spread s)^2 -
        n*s^4/8) / (n : ℝ)^4) + (4/25) * (((n*δ)^2+n*spread s) / (n : ℝ)^2)) := by
  have h (x : Positions n) (k : ℕ) :
      ((∑ i, x i) / (n : ℝ) + δ - c)^k = raw n c δ x ^ k / (n : ℝ) ^ k := by
    rw [← div_pow, raw, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, Fintype.card_fin]
    congr 1
    field_simp
    ring
  have hi (k : ℕ) (a : ℝ) := ((integrable_pow_of_mem_interior_integrableExpSet
    (sum_exp n c s δ) k).div_const ((n : ℝ)^k)).const_mul a
  simp_rw [h]
  have hint : Integrable (fun x => 10000 * (raw n c δ x ^ 4 / (n : ℝ)^4) +
      (4/25) * (raw n c δ x ^ 2 / (n : ℝ)^2)) (imageLaw n c s) :=
    (hi 4 10000).add (hi 2 (4/25))
  rw [← ofReal_integral_eq_lintegral_ofReal hint,
    integral_add (hi 4 10000) (hi 2 (4/25)), integral_const_mul, integral_const_mul,
    integral_div, integral_div, raw_four, raw_two]
  exact Filter.Eventually.of_forall fun x => show 0 ≤ 10000 * (raw n c δ x ^ 4 / (n : ℝ)^4) +
    (4/25) * (raw n c δ x ^ 2 / (n : ℝ)^2) by positivity

lemma numeric_cost (s δ : ℝ) (hs : s ∈ separationInterval) (hδ : |δ| ≤ 1 / 500) :
    10000 * (((250000*δ)^4+6*(250000*δ)^2*(250000*spread s)+3*(250000*spread s)^2-
      250000*s^4/8) / 250000^4) + (4/25) * (((250000*δ)^2+250000*spread s) / 250000^2)
      ≤ 29/10000000 := by
  have h₁ : (250000 * δ)^2 ≤ (500:ℝ)^2 := by
    rw [← sq_abs, abs_mul, abs_of_pos (show (0:ℝ) < 250000 by norm_num)]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have h₂ : 250000 * spread s ≤ 250400 := by
    obtain ⟨hl,hu⟩ := hs
    unfold spread
    nlinarith [mul_nonneg (show 0 ≤ s by linarith) (sub_nonneg.mpr hu)]
  have h₃ : 0 ≤ 250000 * spread s := by unfold spread; positivity
  calc
    _ ≤ 10000 * (((500:ℝ)^4+6*500^2*250400+3*250400^2-0) / 250000^4)
        + (4/25) * ((500^2+250400) / 250000^2) := by
      rw [pow_mul (250000*δ) 2 2, pow_mul (500:ℝ) 2 2]
      gcongr
      positivity
    _ ≤ _ := by norm_num

end Centroid

theorem centroid_cost (c s δ : ℝ) (hs : s ∈ separationInterval) (hδ : |δ| ≤ 1 / 500) :
    (∫⁻ x, ENNReal.ofReal (10000*(centroidEstimate x + δ - c)^4 +
      (4/25)*(centroidEstimate x + δ - c)^2) ∂(imageLaw centroidPhotons c s)) ≤
      ENNReal.ofReal ((29:ℝ)/10000000) := by
  unfold centroidEstimate
  rw [Centroid.mean_cost centroidPhotons (by norm_num [centroidPhotons])]
  apply ENNReal.ofReal_le_ofReal
  rw [show (centroidPhotons : ℝ) = 250000 by norm_num [centroidPhotons]]
  exact Centroid.numeric_cost s δ hs hδ

end
end PhysicsCommons.PC001422

-- BinA

open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace PhysicsCommons.PC001422
namespace Bin

variable (p : Set.Icc (0 : ℝ) 1)

theorem size_bias (n : ℕ) (f : ℕ → ℝ) :
    (∫ k : ℕ, (k:ℝ) * f k ∂binomial (n+1) p) =
      ((n:ℝ)+1)*p.val * (∫ k : ℕ, f (k+1) ∂binomial n p) := by
  rw [integral_binomial, integral_binomial, ← (n+1).range_succ_eq_Iic, ← n.range_succ_eq_Iic,
    Finset.sum_range_succ', Finset.mul_sum]
  simp only [Nat.cast_zero, zero_mul, smul_zero, add_zero]
  refine Finset.sum_congr rfl ?_
  intro k hk
  have hc : ((n+1).choose (k+1) : ℝ) * ((k:ℝ)+1) = (n.choose k:ℝ) * ((n:ℝ)+1) := by
    norm_cast
    rw [← Nat.add_one_mul_choose_eq n k, mul_comm]
  simp only [smul_eq_mul, Nat.cast_add, Nat.cast_one, Nat.add_sub_add_right, pow_succ p.val]
  linear_combination (p.val^k * p.val * (1-p.val)^(n-k) * f (k+1)) * hc

theorem mean (n : ℕ) :
    (∫ k : ℕ, (k:ℝ) ∂binomial n p) = (n:ℝ)*p.val := by
  cases n with
  | zero => simp [binomial_zero]
  | succ n => simpa using size_bias p n (fun _ => 1)

theorem second (n : ℕ) :
    (∫ k : ℕ, (k:ℝ)^2 ∂binomial n p) ≤ ((n:ℝ)*p.val)^2 + (n:ℝ)*p.val := by
  cases n with
  | zero => simp [binomial_zero]
  | succ n =>
    simp_rw [sq (↑_ : ℝ)]
    rw [size_bias p n (fun k => (k:ℝ))]
    simp only [Nat.cast_succ]
    rw [integral_add (integrable_binomial _) (integrable_binomial _), mean]
    simp only [integral_const, probReal_univ, one_smul]
    nlinarith [mul_nonneg (show 0 ≤ (n:ℝ)+1 by positivity) (sq_nonneg p.val)]

theorem invmean (n : ℕ) :
    ((n:ℝ)*p.val) * (∫ k : ℕ, 1 / ((k:ℝ)+1) ∂binomial n p) ≤ 1 := by
  have h : ((n:ℝ)+1)*p.val * (∫ k : ℕ, 1 / ((k:ℝ)+1) ∂binomial n p) ≤ 1 := by
    have he := size_bias p n (fun k => 1 / (k:ℝ))
    simp only [Nat.cast_succ] at he
    rw [← he]
    calc
      _ ≤ ∫ _ : ℕ, (1:ℝ) ∂binomial (n+1) p := by
        refine integral_mono (integrable_binomial _) (integrable_binomial _) ?_
        intro k
        dsimp only
        rcases eq_or_ne k 0 with hk|hk
        · simp [hk]
        · have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk
          exact le_of_eq (by field_simp)
      _ = 1 := by simp
  apply le_trans _ h
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) p.property.1)
    (integral_nonneg (fun _ => by positivity))

end Bin
end PhysicsCommons.PC001422

-- BinSharp

open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace PhysicsCommons.PC001422

namespace Bin

theorem point (x t : ℝ) (hx : 0 ≤ x) (ht : 0 < t) :
    8*t*(Real.sqrt (x+1) - Real.sqrt t)^2 ≤
      x^2 + 2*x + 1 + t^3 * (1 / (x+1)) - (t*x + (t+t^2)) := by
  have h : 0 < x+1 := by linarith
  have ha := Real.sq_sqrt h.le
  have hb := Real.sq_sqrt ht.le
  have he : (Real.sqrt (x+1) - Real.sqrt t)^2 * (Real.sqrt (x+1) + Real.sqrt t)^2 =
      (x+1-t)^2 := by
    rw [← mul_pow, show (Real.sqrt (x+1) - Real.sqrt t) * (Real.sqrt (x+1) + Real.sqrt t) = Real.sqrt (x+1)^2 - Real.sqrt t^2 by ring, ha, hb]
  have hbnd : 8*t*(x+1) ≤ (Real.sqrt (x+1) + Real.sqrt t)^2 * (x+1+t) := by
    rw [← ha, ← hb]
    have prod := mul_nonneg (sq_nonneg (Real.sqrt (x+1) - Real.sqrt t))
      (show 0 ≤ Real.sqrt (x+1)^2 + 4 * Real.sqrt (x+1) * Real.sqrt t + Real.sqrt t ^ 2
        by positivity)
    simpa only [Real.sqrt_sq (Real.sqrt_nonneg _)] using (show
      8 * Real.sqrt t ^ 2 * Real.sqrt (x+1) ^ 2 ≤
      (Real.sqrt (x+1) + Real.sqrt t)^2 * (Real.sqrt (x+1)^2 + Real.sqrt t ^ 2)
      by linarith only [prod])
  have hp := mul_le_mul_of_nonneg_left hbnd (sq_nonneg (Real.sqrt (x+1) - Real.sqrt t))
  rw [← mul_assoc _ _ (x+1+t), he] at hp
  field_simp
  linarith only [hp]

theorem real_root (n : ℕ) (p : Set.Icc (0:ℝ) 1) (t : ℝ) (he : (n:ℝ)*p.val = t)
    (ht : 8 ≤ t) :
    (∫ k : ℕ, (Real.sqrt (k+1:ℝ) - Real.sqrt t)^2 ∂binomial n p) ≤ (17:ℝ)/64 := by
  have ht' : 0 < t := by linarith
  have h := integral_mono (μ := binomial n p) (integrable_binomial _) (integrable_binomial _)
    (show (fun k : ℕ => 8*t*(Real.sqrt (k+1:ℝ) - Real.sqrt t)^2) ≤
        fun k : ℕ => (k:ℝ)^2 + 2*k + 1 + t^3 * (1 / ((k:ℝ)+1)) - (t*k + (t+t^2))
      from fun k => point (k:ℝ) t (by positivity) ht')
  rw [integral_const_mul, integral_sub (integrable_binomial _) (integrable_binomial _)] at h
  simp only [integral_add (integrable_binomial _) (integrable_binomial _), integral_const_mul,
    integral_const, probReal_univ, one_smul, mean, he] at h
  have h2 := second p n
  have h3 := invmean p n
  rw [he] at h2 h3
  have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg t)
  apply le_of_mul_le_mul_left _ ht'
  linarith only [h, h2, h4, ht]

end Bin

theorem bin_root (p : Set.Icc (0:ℝ) 1) (hp : 8 ≤ (sorterPhotons:ℝ) * p.val) :
    (∫⁻ k : ℕ, ENNReal.ofReal ((Real.sqrt (k+1:ℝ) -
      Real.sqrt ((sorterPhotons:ℝ)*p.val))^2) ∂(binomial sorterPhotons p)) ≤
    ENNReal.ofReal ((17:ℝ)/64) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_binomial _) (ae_of_all _ fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (Bin.real_root sorterPhotons p _ rfl hp)

end PhysicsCommons.PC001422

-- ReceiverSharp

open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace PhysicsCommons.PC001422
noncomputable section

def gain (η : Set.Icc (0:ℝ) 1) : ℝ := 4 / Real.sqrt (sorterPhotons * η.val)
def detector (η : Set.Icc (0:ℝ) 1) (k : ℕ) : ℝ :=
  gain η * Real.sqrt ((k:ℝ)+1)

private theorem expGate {u z : ℝ} (h : 0 ≤ u) (hz : u ≤ z) :
    u / (1+z) ≤ 1 - Real.exp (-u) ∧ 1 - Real.exp (-u) ≤ u := by
  have h₁ : 0 < 1 + u := by linarith
  have h₂ : 0 < 1 + z := by linarith
  constructor
  · calc
      u / (1 + z) ≤ u / (1 + u) := div_le_div_of_nonneg_left h h₁ (by linarith)
      _ = 1 - 1 / (1+u) := by field_simp; ring
      _ ≤ 1 - Real.exp (-u) := by
        rw [Real.exp_neg, one_div]
        exact sub_le_sub_left ((inv_le_inv₀ (Real.exp_pos u) h₁).mpr
          (by linarith [Real.add_one_le_exp u])) _
  · linarith [Real.add_one_le_exp (-u)]

private theorem combinedGate {l r m b : ℝ}
    (hl : 0 ≤ l) (hr : 0 ≤ r) (hm : (l+r)/2=m)
    (hb : b ≤ m) (hpos : 0 ≤ b) (hsize : b ≤ 1/2500) :
    (999/1000:ℝ) * b ≤ 1 - (Real.exp (-l)+Real.exp (-r))/2 ∧
    1 - (Real.exp (-l)+Real.exp (-r))/2 ≤ m := by
  have a := expGate hl (show l ≤ 2*m by linarith)
  have c := expGate hr (show r ≤ 2*m by linarith)
  refine ⟨?_, by linarith [a.2,c.2]⟩
  have h₁ : 0 < 1+2*b := by linarith
  have h₂ : 0 < 1+2*m := by linarith
  calc
    _ ≤ b/(1+2*b) := by
      rw [le_div_iff₀ h₁]
      nlinarith
    _ ≤ m/(1+2*m) := by
      rw [div_le_div_iff₀ h₁ h₂]
      linarith
    _ = (l/(1+2*m)+r/(1+2*m))/2 := by rw [← add_div, ← hm]; ring
    _ ≤ _ := by linarith [a.1,c.1]

theorem click_bounds {s : ℝ} (hs : s ∈ separationInterval) (d : ℝ) (η : Set.Icc (0:ℝ) 1) :
    η.val * ((999/1000:ℝ) * (s^2/16)) ≤ (complementClick d s η).val ∧
    (complementClick d s η).val ≤ η.val * (s^2/16 + d^2/4) := by
  change (1:ℝ)/50 ≤ s ∧ s ≤ 2/25 at hs
  have z := combinedGate (show 0 ≤ (d-s/2)^2/4 by positivity)
      (show 0 ≤ (d+s/2)^2/4 by positivity)
      (show ((d-s/2)^2/4+(d+s/2)^2/4)/2=s^2/16+d^2/4 by ring)
      (show s^2/16 ≤ s^2/16+d^2/4 by nlinarith)
      (by positivity) (by nlinarith [hs.1,hs.2])
  simp only [complementClick,gaussianOverlap,neg_div]
  exact ⟨mul_le_mul_of_nonneg_left z.1 η.property.1, mul_le_mul_of_nonneg_left z.2 η.property.1⟩

private theorem gain_sq (η : Set.Icc (0:ℝ) 1) (he : 1/2 ≤ η.val) :
    gain η ^ 2 = 16 / (750000 * η.val) := by
  have hn : (sorterPhotons:ℝ) = 750000 := by norm_num [sorterPhotons]
  unfold gain
  rw [hn,div_pow, Real.sq_sqrt (by have : 0 ≤ η.val := η.property.1; positivity)]
  norm_num

theorem clicks_eight {s : ℝ} (hs : s ∈ separationInterval) (d : ℝ)
    (η : Set.Icc (0:ℝ) 1) (he : 1/2 ≤ η.val) :
    8 ≤ (sorterPhotons:ℝ) * (complementClick d s η).val := by
  have hn : (sorterPhotons:ℝ) = 750000 := by norm_num [sorterPhotons]
  rw [hn]
  have hs₀ : 1 / 50 ≤ s := hs.1
  have hmin : 1/40000 ≤ s^2/16 := by nlinarith
  have h := mul_le_mul he (mul_le_mul_of_nonneg_left hmin
    (show (0:ℝ) ≤ 999/1000 by norm_num)) (by norm_num) η.property.1
  linarith [(click_bounds hs d η).1]

def sorterReference (d s : ℝ) (η : Set.Icc (0:ℝ) 1) : ℝ :=
  gain η * Real.sqrt ((sorterPhotons:ℝ) * (complementClick d s η).val)

private theorem sorterReference_bounds {s : ℝ} (hs : s ∈ separationInterval) (d : ℝ)
    (η : Set.Icc (0:ℝ) 1) (he : 1/2 ≤ η.val) :
    (999/1000:ℝ) * s^2 ≤ sorterReference d s η ^ 2 ∧
    sorterReference d s η ^ 2 ≤ s^2 + 4*d^2 := by
  have hη : 0 < η.val := by linarith
  have hn : (sorterPhotons:ℝ) = 750000 := by norm_num [sorterPhotons]
  have hp := (complementClick d s η).property.1
  have eq : sorterReference d s η ^ 2 = (16 * (complementClick d s η).val) / η.val := by
    unfold sorterReference
    rw [mul_pow,gain_sq η he,hn,Real.sq_sqrt (by positivity)]
    field_simp
  rw [eq, le_div_iff₀ hη, div_le_iff₀ hη]
  constructor
  · linarith [(click_bounds hs d η).1]
  · linarith [(click_bounds hs d η).2]

theorem sorterReference_bias {s : ℝ} (hs : s ∈ separationInterval) (d : ℝ)
    (η : Set.Icc (0:ℝ) 1) (he : 1/2 ≤ η.val) :
    (sorterReference d s η - s)^2 ≤ 10000 * d^4 + 1/100000000 := by
  obtain ⟨hl,hu⟩ := sorterReference_bounds hs d η he
  have hs₀ : 1 / 50 ≤ s := hs.1
  have hs₁ : s ≤ 2 / 25 := hs.2
  have ha : 0 ≤ sorterReference d s η := by unfold sorterReference gain; positivity
  by_cases h : sorterReference d s η ≤ s
  · have hmin : 999/1000 * s ≤ sorterReference d s η := by
      apply le_of_sq_le_sq _ ha
      nlinarith
    have hsmall : s - sorterReference d s η ≤ 1/10000 := by linarith
    nlinarith [sq_nonneg (d^2)]
  · have hprod := mul_le_mul_of_nonneg_left
      (show 1/25 ≤ sorterReference d s η + s by linarith)
      (sub_nonneg.mpr (le_of_not_ge h))
    have hmax : sorterReference d s η - s ≤ 100*d^2 := by nlinarith
    have t := pow_le_pow_left₀ (sub_nonneg.mpr (le_of_not_ge h)) hmax 2
    nlinarith
private theorem average_le {α : Type} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (f : α → ℝ≥0∞) (g : α → ℝ)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hg : ∀ x, 0 ≤ g x)
    (hv : (∫⁻ x, ENNReal.ofReal (g x) ∂μ) ≤ ENNReal.ofReal b)
    (h : ∀ x, f x ≤ ENNReal.ofReal (a*g x+c)) :
    (∫⁻ x, f x ∂μ) ≤ ENNReal.ofReal (a*b+c) := by
  calc
    _ ≤ ∫⁻ x, (ENNReal.ofReal a * ENNReal.ofReal (g x) + ENNReal.ofReal c) ∂μ := by
      apply lintegral_mono
      intro x
      simpa only [ENNReal.ofReal_add (mul_nonneg ha (hg x)) hc,
        ENNReal.ofReal_mul ha] using h x
    _ = ENNReal.ofReal a * (∫⁻ x, ENNReal.ofReal (g x) ∂μ) + ENNReal.ofReal c := by
      rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _
        ENNReal.ofReal_ne_top, lintegral_const, measure_univ, mul_one]
    _ ≤ _ := by
      rw [ENNReal.ofReal_add (mul_nonneg ha hb) hc, ENNReal.ofReal_mul ha]
      exact add_le_add (mul_le_mul_of_nonneg_left hv zero_le) le_rfl

private theorem obs_prob (n : ℕ) (μ s : ℝ) :
    IsProbabilityMeasure (imageLaw n μ s) := by
  have h : IsProbabilityMeasure (positionLaw μ s) := by
    constructor
    simp only [positionLaw,Measure.add_apply,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
    exact ENNReal.add_halves _
  unfold imageLaw
  infer_instance


private theorem exact_square (v a u s x t : ℝ) (hv : v^2 = x+1) (hu : u = a * Real.sqrt t)
    (ht : 0 ≤ t) :
    u * (a * v - s)^2 = u * (u-s)^2 + (a^2 * s) * (v - Real.sqrt t)^2 +
      (a^2 * (u-s)) * (x+1-t) := by
  rw [hu, ← hv]
  have eq := Real.sq_sqrt ht
  linear_combination -(a^3 * Real.sqrt t - a^2*s) * eq

private theorem count_mean (p : Set.Icc (0:ℝ) 1) (a t u s : ℝ)
    (ht : (sorterPhotons:ℝ)*p.val = t) (he : 8 ≤ t) (hu : u = a * Real.sqrt t)
    (hs : 0 ≤ s) :
    u * (∫ k : ℕ, (a * Real.sqrt ((k:ℝ)+1) - s)^2 ∂(binomial sorterPhotons p)) ≤
      u * (u-s)^2 + (a^2 * s) * (17/64) + a^2 * (u-s) := by
  have hh := Bin.real_root sorterPhotons p t ht he
  rw [← integral_const_mul]
  have hid (k : ℕ) := exact_square (Real.sqrt ((k:ℝ)+1)) a u s (k:ℝ) t
    (Real.sq_sqrt (by positivity)) hu (by linarith)
  simp_rw [hid]
  simp only [integral_add (integrable_binomial _) (integrable_binomial _), integral_const_mul,
    integral_sub (integrable_binomial _) (integrable_binomial _),
    integral_const, probReal_univ, one_smul, Bin.mean, ht]
  linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ a^2 * s by positivity)]


private theorem mean_upper (a u s d E : ℝ) (ha : a^2 ≤ 16/375000)
    (hpos : 0 < u) (hs : 1/50 ≤ s) (hsq : u^2 ≤ s^2 + 4*d^2)
    (hbias : (u-s)^2 ≤ 10000*d^4 + 1/100000000)
    (he : u * E ≤ u * (u-s)^2 + (a^2 * s) * (17/64) + a^2 * (u-s)) :
    E ≤ (10000*d^4 + (4/25)*d^2) + 1135/100000000 := by
  have h : u-s ≤ 5000*u*d^2 := by
    by_cases hlo : u ≤ s
    · exact (sub_nonpos.mpr hlo).trans (by positivity)
    have hu : 1/50 ≤ u := by linarith
    have hm := mul_le_mul_of_nonneg_left (show 1/25 ≤ u+s by linarith)
      (show 0 ≤ u-s by linarith)
    have hv := mul_le_mul_of_nonneg_right hu (sq_nonneg d)
    nlinarith
  have h₁ := mul_le_mul_of_nonneg_left
    (show s * (17/64) + (u-s) ≤ u * (17/64 + (47/64)*5000*d^2) by linarith) (sq_nonneg a)
  have h₂ := mul_le_mul_of_nonneg_right ha
    (show 0 ≤ u * (17/64 + (47/64)*5000*d^2) by positivity)
  apply le_of_mul_le_mul_left _ hpos
  linarith only [he, h₁, h₂, mul_le_mul_of_nonneg_left hbias hpos.le, hpos,
    mul_nonneg hpos.le (sq_nonneg d)]

theorem conditional_risk {s : ℝ} (hs : s ∈ separationInterval) (d : ℝ)
    (η : Set.Icc (0:ℝ) 1) (he : 1/2 ≤ η.val) :
    (∫⁻ k : ℕ, squaredError (detector η k) s
      ∂(binomial sorterPhotons (complementClick d s η))) ≤
    ENNReal.ofReal ((10000*d^4 + (4/25)*d^2) + 1135/100000000) := by
  have hη : 0 < η.val := by linarith
  have hgain : gain η ^ 2 ≤ 16 / 375000 := by
    rw [gain_sq η he, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hs₀ : 1/50 ≤ s := hs.1
  have hpos : 0 < sorterReference d s η := by
    have ht := clicks_eight hs d η he
    have ht₀ : 0 < (sorterPhotons:ℝ) * (complementClick d s η).val := by linarith
    have hn : 0 < (sorterPhotons:ℝ) := by norm_num [sorterPhotons]
    unfold sorterReference gain
    exact mul_pos (by positivity) (Real.sqrt_pos.mpr ht₀)
  unfold squaredError
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_binomial _) (ae_of_all _ fun _ => sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  exact mean_upper (gain η) (sorterReference d s η) s d _ hgain hpos hs₀
    (sorterReference_bounds hs d η he).2 (sorterReference_bias hs d η he)
    (count_mean _ (gain η) _ _ _ rfl (clicks_eight hs d η he) rfl (by linarith))

theorem uniform_risk (η : Set.Icc (0:ℝ) 1) (he : 1/2 ≤ η.val)
    (c s δ : ℝ) (hs : s ∈ separationInterval) (hd : |δ| ≤ 1 / 500) :
    adaptiveMSE (detector η) η c s δ ≤ ENNReal.ofReal ((1425:ℝ)/100000000) := by
  have hprob := obs_prob centroidPhotons c s
  refine (average_le (a := 1) (b := 29/10000000) (c := 1135/100000000)
    (imageLaw centroidPhotons c s)
    (fun x => ∫⁻ k : ℕ, squaredError (detector η k) s
      ∂(binomial sorterPhotons (complementClick (centroidEstimate x + δ - c) s η)))
    (fun x => 10000*(centroidEstimate x + δ - c)^4 + (4/25)*(centroidEstimate x + δ - c)^2)
    (by norm_num) (by norm_num) (by norm_num) (fun _ => by positivity)
    (centroid_cost c s δ hs hd) ?_).trans (ENNReal.ofReal_le_ofReal (by norm_num))
  intro x
  simpa only [one_mul] using conditional_risk hs (centroidEstimate x + δ - c) η he

theorem adaptive_upper (η : Set.Icc (0:ℝ) 1) (he : 1/2 ≤ η.val)
    (c s δ : ℝ) (hs : s ∈ separationInterval) (hd : |δ| ≤ 1 / 500) :
    adaptiveMSE (detector η) η c s δ ≤ 10 * quantumBenchmark := by
  have hb : 10 * quantumBenchmark = ENNReal.ofReal ((10:ℝ)*(4/1000000)) := by
    unfold quantumBenchmark incidentPhotons centroidPhotons sorterPhotons
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 10),
        ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 1000000)]
    norm_num
  rw [hb]
  exact (uniform_risk η he c s δ hs hd).trans (ENNReal.ofReal_le_ofReal (by norm_num))

end
end PhysicsCommons.PC001422

-- DirectA

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace PhysicsCommons.PC001422
noncomputable section

namespace Direct

def base : Measure ℝ := gaussianReal 0 1

instance : IsProbabilityMeasure base := by unfold base; infer_instance

def shift (a x : ℝ) : ℝ := Real.exp (a * x - a^2 / 2)

def weight (s x : ℝ) : ℝ :=
  1/2 * shift (-(s/2)) x + 1/2 * shift (s/2) x

lemma shift_nn (a x : ℝ) : 0 ≤ shift a x := (Real.exp_pos _).le

lemma weight_nn (s x : ℝ) : 0 ≤ weight s x := by
  unfold weight
  exact add_nonneg (mul_nonneg (by norm_num) (shift_nn _ _))
    (mul_nonneg (by norm_num) (shift_nn _ _))

lemma shift_density (a : ℝ) :
    gaussianReal a 1 = base.withDensity (fun x => ENNReal.ofReal (shift a x)) := by
  unfold base
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (by unfold shift; fun_prop)]
  congr 1
  funext x
  simp only [Pi.mul_apply, gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal, shift, NNReal.coe_one, mul_assoc, ← Real.exp_add]
  congr 2
  ring

lemma weight_density (s : ℝ) :
    positionLaw 0 s = base.withDensity (fun x => ENNReal.ofReal (weight s x)) := by
  let F (a : ℝ) := fun x => ENNReal.ofReal (shift a x)
  have hm (a : ℝ) : Measurable (F a) := by unfold F shift; fun_prop
  unfold positionLaw
  rw [zero_sub, zero_add, shift_density, shift_density]
  rw [← withDensity_smul _ (hm _), ← withDensity_smul _ (hm _),
    ← withDensity_add_left (by unfold F shift; fun_prop)]
  congr 1
  funext x
  simp only [F, Pi.add_apply, Pi.smul_apply, smul_eq_mul, weight]
  rw [ENNReal.ofReal_add (mul_nonneg (by norm_num) (shift_nn _ _))
       (mul_nonneg (by norm_num) (shift_nn _ _)),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1/2),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1/2)]
  norm_num [ENNReal.ofReal_div_of_pos]

lemma shift_int (a : ℝ) : Integrable (shift a) base := by
  unfold shift
  simp only [Real.exp_sub]
  exact (integrable_exp_mul_gaussianReal _).div_const _

lemma shift_total (a : ℝ) : ∫ x, shift a x ∂base = 1 := by
  simp only [shift, Real.exp_sub]
  rw [integral_div]
  change mgf id (gaussianReal 0 1) a / _ = _
  rw [mgf_id_gaussianReal]
  simp [Real.exp_ne_zero]

lemma weight_int (s : ℝ) : Integrable (weight s) base := by
  exact ((shift_int _).const_mul _).add ((shift_int _).const_mul _)

lemma weight_total (s : ℝ) : ∫ x, weight s x ∂base = 1 := by
  unfold weight
  rw [integral_add ((shift_int _).const_mul _) ((shift_int _).const_mul _),
    integral_const_mul, integral_const_mul, shift_total, shift_total]
  norm_num

lemma shift_mul (a b x : ℝ) :
    shift a x * shift b x = Real.exp (a*b) * shift (a+b) x := by
  simp only [shift, ← Real.exp_add]
  congr 1
  ring

lemma weight_sq (s x : ℝ) :
    weight s x ^ 2 = (Real.exp (s^2/4) / 4) * (shift (-s) x + shift s x) +
      Real.exp (-(s^2/4))/2 := by
  have ha := shift_mul (-(s/2)) (-(s/2)) x
  have hb := shift_mul (s/2) (s/2) x
  have hc := shift_mul (-(s/2)) (s/2) x
  rw [show -(s/2) * -(s/2) = s^2/4 by ring, show -(s/2) + -(s/2) = -s by ring] at ha
  rw [show s/2*(s/2) = s^2/4 by ring, show s/2 + s/2 = s by ring] at hb
  rw [show -(s/2)*(s/2) = -(s^2/4) by ring, neg_add_cancel] at hc
  have h0 : shift 0 x = 1 := by simp [shift]
  rw [h0, mul_one] at hc
  unfold weight
  linear_combination ha / 4 + hb / 4 + hc / 2

lemma sq_int (s : ℝ) : Integrable (fun x => weight s x ^ 2) base := by
  simp_rw [weight_sq]
  exact (((shift_int _).add (shift_int _)).const_mul _).add (integrable_const _)

lemma sq_total (s : ℝ) : ∫ x, weight s x ^ 2 ∂base = Real.cosh (s^2/4) := by
  simp_rw [weight_sq]
  have h : Integrable (fun x => shift (-s) x + shift s x) base :=
    (shift_int _).add (shift_int _)
  rw [integral_add (h.const_mul _) (integrable_const _),
    integral_const_mul, integral_add (shift_int _) (shift_int _), shift_total,
    shift_total, integral_const, Real.cosh_eq]
  simp [measureReal_def]
  ring

end Direct

end
end PhysicsCommons.PC001422

-- DirectB

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace PhysicsCommons.PC001422
noncomputable section

namespace Direct

def reference (n : ℕ) : Measure (Positions n) :=
  Measure.pi (fun _ : Fin n => base)

instance ref_probability (n : ℕ) : IsProbabilityMeasure (reference n) := by
  unfold reference; infer_instance

def likelihood {n : ℕ} (s : ℝ) (x : Positions n) : ℝ := ∏ i, weight s (x i)

lemma likelihood_nn {n : ℕ} (s : ℝ) (x : Positions n) : 0 ≤ likelihood s x :=
  Finset.prod_nonneg fun _ _ => weight_nn _ _

lemma likelihood_int (n : ℕ) (s : ℝ) : Integrable (likelihood s) (reference n) :=
  Integrable.fintype_prod (f := fun _ : Fin n => weight s)
    (μ := fun _ => base) fun _ => weight_int s

lemma likelihood_total (n : ℕ) (s : ℝ) :
    ∫ x, likelihood s x ∂reference n = 1 := by
  unfold reference likelihood
  rw [integral_fintype_prod_eq_pow (weight s), weight_total, one_pow]

lemma likelihood_sq_int (n : ℕ) (s : ℝ) :
    Integrable (fun x => likelihood s x ^ 2) (reference n) := by
  simp only [likelihood, ← Finset.prod_pow]
  exact Integrable.fintype_prod (f := fun _ : Fin n => fun x => weight s x ^ 2)
    (μ := fun _ => base) fun _ => sq_int s

lemma likelihood_sq (n : ℕ) (s : ℝ) :
    ∫ x, likelihood s x ^ 2 ∂reference n = Real.cosh (s^2/4) ^ n := by
  unfold reference
  simp only [likelihood, ← Finset.prod_pow]
  rw [integral_fintype_prod_eq_pow (fun x => weight s x ^ 2), sq_total, Fintype.card_fin]

lemma position_set (s : ℝ) {E : Set ℝ} (hE : MeasurableSet E) :
    positionLaw 0 s E = ENNReal.ofReal (∫ x in E, weight s x ∂base) := by
  rw [weight_density, withDensity_apply _ hE]
  exact (ofReal_integral_eq_lintegral_ofReal (weight_int s).restrict
      (Filter.Eventually.of_forall (weight_nn s))).symm

lemma image_density (n : ℕ) (s : ℝ) :
    imageLaw n 0 s =
      (reference n).withDensity (fun x => ENNReal.ofReal (likelihood s x)) := by
  have : IsFiniteMeasure (positionLaw 0 s) := by
    rw [weight_density]
    exact ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (weight_int s)
        (Filter.Eventually.of_forall (weight_nn s))]
              exact ENNReal.ofReal_lt_top⟩
  unfold imageLaw
  apply Measure.pi_eq
  intro E hE
  rw [withDensity_apply _ (MeasurableSet.univ_pi hE),
      ← ofReal_integral_eq_lintegral_ofReal (likelihood_int n s).restrict
        (Filter.Eventually.of_forall (likelihood_nn s))]
  unfold reference likelihood
  rw [Measure.restrict_pi_pi,
      integral_fintype_prod_eq_prod (fun _ : Fin n => weight s),
      ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (weight_nn s))]
  exact Finset.prod_congr rfl (fun i _ => (position_set s (hE i)).symm)

lemma image_set (n : ℕ) (s : ℝ) {E : Set (Positions n)} (hE : MeasurableSet E) :
    imageLaw n 0 s E = ENNReal.ofReal (∫ x in E, likelihood s x ∂reference n) := by
  rw [image_density, withDensity_apply _ hE]
  exact (ofReal_integral_eq_lintegral_ofReal (likelihood_int n s).restrict
      (Filter.Eventually.of_forall (likelihood_nn s))).symm

end Direct

end
end PhysicsCommons.PC001422

-- AffinityTight

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace PhysicsCommons.PC001422.Direct

private lemma weight_lb (s x : ℝ) : 1-s^2/8 ≤ weight s x := by
  unfold weight shift
  linarith [Real.add_one_le_exp (-(s/2)*x - (-(s/2))^2/2),
    Real.add_one_le_exp (s/2*x - (s/2)^2/2)]

private lemma prod_exp (a b : ℝ) :
    Integrable (fun x => shift a x * shift b x) base ∧
      Real.exp (a*b) = ∫ x, shift a x * shift b x ∂base := by
  simp_rw [shift_mul]
  constructor
  · exact (shift_int _).const_mul _
  · rw [integral_const_mul, shift_total, mul_one]

private lemma exp_lower (v : ℝ) (hv : -1 ≤ v) :
    (1 + v/64)^64 ≤ Real.exp v := by
  have h : 1 + v/64 ≤ Real.exp (v/64) := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  have m := pow_le_pow_left₀ (by linarith) h 64
  rw [← Real.exp_nat_mul, show (↑(64:ℕ):ℝ) * (v/64) = v by norm_num; ring] at m
  exact m

private lemma prod_bound (s t : ℝ) (hs : s = 1/50) (ht : t = 2/25) :
    Integrable (fun x => weight s x * weight t x) base ∧
      1 + 787/10000000000 ≤ ∫ x, weight s x * weight t x ∂base := by
  let a := s/2
  let b := t/2
  have h (x : ℝ) : weight s x * weight t x = (1/4:ℝ) *
      ((shift (-a) x * shift (-b) x + shift (-a) x * shift b x) +
        (shift a x * shift (-b) x + shift a x * shift b x)) := by
    unfold weight a b
    ring
  simp_rw [h]
  obtain ⟨h1,v1⟩ := prod_exp (-a) (-b)
  obtain ⟨h2,v2⟩ := prod_exp (-a) b
  obtain ⟨h3,v3⟩ := prod_exp a (-b)
  obtain ⟨h4,v4⟩ := prod_exp a b
  constructor
  · exact ((h1.add h2).add (h3.add h4)).const_mul _
  · rw [integral_const_mul, integral_add
      (show Integrable (fun x => shift (-a) x * shift (-b) x + shift (-a) x * shift b x) base from h1.add h2)
      (show Integrable (fun x => shift a x * shift (-b) x + shift a x * shift b x) base from h3.add h4),
      integral_add h1 h2, integral_add h3 h4]
    rw [← v1, ← v2, ← v3, ← v4, neg_mul_neg, neg_mul, mul_neg]
    have hab : a*b = 1/2500 := by norm_num [a,b,hs,ht]
    rw [hab]
    have hp := exp_lower (1/2500) (by norm_num)
    have hn := exp_lower (-(1/2500)) (by norm_num)
    norm_num at hp hn
    linarith only [hp,hn]

private lemma geom_le (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    2*Real.sqrt (u*v) ≤ u+v := by
  nlinarith [Real.sq_sqrt (mul_nonneg hu hv), Real.sqrt_nonneg (u*v), sq_nonneg (u-v)]

private lemma geom_int (s t : ℝ) :
    Integrable (fun x => Real.sqrt (weight s x * weight t x)) base := by
  have h : Integrable (fun x => weight s x + weight t x) base := (weight_int _).add (weight_int _)
  refine h.mono' (by unfold weight shift; fun_prop) (ae_of_all _ ?_)
  intro x
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  linarith [geom_le _ _ (weight_nn s x) (weight_nn t x),
    Real.sqrt_nonneg (weight s x * weight t x)]

private lemma geom_lower (u v : ℝ) (hu : 999/1000 ≤ u) (hv : 999/1000 ≤ v) :
    (4*999/1000)*(u+v-2*Real.sqrt (u*v)) ≤ u^2+v^2-2*(u*v) := by
  have hu' : 0 ≤ u := by linarith
  have hv' : 0 ≤ v := by linarith
  have hs := Real.sq_sqrt (mul_nonneg hu' hv')
  have h₁ : 999/1000 ≤ Real.sqrt (u*v) := by
    nlinarith [Real.sqrt_nonneg (u*v), mul_le_mul hu hv (by norm_num) hu']
  have h₂ : 0 ≤ u+v-2*Real.sqrt (u*v) := sub_nonneg.mpr (geom_le _ _ hu' hv')
  calc
    _ ≤ (u+v+2*Real.sqrt (u*v))*(u+v-2*Real.sqrt (u*v)) :=
      mul_le_mul_of_nonneg_right (by linarith) h₂
    _ = _ := by linear_combination -4 * hs

private lemma cosh_bound (x : ℝ) (hx : x^2/2 < 1) :
    Real.cosh x ≤ 1 / (1 - x^2/2) :=
  (Real.cosh_le_exp_half_sq x).trans (Real.exp_bound_div_one_sub_of_interval (by positivity) hx)

theorem affinity : (1:ℝ)-1412/10000000000 ≤
    ∫ x, Real.sqrt (weight (1/50) x * weight (2/25) x) ∂base := by
  let s : ℝ := 1/50
  let t : ℝ := 2/25
  let c : ℝ := 4*999/1000
  obtain ⟨hprod,vl⟩ := prod_bound s t rfl rfl
  have hsum : Integrable (fun x => weight s x + weight t x) base :=
    (weight_int _).add (weight_int _)
  have hsum2 : Integrable (fun x => weight s x ^ 2 + weight t x ^ 2) base :=
    (sq_int _).add (sq_int _)
  have hleft : Integrable (fun x => weight s x + weight t x -
      2*Real.sqrt (weight s x * weight t x)) base :=
    hsum.sub ((geom_int _ _).const_mul _)
  have h := integral_mono (μ := base) (hleft.const_mul c) (hsum2.sub (hprod.const_mul 2))
    (fun x => geom_lower (weight s x) (weight t x)
      (le_trans (by norm_num [s]) (weight_lb s x)) (le_trans (by norm_num [t]) (weight_lb t x)))
  simp only [Pi.sub_apply] at h
  rw [integral_const_mul, integral_sub hsum ((geom_int s t).const_mul 2),
    integral_add (weight_int s) (weight_int t), integral_const_mul,
    weight_total, weight_total, integral_sub hsum2 (hprod.const_mul 2),
    integral_add (sq_int s) (sq_int t), integral_const_mul, sq_total, sq_total] at h
  have u := cosh_bound (s^2/4) (by norm_num [s])
  have v := cosh_bound (t^2/4) (by norm_num [t])
  unfold c s t at *
  linarith only [h, u, v, vl]

end PhysicsCommons.PC001422.Direct

-- TightA

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace PhysicsCommons.PC001422
noncomputable section

namespace Direct

lemma weight_root_int (s t : ℝ) :
    Integrable (fun x => Real.sqrt (weight s x * weight t x)) base := by
  apply ((weight_int s).add (weight_int t)).mono' (by unfold weight shift; fun_prop)
  apply Filter.Eventually.of_forall
  intro x
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Pi.add_apply]
  apply Real.sqrt_le_iff.mpr
  exact ⟨add_nonneg (weight_nn _ _) (weight_nn _ _), by
    nlinarith [sq_nonneg (weight s x), sq_nonneg (weight t x), mul_nonneg (weight_nn s x) (weight_nn t x)]⟩

lemma likelihood_root {n : ℕ} (s t : ℝ) (x : Positions n) :
    Real.sqrt (likelihood s x * likelihood t x) =
      ∏ i, Real.sqrt (weight s (x i) * weight t (x i)) := by
  unfold likelihood
  rw [← Finset.prod_mul_distrib]
  exact Real.sqrt_prod _ fun _ _ => mul_nonneg (weight_nn _ _) (weight_nn _ _)

lemma likelihood_root_int (n : ℕ) (s t : ℝ) :
    Integrable (fun x => Real.sqrt (likelihood s x * likelihood t x)) (reference n) := by
  simp only [likelihood_root]
  exact Integrable.fintype_prod
    (f := fun _ : Fin n => fun x => Real.sqrt (weight s x * weight t x))
    (μ := fun _ => base) fun _ => weight_root_int s t

lemma likelihood_root_total (n : ℕ) (s t : ℝ) :
    (∫ x, Real.sqrt (likelihood s x * likelihood t x) ∂reference n) =
      (∫ x, Real.sqrt (weight s x * weight t x) ∂base) ^ n := by
  simp only [likelihood_root, reference]
  rw [integral_fintype_prod_eq_pow (fun x => Real.sqrt (weight s x * weight t x)),
      Fintype.card_fin]

lemma likelihood_affinity {s t : ℝ}
    (h : (1:ℝ) - 1412/10000000000 ≤ ∫ x, Real.sqrt (weight s x * weight t x) ∂base) :
    (8681:ℝ)/10000 ≤
      ∫ x, Real.sqrt (likelihood s x * likelihood t x) ∂reference incidentPhotons := by
  rw [likelihood_root_total]
  rw [show incidentPhotons = 15625 * 64 by
    norm_num [incidentPhotons, centroidPhotons, sorterPhotons], pow_mul]
  have hblk : (1:ℝ) + ↑(15625:ℕ) * (-(1412/10000000000)) ≤
      (∫ x, Real.sqrt (weight s x * weight t x) ∂base)^15625 :=
    (one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ -(1412/10000000000))
      15625).trans (pow_le_pow_left₀ (by norm_num) (by rwa [← sub_eq_add_neg]) _)
  exact (show (8681:ℝ)/10000 ≤ (1 + ↑(15625:ℕ) * (-(1412/10000000000)))^64 by norm_num).trans
    (pow_le_pow_left₀ (by norm_num) hblk 64)

lemma sharp_pointwise (z w v : ℝ) (hw : 0 ≤ w) (hv : 0 ≤ v) :
    39/12500 * Real.sqrt (w*v) ≤
      w*(z-1/50)^2 + v*(z-2/25)^2 + 169/250000*(w+v) := by
  have h (x y : ℝ) :
      39/12500 * (x*y) ≤ x^2*(z-1/50)^2 + y^2*(z-2/25)^2 + 169/250000*(x^2+y^2) := by
    linear_combination sq_nonneg (x*(z-1/50)-13*y/500) + sq_nonneg (y*(z-2/25)+13*x/500)
  specialize h (Real.sqrt w) (Real.sqrt v)
  rw [Real.sq_sqrt hw, Real.sq_sqrt hv] at h
  rwa [Real.sqrt_mul hw]

end Direct

end
end PhysicsCommons.PC001422

-- TightB

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace PhysicsCommons.PC001422
noncomputable section

namespace Direct

def weightedError {n : ℕ} (f : Positions n → ℝ) (s : ℝ) (x : Positions n) : ℝ≥0∞ :=
  ENNReal.ofReal (likelihood s x * (f x - s)^2)

lemma likelihood_measurable (n : ℕ) (s : ℝ) : Measurable (likelihood (n := n) s) := by
  unfold likelihood weight shift
  fun_prop

lemma weightedError_measurable {n : ℕ} (f : Positions n → ℝ) (hf : Measurable f) (s : ℝ) :
    Measurable (weightedError f s) := by
  unfold weightedError
  have := likelihood_measurable n s
  fun_prop

lemma risk_weighted (f : Positions incidentPhotons → ℝ) (hf : Measurable f) (s : ℝ) :
    directMSE f 0 s = ∫⁻ x, weightedError f s x ∂reference incidentPhotons := by
  unfold directMSE
  rw [image_density, lintegral_withDensity_eq_lintegral_mul _
    (likelihood_measurable _ _).ennreal_ofReal (by unfold squaredError; fun_prop)]
  apply lintegral_congr
  intro x
  exact (ENNReal.ofReal_mul (likelihood_nn s x)).symm

lemma penalty_total (n : ℕ) (s t : ℝ) :
    (∫⁻ x, ENNReal.ofReal (169/250000 * (likelihood s x + likelihood t x)) ∂reference n)
      = ENNReal.ofReal ((169:ℝ)/125000) := by
  have hi := ((likelihood_int n s).add (likelihood_int n t)).const_mul (169/250000)
  simp only [Pi.add_apply] at hi
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun x =>
       mul_nonneg (by norm_num) (add_nonneg (likelihood_nn _ _) (likelihood_nn _ _)))]
  rw [integral_const_mul, integral_add (likelihood_int n s) (likelihood_int n t),
    likelihood_total, likelihood_total]
  norm_num

lemma sharp_integrated {n : ℕ} (f : Positions n → ℝ) (hf : Measurable f) :
    ENNReal.ofReal (39/12500 *
      ∫ x, Real.sqrt (likelihood (1/50) x * likelihood (2/25) x) ∂reference n) ≤
    (∫⁻ x, weightedError f (1/50) x ∂reference n) +
    (∫⁻ x, weightedError f (2/25) x ∂reference n) + ENNReal.ofReal ((169:ℝ)/125000) := by
  have h₁ := weightedError_measurable f hf (1/50)
  have h₂ := weightedError_measurable f hf (2/25)
  have h₃ : Measurable (fun x => weightedError f (1/50) x + weightedError f (2/25) x) := h₁.add h₂
  rw [← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal
        ((likelihood_root_int n (1/50) (2/25)).const_mul (39/12500))
        (Filter.Eventually.of_forall fun _ => mul_nonneg (by norm_num) (Real.sqrt_nonneg _)),
      ← penalty_total n (1/50) (2/25),
      ← lintegral_add_left h₁, ← lintegral_add_left h₃]
  apply lintegral_mono
  intro x
  have l := likelihood_nn (1/50) x
  have r := likelihood_nn (2/25) x
  have lm := mul_nonneg l (sq_nonneg (f x - 1/50))
  have rm := mul_nonneg r (sq_nonneg (f x - 2/25))
  have hp := ENNReal.ofReal_le_ofReal (sharp_pointwise (f x) _ _ l r)
  rw [ENNReal.ofReal_add (add_nonneg lm rm) (mul_nonneg (by norm_num) (add_nonneg l r)),
    ENNReal.ofReal_add lm rm] at hp
  exact hp

end Direct

end
end PhysicsCommons.PC001422

-- Tight

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
namespace PhysicsCommons.PC001422
noncomputable section

open Direct

/-- Two-endpoint lower bound with no integrability requirement on the estimator. -/
theorem sharp_lower_of_lt (estimate : Positions incidentPhotons → ℝ) (h : Measurable estimate)
    {r : ℝ} (hr : 0 ≤ r) (hl : r < 6782/10000000) :
    ∃ separation ∈ separationInterval, ENNReal.ofReal r < directMSE estimate 0 separation := by
  by_contra! hsmall
  have ha := hsmall (1/50) (by norm_num [separationInterval])
  have hb := hsmall (2/25) (by norm_num [separationInterval])
  have hsum := sharp_integrated estimate h
  rw [← risk_weighted estimate h, ← risk_weighted estimate h] at hsum
  have lower := ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (likelihood_affinity affinity)
      (by norm_num : (0:ℝ) ≤ 39/12500))
  have upper := (lower.trans hsum).trans
    (add_le_add (add_le_add ha hb) (le_refl _))
  rw [← ENNReal.ofReal_add hr hr,
      ← ENNReal.ofReal_add (add_nonneg hr hr) (by norm_num),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at upper
  linarith

theorem sharp_lower (estimate : Positions incidentPhotons → ℝ) (h : Measurable estimate) :
    ∃ separation ∈ separationInterval,
      ENNReal.ofReal ((678:ℝ)/1000000) < directMSE estimate 0 separation :=
  sharp_lower_of_lt estimate h (by norm_num) (by norm_num)

end
end PhysicsCommons.PC001422

-- Finish

open MeasureTheory
open scoped ENNReal

namespace PhysicsCommons.PC001422

theorem direct_lower (estimate : Positions incidentPhotons → ℝ) (h : Measurable estimate) :
    ∃ separation ∈ separationInterval, 25 * quantumBenchmark < directMSE estimate 0 separation := by
  have hb : 25 * quantumBenchmark = ENNReal.ofReal ((25:ℝ)*(4/1000000)) := by
    unfold quantumBenchmark incidentPhotons centroidPhotons sorterPhotons
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 25),
        ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 1000000)]
    norm_num
  rw [hb]
  exact sharp_lower_of_lt estimate h (by norm_num) (by norm_num)

end PhysicsCommons.PC001422

open PhysicsCommons.PC001422 in
/-- One estimator per calibrated transmission works throughout the scene and offset ranges.
Every ideal direct-imaging estimator exceeds the stated lower threshold on some scene. -/
theorem finitePhotonBSPADEAdvantage :
    (∀ transmission : Set.Icc (0 : ℝ) 1, (1 : ℝ) / 2 ≤ transmission.val →
      ∃ estimate : ℕ → ℝ, ∀ centroid ∈ centroidField, ∀ separation ∈ separationInterval,
        ∀ offset : ℝ, |offset| ≤ 1 / 500 →
          adaptiveMSE estimate transmission centroid separation offset ≤ 10 * quantumBenchmark) ∧
    (∀ estimate : Positions incidentPhotons → ℝ, Measurable estimate →
      ∃ separation ∈ separationInterval,
        25 * quantumBenchmark < directMSE estimate 0 separation) := by
  refine ⟨?_, direct_lower⟩
  intro η he
  refine ⟨detector η, ?_⟩
  intro c _ s hs δ hd
  exact adaptive_upper η he c s δ hs hd
