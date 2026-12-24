import Papers.WP.Proof.Spectral.Huang.Classical.LocalShiftedVolume
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

noncomputable section
universe u v
namespace WP.V5.Spectral.RetainedProof
open WP WP.External MeasureTheory Filter Finset

/-- Borel measurability of literal inverse-limit coefficients. This includes
nonconvergent parameter values by Mathlib's genuine measurable limUnder theorem;
no expansion or coefficient regularity is a premise. -/
theorem inverse_coefficients_stronglyMeasurable {Y:Type*}[MeasurableSpace Y]
    (F:ℕ→Y→ℝ)(scale:ℕ→ℝ)(hF:∀i,StronglyMeasurable (F i))(j:ℕ) :
    StronglyMeasurable (fun x=>WP.HigherOrder.inverseLimitCoefficient (fun i=>F i x) scale j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have hp (k:Fin j) : StronglyMeasurable
        (fun x=>WP.HigherOrder.inverseLimitCoefficient (fun i=>F i x) scale k) := ih k k.isLt
    have hs (i:ℕ) : StronglyMeasurable (fun x=>(scale i)^j*(F i x-
        ∑k:Fin j,WP.HigherOrder.inverseLimitCoefficient (fun i=>F i x) scale k/(scale i)^(k:ℕ))) := by
      have hsum : StronglyMeasurable (fun x=>
          ∑k:Fin j,WP.HigherOrder.inverseLimitCoefficient (fun i=>F i x) scale k/(scale i)^(k:ℕ)) :=
        Finset.stronglyMeasurable_fun_sum univ (fun k _=>
          ((hp k).measurable.div_const _).stronglyMeasurable)
      exact stronglyMeasurable_const.mul ((hF i).sub hsum)
    have he : (fun x=>WP.HigherOrder.inverseLimitCoefficient (fun i=>F i x) scale j)=
        (fun x=>limUnder atTop (fun i=>(scale i)^j*(F i x-
          ∑k:Fin j,WP.HigherOrder.inverseLimitCoefficient (fun i=>F i x) scale k/(scale i)^(k:ℕ)))) := by
      funext x
      exact WP.HigherOrder.inverseLimitCoefficient_eq _ _ _
    rw [he]
    exact StronglyMeasurable.limUnder hs

/-- The actual WP volume on any measurable nonnegative length family is Borel,
by the given cohomological volume polynomial. No regularity of G at negative
boundary lengths is asserted. -/
theorem wpVolume_comp_measurable {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    {Y:Type*}[MeasurableSpace Y](g n:ℕ)(hs:Stable g n)(L:Y→Fin n→ℝ)
    (hL:Measurable L)(hpos:∀y i,0 ≤ L y i) : Measurable (fun y=>wpVolume G g n (L y)) := by
  have he : (fun y=>wpVolume G g n (L y)) =
      (fun y=>∑d∈degreeTuples g n,geometricBracket (G.classes g n) d*
        ∏i,L y i^(2*d i)/((4:ℝ)^(d i)*(2*d i+1).factorial)) := by
    funext y
    exact G.volume_polynomial g n (L y) hs (hpos y)
  rw [he]
  have hi (i:Fin n) : Measurable (fun y=>L y i) := (measurable_pi_apply i).comp hL
  fun_prop

lemma carrier_boundary_family_measurable {Y:Type*}[MeasurableSpace Y](z ℓ:ℕ)
    (x:Y→Fin ℓ→ℝ)(hx:Measurable x) :
    Measurable (fun y=>carrierBoundaryLengths z (x y)) := by
  apply Measurable.of_eval
  intro i
  induction i using Fin.addCases with
  | left i =>
    simp only [carrierBoundaryLengths,Fin.append_left]
    exact measurable_const
  | right i =>
    simp only [carrierBoundaryLengths,Fin.append_right]
    exact (measurable_pi_apply i).comp hx

lemma carrier_boundary_nonneg (z ℓ:ℕ)(x:Fin ℓ→ℝ)(hx:∀i,0 ≤ x i) :
    ∀i,0 ≤ carrierBoundaryLengths z x i := by
  intro i
  induction i using Fin.addCases with
  | left i => simp only [carrierBoundaryLengths,Fin.append_left,le_refl]
  | right i => simpa only [carrierBoundaryLengths,Fin.append_right] using hx i

/-- Every local coefficient used by actual retained records is a Borel function
on a measurable physical boundary family. Genus i+H0+3 has stable numerator at
every i, so no unproved continuity or bad finite-prefix hypothesis is needed. -/
theorem local_shifted_coefficient_measurable {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    {Y:Type*}[MeasurableSpace Y](n H₀ δ z ℓ:ℕ)(x:Y→Fin ℓ→ℝ)
    (hx:Measurable x)(hpos:∀y i,0 ≤ x y i)(j:ℕ) :
    Measurable (fun y=>localShiftedCoefficient G n H₀ δ z ℓ (x y) j) := by
  apply StronglyMeasurable.measurable
  apply inverse_coefficients_stronglyMeasurable
  intro i
  have hg : Stable (i+H₀+3-H₀) (z+ℓ) := by unfold Stable;omega
  have hv := wpVolume_comp_measurable G (i+H₀+3-H₀) (z+ℓ) hg
    (fun y=>carrierBoundaryLengths z (x y)) (carrier_boundary_family_measurable z ℓ x hx)
    (fun y=>carrier_boundary_nonneg z ℓ (x y) (hpos y))
  change StronglyMeasurable (fun y=>(8*Real.pi^2)^δ*((i+H₀+3:ℕ):ℝ)^δ*
    (wpVolume G (i+H₀+3-H₀) (z+ℓ) (carrierBoundaryLengths z (x y))/cuspVolume G (i+H₀+3) n))
  exact (measurable_const.mul (hv.div_const _)).stronglyMeasurable

end WP.V5.Spectral.RetainedProof
