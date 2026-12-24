import Papers.WP.Proof.Spectral.Huang.Simple.SimpleKernelPointwise
import Papers.WP.Proof.Spectral.Huang.Nonsimple.ActualCoefficientMeasurability
import Papers.WP.Proof.Spectral.Huang.Simple.LeadingKernelRegularity

noncomputable section
universe u v
namespace WP.V5.Spectral.RetainedProof
open WP WP.External Finset MeasureTheory

lemma nonnegative_single_length_measurable (z ℓ:ℕ) :
    Measurable (fun x:ℝ=>carrierBoundaryLengths z (fun _ : Fin ℓ=>max 0 x)) :=
  carrier_boundary_family_measurable z ℓ _ (Measurable.of_eval (fun _=>measurable_const.max measurable_id))

lemma nonnegative_single_length_nonneg (z ℓ:ℕ)(x:ℝ) :
    ∀i,0 ≤ carrierBoundaryLengths z (fun _ : Fin ℓ=>max 0 x) i :=
  carrier_boundary_nonneg z ℓ _ (fun _=>le_max_left _ _)

lemma nonseparating_coefficient_measurable {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)(n j:ℕ) :
    Measurable (fun x:ℝ=>nonseparatingVolumeCoefficient G n j (max 0 x)) := by
  apply StronglyMeasurable.measurable
  apply inverse_coefficients_stronglyMeasurable
  intro i
  have hs:Stable (i+3-1) (n+2):=by unfold Stable;omega
  have hm:=wpVolume_comp_measurable G (i+3-1) (n+2) hs
    (fun x:ℝ=>carrierBoundaryLengths n (fun _ : Fin 2=>max 0 x))
    (nonnegative_single_length_measurable n 2) (nonnegative_single_length_nonneg n 2)
  exact (hm.div_const _).stronglyMeasurable

lemma endpoint_prefactor_measurable {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    {R n:ℕ}(e:AvailableRetainedEndpoint R n) : Measurable (fun x:ℝ=>endpointPrefactor G e (max 0 x)) := by
  have hs0:=e.val.2.property.1
  have hs:Stable e.val.2.val.1 (e.val.2.val.2+1):=by unfold Stable;omega
  have hm:=wpVolume_comp_measurable G _ _ hs
    (fun x:ℝ=>carrierBoundaryLengths (e.val.2.val.2:ℕ) (fun _ : Fin 1=>max 0 x))
    (nonnegative_single_length_measurable _ 1) (nonnegative_single_length_nonneg _ 1)
  exact measurable_const.mul hm

lemma separating_coefficient_measurable {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)(n R j:ℕ) :
    Measurable (fun x:ℝ=>separatingKernelCoefficient G n R j (max 0 x)) := by
  unfold separatingKernelCoefficient
  apply Finset.measurable_fun_sum
  intro e he
  have hp:=endpoint_prefactor_measurable G e
  have hQ:=local_shifted_coefficient_measurable G n e.val.2.val.1 (endpointDeficit e)
    (n-e.val.2.val.2) 1 (fun x:ℝ=>fun _ : Fin 1=>max 0 x)
    (Measurable.of_eval (fun _=>measurable_const.max measurable_id)) (fun x i=>le_max_left _ _)
    (j-endpointDeficit e)
  split_ifs
  · exact hp.mul (measurable_const.mul hQ)
  · exact hp.mul measurable_const

lemma simple_coefficient_measurable {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)(n R j:ℕ) :
    Measurable (fun x:ℝ=>simpleVolumeCoefficient G n R j (max 0 x)) :=
  (nonseparating_coefficient_measurable G n j).add (separating_coefficient_measurable G n R j)

lemma simple_volume_kernel_measurable_of_child_stable {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    (g n : ℕ) (hst : Stable (g - 1) (n + 2)) :
    Measurable (fun x : ℝ => simpleVolumeKernel G g n (max 0 x)) := by
  have hnonsep:=wpVolume_comp_measurable G (g-1) (n+2) hst
    (fun x:ℝ=>carrierBoundaryLengths n (fun _ : Fin 2=>max 0 x))
    (nonnegative_single_length_measurable n 2) (nonnegative_single_length_nonneg n 2)
  have hsep:Measurable (fun x:ℝ=>orderedSeparatingTail G g n 0 (max 0 x)):=by
    unfold orderedSeparatingTail
    apply Finset.measurable_fun_sum
    intro q hq
    have hl:=q.property.1
    have hr:=q.property.2
    have hsl:Stable q.val.1 (q.val.2+1):=by unfold Stable;omega
    have hsr:Stable (g-q.val.1) (n-q.val.2+1):=by unfold Stable;omega
    have hleft:=wpVolume_comp_measurable G _ _ hsl
      (fun x:ℝ=>carrierBoundaryLengths (q.val.2:ℕ) (fun _ : Fin 1=>max 0 x))
      (nonnegative_single_length_measurable _ 1) (nonnegative_single_length_nonneg _ 1)
    have hright:=wpVolume_comp_measurable G _ _ hsr
      (fun x:ℝ=>carrierBoundaryLengths (n-q.val.2) (fun _ : Fin 1=>max 0 x))
      (nonnegative_single_length_measurable _ 1) (nonnegative_single_length_nonneg _ 1)
    simp only [Nat.zero_le,ite_eq_left]
    exact (measurable_const.mul (hleft.mul hright)).div_const _
  exact (hnonsep.div_const _).add hsep

lemma simple_volume_kernel_measurable {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (g n : ℕ) (hg : 3 ≤ g) :
    Measurable (fun x : ℝ => simpleVolumeKernel G g n (max 0 x)) :=
  simple_volume_kernel_measurable_of_child_stable G g n (by unfold Stable; omega)

end WP.V5.Spectral.RetainedProof
