import Papers.WP.Proof.Spectral.Huang.Nonsimple.ActualCoefficientMeasurability
import Papers.WP.Proof.Spectral.Huang.LocalRecords.RetainedKernelExpansion

noncomputable section
universe u v
namespace WP.V5.Spectral.RetainedProof
open WP WP.External Finset MeasureTheory
attribute [local instance] Classical.propDecidable

variable {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
  {Y:Type*}[MeasurableSpace Y]{k:ℕ}(p:CarrierPattern k)
  (x:Y→Fin k→ℝ)(hx:Measurable x)(hpos:∀y i,0 ≤ x y i)

include hx

lemma block_family_measurable (B:p.Block) : Measurable (fun y=>blockLengths B (x y)) := by
  apply Measurable.of_eval
  intro i
  exact (measurable_pi_apply (B.val.orderEmbOfFin rfl i)).comp hx

lemma jacobian_comp_measurable : Measurable (fun y=>p.jacobian (x y)) := by
  unfold CarrierPattern.jacobian
  have hi (i:Fin k) : Measurable (fun y=>x y i) := (measurable_pi_apply i).comp hx
  fun_prop

include hpos

lemma boundary_volume_comp_measurable (h a:ℕ)(hs:Stable h (a+k)) :
    Measurable (fun y=>wpVolume G h (a+k) (carrierBoundaryLengths a (x y))) :=
  wpVolume_comp_measurable G h (a+k) hs _ (carrier_boundary_family_measurable a k x hx)
    (fun y=>carrier_boundary_nonneg a k (x y) (hpos y))

lemma small_volume_comp_measurable {h a R:ℕ}(r:RetainedRecord p h a R)
    (B:p.Block)(hB:B≠r.val.star) : Measurable (fun y=>smallVolume G r B (x y)) := by
  have hst := r.property.2.2.1 B hB
  have hs : Stable (r.val.genus B) (r.val.cusps B+B.val.card) := by unfold Stable;omega
  exact wpVolume_comp_measurable G _ _ hs _
    (carrier_boundary_family_measurable _ _ _ (block_family_measurable p x hx B))
    (fun y=>carrier_boundary_nonneg _ _ _ (fun i=>hpos y _))

lemma record_prefactor_comp_measurable {h a R:ℕ}(r:RetainedRecord p h a R)(n:ℕ)
    (hs:Stable h (a+k)) : Measurable (fun y=>recordPrefactor G r n (x y)) := by
  have hc := boundary_volume_comp_measurable G x hx hpos h a hs
  have hv : Measurable (fun y=>∏B∈univ.erase r.val.star,smallVolume G r B (x y)) :=
    Finset.measurable_fun_prod _ (fun B hB=>
      small_volume_comp_measurable G p x hx hpos r B (mem_erase.mp hB).1)
  unfold recordPrefactor
  exact (measurable_const.mul hc).mul hv

lemma retained_kernel_coefficient_comp_measurable (n h a R j:ℕ)(hs:Stable h (a+k)) :
    Measurable (fun y=>retainedKernelCoefficient G p n h a R j (x y)) := by
  unfold retainedKernelCoefficient
  apply Finset.measurable_fun_sum
  intro r hr
  have hp := record_prefactor_comp_measurable G p x hx hpos r.val n hs
  have hj := jacobian_comp_measurable p x hx
  have hQ := local_shifted_coefficient_measurable G n (r.val.val.shift h)
    (r.val.val.deficit h a) (n-r.val.val.outside a) r.val.val.star.val.card
    (fun y=>blockLengths r.val.val.star (x y)) (block_family_measurable p x hx r.val.val.star)
    (fun y i=>hpos y _) (j-r.val.val.deficit h a)
  split_ifs
  · exact (hj.mul hp).mul (measurable_const.mul hQ)
  · exact (hj.mul hp).mul measurable_const

lemma actual_carrier_kernel_comp_measurable (g n h a:ℕ)(hs:Stable h (a+k)) :
    Measurable (fun y=>actualCarrierKernel G p g n h a (x y)) := by
  have hc := boundary_volume_comp_measurable G x hx hpos h a hs
  have hj := jacobian_comp_measurable p x hx
  unfold actualCarrierKernel
  apply Finset.measurable_fun_sum
  intro q hq
  have hvol (B:p.Block) : Measurable (fun y=>wpVolume G (q.genus B)
      (q.cusps B+B.val.card) (complementaryBoundaryLengths q B (x y))) := by
    have hst := q.property.2.2 B
    change 3 ≤ 2*q.genus B+q.cusps B+B.val.card at hst
    have hstable : Stable (q.genus B) (q.cusps B+B.val.card) := by unfold Stable;omega
    exact wpVolume_comp_measurable G _ _ hstable _
      (carrier_boundary_family_measurable _ _ _ (block_family_measurable p x hx B))
      (fun y=>carrier_boundary_nonneg _ _ _ (fun i=>hpos y _))
  have hp : Measurable (fun y=>∏B:p.Block,wpVolume G (q.genus B)
      (q.cusps B+B.val.card) (complementaryBoundaryLengths q B (x y))) :=
    Finset.measurable_fun_prod _ (fun B _=>hvol B)
  exact hj.mul ((measurable_const.mul (hc.mul hp)).div_const _)

end WP.V5.Spectral.RetainedProof
