import Papers.WP.Proof.Local.ActualCompleteKernelMean.Exact
import Papers.WP.Proof.Combinatorics.LeadingLimit.Complete

/-! Genus-dependent partitions of the exact one-carrier allocation formula
in (W.7). The original cusp multinomial, root fibre and Jacobian are retained. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0

universe u v
open scoped Classical BigOperators
namespace WP.V5.Local.FiniteDensityLaw
open WP.External WP.Critical WP.V5.Local WP.V5.Local.TupleIntegral
open WP.V5.SourceSlotRealization WP.V5.PatternComplete WP.V5.ExteriorSource
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedNonleading WP.V5.Stage1.ProfileNonleading
open WP.V5.Spectral WP.V5.RootFunctional WP.V5.RawFibre WP.V5.GenuineChildCut
open WP.V5.RootRegularity

variable {k : ℕ} (p : SlotPattern k)
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
variable (g n h a : ℕ) (hr : WP.Stable h (a+k))

/-- A genus weight is constant across each fibre of original cusp labelings.
Summing over that fibre produces exactly its original cusp multinomial. -/
theorem original_weighted_allocation_kernel
    (w : (Fin (Fintype.card (Vertex p)) → ℕ) → ℝ)
    (y : PositiveLengths (Fintype.card p.Edge)) :
    let _ : Finite (ExteriorAllocation p g n h a) := finiteExteriorAllocation p g n h a hr
    let _ : Fintype (ExteriorAllocation p g n h a) := Fintype.ofFinite _
    (∑ gen ∈ completeGenusFamily (Fintype.card p.Edge) {root p} (fun _ => h) g,
       w gen * rootCuspKernel P G (skeleton p) {root p} (fun _ => a) gen n y.val) =
      ∑ E : ExteriorAllocation p g n h a,
        w ((exteriorAllocationEquiv p g n h a hr).symm E).val.1 *
          (wpVolume G h (a+k) (carrierBoundaryLengths a (sourceRootLengths p y).val) *
            exteriorWeight (G := G) p g h a E y) := by
  dsimp only
  let _ : Finite (ExteriorAllocation p g n h a) := finiteExteriorAllocation p g n h a hr
  let _ : Fintype (ExteriorAllocation p g n h a) := Fintype.ofFinite _
  let _ : Fintype (ActualLabels p g n h a) := Fintype.ofFinite _
  let _ : Fintype (VertexAllocation p g n h a) := Fintype.ofFinite _
  let Ψ := fun gen (sigma : Fin n → Fin (Fintype.card (Vertex p))) => w gen * ((skeleton p).cutData gen sigma).volumeProduct G y.val
  calc
    _ = ∑ gen ∈ completeGenusFamily (Fintype.card p.Edge) {root p} (fun _ => h) g,
       ∑ sigma : Fin n → Fin (Fintype.card (Vertex p)),
         if cutCuspHistogram sigma (root p) = a ∧
            (∀ v, WP.Stable (gen v) ((skeleton p).degree v + cutCuspHistogram sigma v))
         then Ψ gen sigma else 0 := by
      apply Finset.sum_congr rfl
      intro gen _
      unfold rootCuspKernel
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro sigma _
      simp only [native_allocation_condition p gen sigma a]
      split_ifs <;> simp [Ψ]
    _ = ∑ z : ActualLabels p g n h a, Ψ z.val.1.val z.val.2 :=
      complete_sum_eq_actual_labels p g n h a Ψ
    _ = ∑ z : VertexAllocation p g n h a, ∑ sigma : HistogramLabels p g n h a z,
        Ψ z.val.1 sigma.val :=
      actual_labels_sum_eq_vertex_fibres p g n h a Ψ
    _ = ∑ z : VertexAllocation p g n h a,
        w z.val.1 *
          (wpVolume G h (a+k) (carrierBoundaryLengths a (sourceRootLengths p y).val) *
            exteriorWeight (G := G) p g h a ((exteriorAllocationEquiv p g n h a hr) z) y) := by
      apply Finset.sum_congr rfl
      intro z _
      dsimp only [Ψ]
      rw [← Finset.mul_sum, vertex_histogram_volume_sum p G g h a hr]
      rfl
    _ = _ := by
      symm
      rw [← (exteriorAllocationEquiv p g n h a hr).sum_comp]
      simp only [Equiv.symm_apply_apply]

/-- The original nonleading portion of the exterior allocation sum. -/
def nonleadingExteriorKernel
    (F : FibreFamily G) (y : PositiveLengths (Fintype.card p.Edge))
    (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j) : ℝ :=
  let _ : Finite (ExteriorAllocation p g n h a) := finiteExteriorAllocation p g n h a hr
  let _ : Fintype (ExteriorAllocation p g n h a) := Fintype.ofFinite _
  rootIntegralAt p F h a hr y R hR j hj f * (∏ e, y.val e) *
    ∑ E : ExteriorAllocation p g n h a,
      if OriginalLeading (skeleton p) {root p} (fun _ => h)
          ((exteriorAllocationEquiv p g n h a hr).symm E).val.1 then 0
      else exteriorWeight (G := G) p g h a E y / cuspVolume G g n

/-- The nonleading portion of the real WP fibre owns the identical
genus filter as the numerical bound in Proposition W.4. -/
theorem original_nonleading_density_eq
    (F : FibreFamily G) (y : PositiveLengths (Fintype.card p.Edge))
    (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j) :
    nonleadingExteriorKernel p g n h a hr F y R hR j hj f =
      (rootIntegralAt p F h a hr y R hR j hj f /
        wpVolume G h (a+k) (carrierBoundaryLengths a (sourceRootLengths p y).val)) *
      (∏ e, y.val e) *
      (nonleadingKernel (G := G) (skeleton p) {root p} (fun _ => h) (fun _ => a)
        y.val (g := g) (n := n) / cuspVolume G g n) := by
  let _ : Finite (ExteriorAllocation p g n h a) := finiteExteriorAllocation p g n h a hr
  let _ : Fintype (ExteriorAllocation p g n h a) := Fintype.ofFinite _
  let w := fun gen =>
    if OriginalLeading (skeleton p) {root p} (fun _ => h) gen then (0 : ℝ) else 1
  have hw := original_weighted_allocation_kernel (G := G) p g n h a hr w y
  have hK :
      nonleadingKernel (G := G) (skeleton p) {root p} (fun _ => h) (fun _ => a)
        y.val (g := g) (n := n) =
        ∑ E : ExteriorAllocation p g n h a,
          if OriginalLeading (skeleton p) {root p} (fun _ => h)
              ((exteriorAllocationEquiv p g n h a hr).symm E).val.1 then 0
          else wpVolume G h (a+k) (carrierBoundaryLengths a (sourceRootLengths p y).val) *
              exteriorWeight (G := G) p g h a E y := by
    simpa only [w, nonleadingKernel, nonleadingGenusFamily, Finset.sum_filter,
      ite_not, ite_mul, zero_mul, one_mul] using hw
  have hpos := actual_root_volume_positive (G := G) h a k hr (WP.V5.ExteriorSeries.positive_slots p)
    (sourceRootLengths p y).val (sourceRootLengths p y).property
  unfold nonleadingExteriorKernel
  rw [hK, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro E _
  split_ifs
  · simp only [mul_zero, zero_div]
  · field_simp [ne_of_gt hpos]

/-- The leading portion of the same complete original exterior allocation sum. -/
def leadingExteriorKernel
    (F : FibreFamily G) (y : PositiveLengths (Fintype.card p.Edge))
    (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j) : ℝ :=
  let _ : Finite (ExteriorAllocation p g n h a) := finiteExteriorAllocation p g n h a hr
  let _ : Fintype (ExteriorAllocation p g n h a) := Fintype.ofFinite _
  rootIntegralAt p F h a hr y R hR j hj f * (∏ e, y.val e) *
    ∑ E : ExteriorAllocation p g n h a,
      if OriginalLeading (skeleton p) {root p} (fun _ => h)
          ((exteriorAllocationEquiv p g n h a hr).symm E).val.1 then
        exteriorWeight (G := G) p g h a E y / cuspVolume G g n
      else 0

open WP.V5.SourceLabels

/-- When the genus filter is inserted, each original exterior term still
has the same signed WP integral, cusp multinomial and physical Jacobian. -/
theorem original_nonleading_kernel_eq_sum
    (F : FibreFamily G) (y : PositiveLengths (Fintype.card p.Edge))
    (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j) :
    let _ : Finite (ExteriorAllocation p g n h a) := finiteExteriorAllocation p g n h a hr
    let _ : Fintype (ExteriorAllocation p g n h a) := Fintype.ofFinite _
    nonleadingExteriorKernel p g n h a hr F y R hR j hj f =
      (∑ E : ExteriorAllocation p g n h a,
        if OriginalLeading (skeleton p) {root p} (fun _ => h)
            ((exteriorAllocationEquiv p g n h a hr).symm E).val.1 then 0
        else exteriorPhysicalKernel p F g h a hr E y R hR j hj f) / cuspVolume G g n := by
  dsimp only
  unfold nonleadingExteriorKernel
  rw [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro E _
  split_ifs
  · simp
  · unfold exteriorPhysicalKernel sourceAllocationKernel rootIntegralAt exteriorWeight
    ring

/-- The original physical density splits without loss or multiplicity. -/
theorem original_exterior_kernel_partition
    (F : FibreFamily G) (y : PositiveLengths (Fintype.card p.Edge))
    (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j) :
    literalExteriorKernel (n := n) p F g h a hr y R hR j hj f =
      leadingExteriorKernel p g n h a hr F y R hR j hj f +
        nonleadingExteriorKernel p g n h a hr F y R hR j hj f := by
  unfold literalExteriorKernel leadingExteriorKernel nonleadingExteriorKernel
  dsimp only
  rw [← mul_add, ← Finset.sum_add_distrib]
  apply congrArg (fun t : ℝ => (rootIntegralAt p F h a hr y R hR j hj f * (∏ e, y.val e)) * t)
  apply Finset.sum_congr rfl
  intro E _
  split_ifs <;> simp

end WP.V5.Local.FiniteDensityLaw
