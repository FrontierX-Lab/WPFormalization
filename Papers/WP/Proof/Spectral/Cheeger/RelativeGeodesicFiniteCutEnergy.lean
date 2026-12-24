import Papers.WP.Proof.Geometry.ActualDomainInjectiveCell.ActualDomainInjectiveCell
import Papers.WP.Proof.Geometry.ActualDomainWeakEnergy.DomainWeakEnergy
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicFiniteCutSlope
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicSlopeMeasurable

/-! The Borel transversal of the actual bordered quotient transports
the pointwise slope formula to the canonical Neumann weak energy. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Spectral.RelativeGeodesic

open Set MeasureTheory
open WP.Analysis.MetricRelaxation
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open scoped UpperHalfPlane MatrixGroups ENNReal

/-- The injective transversal restricted to the original invariant domain
carries its full canonical area under the domain quotient projection. -/
theorem domain_projection_measurePreserving
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C) (p₀ : C) :
    MeasurePreserving (projection Γ C p₀)
      (volume.restrict (OrbitSurface.fundamentalDomain Γ ∩ C)) (canonicalArea Γ C) := by
  have hsurj : projection Γ C p₀ '' (OrbitSurface.fundamentalDomain Γ ∩ C) = univ := by
    apply eq_univ_of_forall
    intro p
    have hp : p.val ∈ OrbitSurface.projection Γ '' OrbitSurface.fundamentalDomain Γ := by
      rw [OrbitSurface.image_fundamentalDomain Γ]
      exact mem_univ _
    obtain ⟨x, hx, hxp⟩ := hp
    have hxC : x ∈ C := by
      rw [← preimage_imageDomain Γ C hInv]
      change OrbitSurface.projection Γ x ∈ imageDomain Γ C
      rw [hxp]
      exact p.property
    refine ⟨x, ⟨hx, hxC⟩, Subtype.ext ?_⟩
    rw [projection_val_of_mem Γ C p₀ x hxC]
    exact hxp
  have hpres := actual_domain_projection_injective_piece Γ C hInv hc p₀
    ((OrbitSurface.measurable_fundamentalDomain Γ).inter hc.measurableSet)
    inter_subset_right ((OrbitSurface.injOn_fundamentalDomain Γ).mono inter_subset_left)
  rwa [hsurj, Measure.restrict_univ] at hpres

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (cuts : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ cuts, InjOn
    (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ cuts, ∀ d ∈ cuts, c ≠ d →
    Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (base : ℍ) (hbase : base ∈ cutOpen Δ cuts)

/-- Integration of the slope square on the actual cut quotient gives the
original weak energy for continuous real functions with C¹ interior lifts. -/
theorem finiteCut_lintegral_localSlope_sq_eq_weakEnergy
    (f : Space (pieceGroup Δ cuts base) (pieceDomain Δ cuts base) → ℝ)
    (hfC : Continuous f)
    (hsmooth : ContDiffOn ℝ 1 (domainPlaneLift (pieceGroup Δ cuts base)
      (pieceDomain Δ cuts base) (pieceDomain_interior_nonempty Δ cuts base hbase)
      (fun p => (f p : ℂ))) (planeInterior (pieceDomain Δ cuts base))) :
    (∫⁻ p, localSlope f p ^ 2
      ∂(finiteCutQuotientSurface Δ hf cuts hs hd base hbase).area) =
      domainWeakEnergy (pieceGroup Δ cuts base) (pieceDomain Δ cuts base)
        (pieceDomain_interior_nonempty Δ cuts base hbase) (fun p => (f p : ℂ)) := by
  let Γ := pieceGroup Δ cuts base
  let C := pieceDomain Δ cuts base
  let hI := pieceDomain_interior_nonempty Δ cuts base hbase
  let U := domainPlaneLift Γ C hI (fun p => (f p : ℂ))
  let D := OrbitSurface.fundamentalDomain Γ ∩ C
  let q := projection Γ C (basePoint C hI)
  have hInv : Invariant Γ C := pieceDomain_invariant Δ cuts base
  have hclosed : IsClosed C := pieceDomain_closed Δ cuts base
  have hgeo : LocallyGeodesicBoundary C :=
    pieceDomain_locallyGeodesicBoundary Δ cuts hs hd base hbase
  let gx : Plane → ℂ := fun p => fderiv ℝ U p (1, 0)
  let gy : Plane → ℂ := fun p => fderiv ℝ U p (0, 1)
  have hw : WeakGradientOn (planeInterior C) U gx gy :=
    weakGradientOn_of_C1 (planeInterior_isOpen C) U hsmooth
  rw [domainWeakEnergy_eq_gradientEnergy Γ C hI hclosed hgeo hw]
  change (∫⁻ p : Space Γ C, localSlope f p ^ 2 ∂canonicalArea Γ C) =
    domainGradientEnergy Γ C gx gy
  have hpres : MeasurePreserving q (volume.restrict D) (canonicalArea Γ C) :=
    domain_projection_measurePreserving Γ C hInv hclosed (basePoint C hI)
  have hmeas : Measurable (fun p => localSlope f p ^ (2 : ℕ)) :=
    (measurable_localSlope_of_continuous f hfC).pow_const 2
  rw [← hpres.lintegral_comp hmeas]
  have hmem : ∀ᵐ z ∂(volume.restrict D), z ∈ D :=
    ae_restrict_mem ((OrbitSurface.measurable_fundamentalDomain Γ).inter hclosed.measurableSet)
  have hfrontier := measure_eq_zero_iff_ae_notMem.mp
    (pieceDomain_frontier_volume_zero Δ cuts base hbase)
  have hlocal := finiteCut_localSlope_sq_eq_weakGradient Δ hf cuts hs hd base hbase f hsmooth hw
  unfold domainGradientEnergy
  apply lintegral_congr_ae
  filter_upwards [hmem, ae_restrict_of_ae hfrontier, ae_restrict_of_ae hlocal]
    with z hzD hzF hzlocal
  have hzC : z ∈ C := hzD.2
  have hzI : z ∈ interior C := by
    by_contra h
    exact hzF ⟨subset_closure hzC, h⟩
  exact hzlocal hzI

end WP.Spectral.RelativeGeodesic
