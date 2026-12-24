import Papers.WP.Proof.Geometry.ActualFiniteCutEvenJointMaps
import Papers.WP.Proof.Geometry.ActualEvenCanonicalArea
import Papers.WP.Proof.Geometry.ActualFiniteCutMetricDoubleStructure
import Papers.WP.Proof.Geometry.ActualCutRestrictionH1.ActualCutWeakRestriction
import Papers.WP.Proof.Geometry.ActualStarHarmonicTrial.ActualWholeWeakDensity
import Papers.WP.Proof.Geometry.ActualFermiNeumann.ApprovedDictionaries

/-! Restriction of actual compact smooth functions and strong L² limits from
the canonical even complete double to the original finite cut. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.Geometry.HyperbolicModel.FiniteCut

open ConvexDomain PrimitiveAxisBridge
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Task2.CriticalMoving

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "E" => finiteCutEvenGroup Δ F z hz
local notation "hI" => pieceDomain_interior_nonempty Δ F z hz
local notation "ι" => finiteCutEvenIncludePoint Δ hf F hs hd z hz
local notation "A" => canonicalArea Γ C

/-- The actual isometric inclusion preserves the entire original area onto
the restriction of canonical double area to its own image. -/
theorem finiteCutEvenIncludePoint_measurePreserving :
    letI := finiteCutEven_discrete Δ F hs hd z hz
    letI := finiteCutEven_free Δ F hs hd z hz
    MeasurePreserving ι A ((OrbitSurface.area E).restrict (range ι)) := by
  let := finiteCutEven_discrete Δ F hs hd z hz
  let := finiteCutEven_free Δ F hs hd z hz
  refine ⟨(finiteCutEvenIncludePoint_isometry Δ hf F hs hd z hz).continuous.measurable, ?_⟩
  let ho := finiteCutEvenBase Δ F z hz
  exact wallOrbitMap_area_map Γ C z ho (pieceDomain_invariant Δ F z)
    (pieceDomain_closed Δ F z) (pieceDomain_geodesicallyConvex Δ F z)
    (pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz) 1
    (wallGeneratedGroup Γ C z ho).one_mem

/-- Finite-cut restriction preserves compact support because the actual
embedding is isometric and its source is complete. -/
theorem finiteCutEven_compactSupport_restrict {f : OrbitSurface E → ℂ}
    (hfSupport : HasCompactSupport f) : HasCompactSupport (f ∘ ι) := by
  let : ProperSpace (finiteCutQuotientSurface Δ hf F hs hd z hz).Point :=
    finiteCutPoint_proper Δ F z
  have hι := (finiteCutEvenIncludePoint_isometry Δ hf F hs hd z hz).isClosedEmbedding
  apply HasCompactSupport.of_support_subset_isCompact (hι.isCompact_preimage hfSupport)
  intro x hx
  exact subset_tsupport f hx

/-- On the entire weak-test domain the restricted lift is the literal
upstairs lift of the function on the canonical double. -/
theorem finiteCutEven_domainPlaneLift_eq (f : OrbitSurface E → ℂ) :
    EqOn (domainPlaneLift Γ C hI (f ∘ ι)) (planeLift E f) (planeInterior C) := by
  rintro p ⟨hp, hpC⟩
  simp only [domainPlaneLift, planeLift, ActualPDE.zeroExtendedLift, dite_eq_left hp,
    Function.comp_apply]
  have h := finiteCutEvenIncludePoint_project Δ hf F hs hd z hz ⟨⟨p.1, p.2⟩, hp⟩
    (interior_subset hpC)
  exact congrArg f h

/-- This provides the `C¹` interior lifts of genuine compactly supported
approximants restricted from the actual even double. -/
theorem finiteCutEven_restrict_compact_C1 :
    letI := finiteCutEven_discrete Δ F hs hd z hz
    letI := finiteCutEven_free Δ F hs hd z hz
    ∀ (f : OrbitSurface E → ℂ), ActualPDE.IsSmoothSquareIntegrable E f →
      HasCompactSupport f →
      HasCompactSupport (f ∘ ι) ∧ MemLp (f ∘ ι) 2 A ∧
        ContDiffOn ℝ 1 (domainPlaneLift Γ C hI (f ∘ ι)) (planeInterior C) := by
  let := finiteCutEven_discrete Δ F hs hd z hz
  let := finiteCutEven_free Δ F hs hd z hz
  intro f hSmooth hSupport
  have hmp := finiteCutEvenIncludePoint_measurePreserving Δ hf F hs hd z hz
  exact ⟨finiteCutEven_compactSupport_restrict Δ hf F hs hd z hz hSupport,
    (hSmooth.2.mono_measure Measure.restrict_le_self).comp_measurePreserving hmp,
    ((actual_smooth_plane_C1 E f hSmooth).mono fun _ hp => hp.1).congr
      (finiteCutEven_domainPlaneLift_eq Δ hf F hs hd z hz f)⟩

/-- Restriction contracts the true area L² error on the actual finite cut. -/
theorem finiteCutEven_restrict_eLpNorm_le :
    letI := finiteCutEven_discrete Δ F hs hd z hz
    letI := finiteCutEven_free Δ F hs hd z hz
    ∀ (f : OrbitSurface E → ℂ), AEStronglyMeasurable f (OrbitSurface.area E) →
      eLpNorm (f ∘ ι) 2 A ≤ eLpNorm f 2 (OrbitSurface.area E) := by
  let := finiteCutEven_discrete Δ F hs hd z hz
  let := finiteCutEven_free Δ F hs hd z hz
  intro f h
  rw [eLpNorm_comp_measurePreserving (h.mono_measure Measure.restrict_le_self)
    (finiteCutEvenIncludePoint_measurePreserving Δ hf F hs hd z hz)]
  exact eLpNorm_mono_measure f Measure.restrict_le_self

include hf in
/-- The original finite-cut gradient energy of a restricted weak gradient
is bounded by its actual complete-double energy. The old fundamental
slice injects in the double, so it only charges part of the double form. -/
theorem finiteCutEven_restrict_gradientEnergy_le :
    letI := finiteCutEven_discrete Δ F hs hd z hz
    letI := finiteCutEven_free Δ F hs hd z hz
    ∀ (u : OrbitSurface E → ℂ) (gx gy : Plane → ℂ), IsWeakGradient E u gx gy →
      domainGradientEnergy Γ C gx gy ≤ gradientEnergy E gx gy := by
  let := finiteCutEven_discrete Δ F hs hd z hz
  let := finiteCutEven_free Δ F hs hd z hz
  intro u gx gy hw
  let S := OrbitSurface.fundamentalDomain Γ ∩ C
  have hS : MeasurableSet S :=
    (OrbitSurface.measurable_fundamentalDomain Γ).inter (pieceDomain_closed Δ F z).measurableSet
  have hinj : InjOn (OrbitSurface.projection E) S := by
    intro x hx y hy hxy
    have hι := (finiteCutEvenIncludePoint_isometry Δ hf F hs hd z hz).injective
    let Q := finiteCutQuotientSurface Δ hf F hs hd z hz
    have hq : Q.project x = Q.project y := hι
      ((finiteCutEvenIncludePoint_project Δ hf F hs hd z hz x hx.2).trans
        (hxy.trans (finiteCutEvenIncludePoint_project Δ hf F hs hd z hz y hy.2).symm))
    apply OrbitSurface.injOn_fundamentalDomain Γ hx.1 hy.1
    simpa only [Q, finiteCutQuotientSurface_project_value Δ hf F hs hd z hz x hx.2,
      finiteCutQuotientSurface_project_value Δ hf F hs hd z hz y hy.2]
      using congrArg (fun p : Q.Point => p.val) hq
  exact actual_injective_lintegral_le_fundamentalDomain E S hS hinj _
    (actual_whole_weak_density_aemeasurable E u gx gy hw)
    (actual_whole_weak_density_deck_invariant E u gx gy hw)

/-- Thus the weak-energy error of any restriction is bounded by the
complete-double weak-energy error, without choosing a minimizer. -/
theorem finiteCutEven_restrict_weakEnergy_le :
    letI := finiteCutEven_discrete Δ F hs hd z hz
    letI := finiteCutEven_free Δ F hs hd z hz
    ∀ u : OrbitSurface E → ℂ,
      domainWeakEnergy Γ C hI (u ∘ ι) ≤ weakEnergy E u := by
  let := finiteCutEven_discrete Δ F hs hd z hz
  let := finiteCutEven_free Δ F hs hd z hz
  intro u
  refine le_iInf fun gx => le_iInf fun gy => le_iInf fun hw => ?_
  have hwLocal : WeakGradientOn (planeInterior C) (planeLift E u) gx gy :=
    weakGradientOn_mono (fun _ hp => hp.1) hw
  have hCut : WeakGradientOn (planeInterior C) (domainPlaneLift Γ C hI (u ∘ ι)) gx gy :=
    weakGradientOn_congr (planeInterior_isOpen C).measurableSet hwLocal
      (finiteCutEven_domainPlaneLift_eq Δ hf F hs hd z hz u).symm
  have hle : domainWeakEnergy Γ C hI (u ∘ ι) ≤ domainGradientEnergy Γ C gx gy := by
    unfold domainWeakEnergy
    exact iInf_le_of_le gx (iInf_le_of_le gy (iInf_le _ hCut))
  exact hle.trans (finiteCutEven_restrict_gradientEnergy_le Δ hf F hs hd z hz u gx gy hw)

/-- The same contraction in the complete Laplacian form and the original
finite-cut Neumann form. This may be applied to approximation errors. -/
theorem finiteCutEven_restrict_formEnergy_le :
    letI := finiteCutEven_discrete Δ F hs hd z hz
    letI := finiteCutEven_free Δ F hs hd z hz
    ∀ (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph E))
      (u : OrbitSurface E → ℂ) (hu : MemLp u 2 (OrbitSurface.area E)),
      let huR := (hu.mono_measure Measure.restrict_le_self).comp_measurePreserving
        (finiteCutEvenIncludePoint_measurePreserving Δ hf F hs hd z hz)
      neumannFormEnergy Γ C hI (huR.toLp (u ∘ ι)) ≤
        WP.V5.DenseSpectral.ActualDualEnergy.energy E hG (hu.toLp u) := by
  let := finiteCutEven_discrete Δ F hs hd z hz
  let := finiteCutEven_free Δ F hs hd z hz
  intro hG u hu
  have heq := ApprovedClassical.actual_form_dictionary E hG u hu
  rw [heq]
  refine le_trans ?_ (finiteCutEven_restrict_weakEnergy_le Δ hf F hs hd z hz u)
  exact iInf_le_of_le (u ∘ ι) (iInf_le_of_le _ (iInf_le_of_le rfl le_rfl))

end WP.Geometry.HyperbolicModel.FiniteCut
