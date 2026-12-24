import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicDoubleExtension
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicReflectedWeakEnergy
import Papers.WP.Proof.Geometry.ActualDomainWeakDensity.ActualInjectiveEnergyBudget

/-! Control of the global reflected gradient in the canonical complete
double. The old physical chambers give an actual covering of its quotient. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Pointwise

namespace WP.V5.Stage1.FermiCollar

open WP.Geometry.HyperbolicModel

/-- A physical measurable set projecting onto the whole quotient charges at
least the fundamental-domain integral of an a.e. deck-invariant density. -/
theorem actual_fundamentalDomain_lintegral_le_of_cover
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (S : Set ℍ) (hS : MeasurableSet S) (hcover : OrbitSurface.projection Γ '' S = univ)
    (f : ℍ → ℝ≥0∞) (hf : AEMeasurable f volume)
    (hinv : ∀ γ : Γ, ∀ᵐ z ∂volume, f (γ • z) = f z) :
    (∫⁻ z in OrbitSurface.fundamentalDomain Γ, f z) ≤ ∫⁻ z in S, f z := by
  classical
  have h := (OrbitSurface.isFundamentalDomain Γ).lintegral_eq_tsum'' (S.indicator f)
  rw [lintegral_indicator hS] at h
  have hmeas (γ : Γ) : AEMeasurable (fun z : ℍ => S.indicator f (γ • z))
      (volume.restrict (OrbitSurface.fundamentalDomain Γ)) :=
    ((hf.indicator hS).comp_quasiMeasurePreserving
      (OrbitSurface.measurePreserving_action Γ γ).quasiMeasurePreserving).restrict
  rw [← lintegral_tsum hmeas] at h
  rw [h]
  apply lintegral_mono_ae
  have hall : ∀ᵐ z ∂volume, ∀ γ : Γ, f (γ • z) = f z := ae_all_iff.mpr hinv
  filter_upwards [ae_restrict_of_ae hall] with z hz
  obtain ⟨p, hp, hproj⟩ := (show OrbitSurface.projection Γ z ∈ OrbitSurface.projection Γ '' S
    from hcover.symm ▸ mem_univ _)
  obtain ⟨γ, hγ⟩ := (OrbitSurface.projection_eq_iff Γ z p).mp hproj.symm
  have hp' : γ • z ∈ S := hγ.symm ▸ hp
  have hterm : S.indicator f (γ • z) = f z := (indicator_of_mem hp' f).trans (hz γ)
  rw [← hterm]
  exact ENNReal.le_tsum (f := fun i : Γ => S.indicator f (i • z)) γ

end WP.V5.Stage1.FermiCollar

namespace WP.Geometry.HyperbolicModel.FiniteCut

open ConvexDomain PrimitiveAxisBridge Axial
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "B" => boundary Γ C
local notation "ho" => finiteCutEvenBase Δ F z hz
local notation "E" => wallEvenSL Γ C z ho
local notation "hI" => pieceDomain_interior_nonempty Δ F z hz
local notation "hi" => pieceDomain_invariant Δ F z
local notation "hc" => pieceDomain_closed Δ F z
local notation "hconv" => pieceDomain_geodesicallyConvex Δ F z
local notation "hgeo" => pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz
local notation "fold" => finiteCutEvenRetraction Δ hf F hs hd z hz
local notation "Q" => finiteCutQuotientSurface Δ hf F hs hd z hz

/-- No reflection chart is needed when the true physical boundary is empty.
In that branch the canonical double has the original weak gradient and energy. -/
theorem finiteCutEvenExtension_weakGradient_empty (hB : (B) = ∅)
    (u : Space Γ C → ℂ) (gx gy : Plane → ℂ)
    (hw : WeakGradientOn (planeInterior C) (domainPlaneLift Γ C hI u) gx gy) :
    letI := wallEvenSL_discrete Γ C hi hc hconv hgeo z ho
    letI := wallEvenSL_free Γ C hi hc hconv hgeo z ho
    IsWeakGradient E (u ∘ fold) gx gy ∧
      gradientEnergy E gx gy = domainGradientEnergy Γ C gx gy := by
  letI := wallEvenSL_discrete Γ C hi hc hconv hgeo z ho
  letI := wallEvenSL_free Γ C hi hc hconv hgeo z ho
  have he := wallEmptyBoundary Γ C z ho hi hc hconv hgeo hB
  have hoEq : planeInterior C = upperPlane := by rw [he.1, actual_whole_plane_interior]
  have hw' := weakGradientOn_congr_function (planeInterior_isOpen C).measurableSet
    (finiteCutEvenExtension_lift_eq Δ hf F hs hd z hz u).symm hw
  have hFD : OrbitSurface.fundamentalDomain E = OrbitSurface.fundamentalDomain Γ := by
    let D := {G : Subgroup SL(2, ℝ) // DiscreteTopology G ∧ IsCancelSMul G ℍ}
    let fd (g : D) : Set ℍ := by
      letI := g.property.1
      letI := g.property.2
      exact OrbitSurface.fundamentalDomain g.val
    let e : D := ⟨E, inferInstance, inferInstance⟩
    let g : D := ⟨Γ, inferInstance, inferInstance⟩
    exact congrArg fd (show e = g from Subtype.ext he.2)
  exact ⟨by simpa only [IsWeakGradient, hoEq] using hw', by
    unfold gradientEnergy domainGradientEnergy
    rw [hFD, he.1, inter_univ]⟩

/-- The physical projection on the reflected open chamber reads the
original function after one literal wall reflection. -/
theorem finiteCutEvenExtension_right_lift
    (i : BoundaryWall C) (u : Space Γ C → ℂ) {x : ℍ}
    (hx : frameReflection (wallFrame C z ho i) x ∈ interior C) :
    planeLift E (u ∘ fold) (x.re, x.im) =
      domainPlaneLift Γ C hI u ((frameReflection (wallFrame C z ho i) x).re,
        (frameReflection (wallFrame C z ho i) x).im) := by
  let y := frameReflection (wallFrame C z ho i) x
  have hy : y ∈ C := interior_subset hx
  have hR := wallOrbitMap_project Γ C z ho (wallReflection C z ho i)
    (Subgroup.subset_closure (Or.inl ⟨i, rfl⟩)) (basePoint C hI) y hy
  change wallRightMap Γ C z ho i (projection Γ C (basePoint C hI) y) =
      OrbitSurface.projection E (wallReflection C z ho i • y) at hR
  rw [wallReflection, reflectionLift_action, frameReflection_involutive _ x] at hR
  rw [domainPlaneLift_coords, actual_planeLift_projection, Function.comp_apply]
  rw [← hR, finiteCutEvenRetraction_right Δ hf F hs hd z hz i]

/-- A global weak gradient of the actual even continuation has at most
twice the old finite-cut gradient energy. The comparison is on the same
canonical physical form, and does not assume a bound in any local chart. -/
theorem finiteCutEvenExtension_gradientEnergy_le
    (u : Space Γ C → ℂ) (gx gy Gx Gy : Plane → ℂ)
    (hw : WeakGradientOn (planeInterior C) (domainPlaneLift Γ C hI u) gx gy)
    (hW : IsWeakGradient E (u ∘ fold) Gx Gy) :
    letI := wallEvenSL_discrete Γ C hi hc hconv hgeo z ho
    letI := wallEvenSL_free Γ C hi hc hconv hgeo z ho
    gradientEnergy E Gx Gy ≤ 2 * domainGradientEnergy Γ C gx gy := by
  classical
  letI := wallEvenSL_discrete Γ C hi hc hconv hgeo z ho
  letI := wallEvenSL_free Γ C hi hc hconv hgeo z ho
  by_cases hB : (B).Nonempty
  · letI : Nonempty B := hB.to_subtype
    let i := Classical.choice (exists_wall_of_boundary_nonempty Γ C hi hgeo hB)
    let M := wallFrame C z ho i
    let R := wallReflection C z ho i
    let S := OrbitSurface.fundamentalDomain Γ ∩ C
    let f (x : ℍ) := ENNReal.ofReal (x.im ^ 2 *
      (‖Gx (x.re, x.im)‖ ^ 2 + ‖Gy (x.re, x.im)‖ ^ 2))
    let d (x : ℍ) := ENNReal.ofReal (x.im ^ 2 *
      (‖gx (x.re, x.im)‖ ^ 2 + ‖gy (x.re, x.im)‖ ^ 2))
    have hf' := actual_whole_weak_density_aemeasurable E (u ∘ fold) Gx Gy hW
    have hi' := actual_whole_weak_density_deck_invariant E (u ∘ fold) Gx Gy hW
    have hS : MeasurableSet S :=
      (OrbitSurface.measurable_fundamentalDomain Γ).inter (hc).measurableSet
    have hSslice : S = quotientAreaSlice Γ C (univ : Set (Space Γ C)) := by
      unfold S quotientAreaSlice
      rw [inter_comm, image_univ]
      have hv : range (Subtype.val : Space Γ C → OrbitSurface Γ) = imageDomain Γ C := by
        ext y
        exact ⟨fun ⟨p, he⟩ => he ▸ p.property, fun hy => ⟨⟨y, hy⟩, rfl⟩⟩
      rw [hv, preimage_imageDomain Γ C hi]
    have hRS : MeasurableSet (R • S) := by
      rw [hSslice]
      exact (wallOrbitMap_area_slice Γ C z ho hi hc hconv hgeo R
        (Subgroup.subset_closure (Or.inl ⟨i, rfl⟩)) _ MeasurableSet.univ).1
    have hcover : OrbitSurface.projection E '' (S ∪ R • S) = univ := by
      have hL := (wallOrbitMap_area_slice Γ C z ho hi hc hconv hgeo 1
        (wallGeneratedGroup Γ C z ho).one_mem (univ : Set (Space Γ C))
        MeasurableSet.univ).2.2
      have hR := (wallOrbitMap_area_slice Γ C z ho hi hc hconv hgeo R
        (Subgroup.subset_closure (Or.inl ⟨i, rfl⟩)) (univ : Set (Space Γ C))
        MeasurableSet.univ).2.2
      rw [image_union, hSslice]
      rw [one_smul, image_univ] at hL
      rw [image_univ] at hR
      rw [← hL, ← hR]
      exact wallMaps_whole_cover Γ C z ho hi hc hconv hgeo i
    have hleft : WeakGradientOn (planeInterior C) (domainPlaneLift Γ C hI u) Gx Gy :=
      weakGradientOn_congr_function (planeInterior_isOpen C).measurableSet
        (finiteCutEvenExtension_lift_eq Δ hf F hs hd z hz u)
        (weakGradientOn_mono (fun _ hp => hp.1) hW)
    have hLeftAE := actual_domain_weak_gradient_unique_upstairs Γ C hI hgeo hleft hw
    have hLeft :
        (∫⁻ x in S, f x) = domainGradientEnergy Γ C gx gy := by
      change (∫⁻ x in S, f x) = ∫⁻ x in S, d x
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_of_ae hLeftAE, ae_restrict_mem hS] with x hx hxS
      obtain ⟨hx', hy'⟩ := hx hxS.2
      simp only [f, d, hx', hy']
    obtain ⟨Rx, Ry, hRightWeak, hRightDensity⟩ :=
      actual_frameReflection_weakGradient M (isOpen_lt continuous_const continuous_snd)
        (subset_rfl : upperPlane ⊆ upperPlane) (planeLift E (u ∘ fold)) Gx Gy hW
    have hIncl : planeInterior C ⊆ reflectedOpenSet M upperPlane := by
      rintro p ⟨hp, hC⟩
      let x : ℍ := ⟨⟨p.1, p.2⟩, hp⟩
      exact (mem_reflectedOpenSet_coords M upperPlane x).mpr (frameReflection M x).im_pos
    have hEq : EqOn (planeLift E (u ∘ fold) ∘ frameReflectionPlane M)
        (domainPlaneLift Γ C hI u) (planeInterior C) := by
      rintro p ⟨hp, hpC⟩
      let x : ℍ := ⟨⟨p.1, p.2⟩, hp⟩
      change planeLift E (u ∘ fold) (frameReflectionPlane M (x.re, x.im)) =
        domainPlaneLift Γ C hI u (x.re, x.im)
      rw [frameReflectionPlane_actual]
      exact (finiteCutEvenExtension_right_lift Δ hf F hs hd z hz i u
        (x := frameReflection M x) (by
          change frameReflection M (frameReflection M x) ∈ interior C
          rw [frameReflection_involutive M x]
          exact hpC)).trans
        (by rw [show frameReflection (wallFrame C z ho i) (frameReflection M x) = x
            from frameReflection_involutive M x])
    have hRightGrad : WeakGradientOn (planeInterior C) (domainPlaneLift Γ C hI u) Rx Ry :=
      weakGradientOn_congr_function (planeInterior_isOpen C).measurableSet hEq
        (weakGradientOn_mono hIncl hRightWeak)
    have hRightAE := actual_domain_weak_gradient_unique_upstairs Γ C hI hgeo hRightGrad hw
    have hRightChange : (∫⁻ x in R • S, f x) = ∫⁻ x in S, f (R • x) := by
      symm
      exact (measurePreserving_smul R (volume : Measure ℍ)).setLIntegral_comp_emb
        (measurableEmbedding_const_smul R) f S
    have hRight : (∫⁻ x in R • S, f x) = domainGradientEnergy Γ C gx gy := by
      rw [hRightChange]
      change (∫⁻ x in S, f (R • x)) = ∫⁻ x in S, d x
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_of_ae hRightAE, ae_restrict_mem hS] with x hx hxS
      obtain ⟨hx', hy'⟩ := hx hxS.2
      have hdens := hRightDensity x
      rw [hx', hy'] at hdens
      exact congrArg ENNReal.ofReal
        (by simpa only [R, M, wallReflection, reflectionLift_action] using hdens.symm)
    calc
      gradientEnergy E Gx Gy ≤ ∫⁻ x in S ∪ R • S, f x :=
        actual_fundamentalDomain_lintegral_le_of_cover E _ (hS.union hRS) hcover f hf' hi'
      _ ≤ (∫⁻ x in S, f x) + ∫⁻ x in R • S, f x := lintegral_union_le _ _ _
      _ = 2 * domainGradientEnergy Γ C gx gy := by rw [hLeft, hRight, two_mul]
  · have he := finiteCutEvenExtension_weakGradient_empty Δ hf F hs hd z hz
      (not_nonempty_iff_eq_empty.mp hB) u gx gy hw
    rw [← he.2, two_mul]
    exact (gradientEnergy_eq_of_weak_gradients E hW he.1).le.trans le_self_add

end WP.Geometry.HyperbolicModel.FiniteCut
