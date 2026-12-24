import Papers.WP.Proof.Geometry.ActualCylinderAreaEstimate.RelativeArea
import Papers.WP.Proof.Geometry.HyperbolicHausdorffTransfer.CompactCuts
import Papers.WP.Proof.Geometry.ClosedConvexGeodesicDomainBoundary

/-! Relative flux in the original complete cyclic cover. Restricting the
original region to either genuine funnel charges only its old frontier
strictly outside the waist. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Stage1.CylinderCalibration WP.V5.Stage1.CylinderCompact
open WP.V5.Stage1.CylinderAreaEstimate WP.V5.Stage1.HyperbolicH1

variable (Γ : Subgroup SL(2, ℝ)) (g : SL(2, ℝ)) (hg : 2 < |Matrix.trace g.val|)
  (hΓ : Γ = Subgroup.zpowers g)

/-- The signed transverse coordinate descends through the actual deck action.
Both closed half cylinders have the same physical waist. -/
def actualCyclicRadius : OrbitSurface Γ → ℝ :=
  OrbitSurface.descend Γ (fun z => waistRadius (normalizedPoint g hg z)) (by
    intro γ z
    have hγ : (γ : SL(2, ℝ)) ∈ Subgroup.zpowers g := hΓ ▸ γ.property
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hγ
    change waistRadius (normalizedPoint g hg ((γ : SL(2, ℝ)) • z)) = _
    rw [← hn, normalized_generator_radius])

@[simp]
theorem actualCyclicRadius_projection (z : ℍ) :
    actualCyclicRadius Γ g hg hΓ (OrbitSurface.projection Γ z) =
      waistRadius (normalizedPoint g hg z) := rfl

theorem actualCyclicRadius_continuous : Continuous (actualCyclicRadius Γ g hg hΓ) :=
  (OrbitSurface.continuous_iff Γ _).mpr
    (globalCoordinates.continuous.snd.comp (normalizedPoint_continuous g hg))

/-- Each choice of nonzero orientation gives the open side of the actual waist. -/
def actualCyclicFunnel (sign : ℝ) : Set (OrbitSurface Γ) :=
  {q | 0 < sign * actualCyclicRadius Γ g hg hΓ q}

theorem actualCyclicFunnel_isOpen (sign : ℝ) :
    IsOpen (actualCyclicFunnel Γ g hg hΓ sign) :=
  isOpen_lt continuous_const (continuous_const.mul (actualCyclicRadius_continuous Γ g hg hΓ))

private theorem frontier_cyclicFunnel_radius_zero (sign : ℝ) (hs : sign ≠ 0)
    {q : OrbitSurface Γ} (hq : q ∈ frontier (actualCyclicFunnel Γ g hg hΓ sign)) :
    actualCyclicRadius Γ g hg hΓ q = 0 := by
  have hc : Continuous (fun p => sign * actualCyclicRadius Γ g hg hΓ p) :=
    continuous_const.mul (actualCyclicRadius_continuous Γ g hg hΓ)
  have hm := hc.frontier_preimage_subset (Ioi (0 : ℝ)) hq
  rw [mem_preimage, frontier_Ioi, mem_singleton_iff] at hm
  exact (mul_eq_zero.mp hm).resolve_left hs

private theorem cyclicWaist_range :
    {z : ℍ | waistRadius (normalizedPoint g hg z) = 0} = range (conjugateAxis (conjugator g hg)) := by
  ext z
  change waistRadius (normalizedPoint g hg z) = 0 ↔ _
  constructor
  · intro hz
    let u := normalizedPoint g hg z
    rw [waistRadius, Real.arsinh_eq_zero_iff] at hz
    have hRe : u.re = 0 := (div_eq_zero_iff.mp hz).resolve_right u.im_ne_zero
    have hu : axis (Real.log u.im) = u := UpperHalfPlane.ext_re_im
      (by simpa only [axis_re] using hRe.symm)
      (by rw [axis_im, Real.exp_log u.im_pos])
    refine ⟨Real.log u.im, ?_⟩
    change conjugator g hg • axis (Real.log u.im) = z
    rw [hu]
    exact smul_inv_smul (conjugator g hg) z
  · rintro ⟨t, rfl⟩
    unfold normalizedPoint conjugateAxis
    rw [inv_smul_smul]
    simp [waistRadius]

variable [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The one-funnel portion of the original domain has area bounded by
its own original frontier strictly on that side. The true waist may be
part of the cut frontier, but it consumes no perimeter. Local finiteness
is required only for the original lifted frontier. -/
theorem actual_cyclic_funnel_area_le_original_frontier
    (sign : ℝ) (hs : sign ≠ 0) (Ω : Set (OrbitSurface Γ))
    (hΩ : MeasurableSet Ω)
    (hfinite : OrbitSurface.area Γ (Ω ∩ actualCyclicFunnel Γ g hg hΓ sign) ≠ ⊤)
    (hlocal : ∀ K : Set ℍ, IsCompact K → (Measure.hausdorffMeasure 1 : Measure ℍ)
      (frontier (OrbitSurface.projection Γ ⁻¹' Ω) ∩ K) < ⊤) :
    let E := actualCyclicFunnel Γ g hg hΓ sign
    OrbitSurface.area Γ (Ω ∩ E) ≤
      (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Γ)) (frontier Ω ∩ E) := by
  let E := actualCyclicFunnel Γ g hg hΓ sign
  let A := Ω ∩ E
  let T := frontier A ∩ (frontier Ω ∩ E)
  have hE : IsOpen E := actualCyclicFunnel_isOpen Γ g hg hΓ sign
  have hOldOrWaist {q : OrbitSurface Γ} (hq : q ∈ frontier A) (hn : q ∉ T) :
      actualCyclicRadius Γ g hg hΓ q = 0 := by
    have hsplit := frontier_inter_subset Ω E hq
    have hfront : q ∈ frontier E := by
      rcases hsplit with ⟨hold, hcl⟩ | ⟨_, hnew⟩
      · exact ⟨hcl, by simpa only [hE.interior_eq] using
          (show q ∉ E from fun he => hn ⟨hq, hold, he⟩)⟩
      · exact hnew
    exact frontier_cyclicFunnel_radius_zero Γ g hg hΓ sign hs hfront
  have hT : MeasurableSet T :=
    isClosed_frontier.measurableSet.inter (isClosed_frontier.measurableSet.inter hE.measurableSet)
  have hA : MeasurableSet A := hΩ.inter hE.measurableSet
  have hZero (z : ℍ) (hz : OrbitSurface.projection Γ z ∈ frontier A)
      (hn : OrbitSurface.projection Γ z ∉ T) : (normalizedPoint g hg z).re = 0 := by
    have hh := hOldOrWaist hz hn
    rw [actualCyclicRadius_projection, waistRadius, Real.arsinh_eq_zero_iff] at hh
    exact (div_eq_zero_iff.mp hh).resolve_right (normalizedPoint g hg z).im_ne_zero
  have hLocal (K : Set ℍ) (hK : IsCompact K) : (Measure.hausdorffMeasure 1 : Measure ℍ)
      (frontier (OrbitSurface.projection Γ ⁻¹' A) ∩ K) < ⊤ := by
    let L := range (conjugateAxis (conjugator g hg))
    have hSubset : frontier (OrbitSurface.projection Γ ⁻¹' A) ∩ K ⊆
        (frontier (OrbitSurface.projection Γ ⁻¹' Ω) ∩ K) ∪ (L ∩ K) := by
      rintro z ⟨hz, hzK⟩
      change z ∈ frontier ((OrbitSurface.projection Γ ⁻¹' Ω) ∩
        (OrbitSurface.projection Γ ⁻¹' E)) at hz
      rcases frontier_inter_subset _ _ hz with ⟨hOld, _⟩ | ⟨_, hF⟩
      · exact Or.inl ⟨hOld, hzK⟩
      · have hFront : OrbitSurface.projection Γ z ∈ frontier E :=
          (OrbitSurface.continuous_projection Γ).frontier_preimage_subset E hF
        have he := frontier_cyclicFunnel_radius_zero Γ g hg hΓ sign hs hFront
        rw [actualCyclicRadius_projection] at he
        have hzL : z ∈ L := by
          change z ∈ range (conjugateAxis (conjugator g hg))
          rw [← cyclicWaist_range g hg]
          exact he
        exact Or.inr ⟨hzL, hzK⟩
    refine (measure_mono hSubset).trans_lt ((measure_union_le _ _).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hlocal K hK, ?_⟩))
    exact isometric_line_compact_hyperbolicH1_lt_top _ (isometry_conjugateAxis _) K hK
  exact (actual_cyclic_subset_area_le_graph Γ g hg hΓ A T hA hT inter_subset_left hfinite
    hZero hLocal).trans (measure_mono inter_subset_right)

include g hg hΓ in
/-- The complete elementary hyperbolic cylinder gives the original
constant-one area bound. The two physical funnel estimates charge
disjoint portions of the original frontier, and its true waist has
zero area. -/
theorem actual_hyperbolic_cylinder_area_le_frontier
    (Ω : Set (OrbitSurface Γ)) (hΩ : MeasurableSet Ω)
    (hfinite : OrbitSurface.area Γ Ω ≠ ⊤)
    (hlocal : ∀ K : Set ℍ, IsCompact K → (Measure.hausdorffMeasure 1 : Measure ℍ)
      (frontier (OrbitSurface.projection Γ ⁻¹' Ω) ∩ K) < ⊤) :
    OrbitSurface.area Γ Ω ≤ (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Γ)) (frontier Ω) := by
  let Epos := actualCyclicFunnel Γ g hg hΓ 1
  let Eneg := actualCyclicFunnel Γ g hg hΓ (-1)
  let W := {q | actualCyclicRadius Γ g hg hΓ q = 0}
  let H := (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Γ))
  have hNeg : IsOpen Eneg := actualCyclicFunnel_isOpen Γ g hg hΓ (-1)
  have hDis : Disjoint Epos Eneg := by
    refine Set.disjoint_left.mpr fun q h₁ h₂ => ?_
    change 0 < 1 * actualCyclicRadius Γ g hg hΓ q at h₁
    change 0 < (-1) * actualCyclicRadius Γ g hg hΓ q at h₂
    linarith only [h₁, h₂]
  have hW : OrbitSurface.area Γ W = 0 := by
    have hWM : MeasurableSet W :=
      (isClosed_eq (actualCyclicRadius_continuous Γ g hg hΓ) continuous_const).measurableSet
    rw [OrbitSurface.area_apply Γ hWM]
    apply measure_mono_null inter_subset_left
    have he : OrbitSurface.projection Γ ⁻¹' W = range (conjugateAxis (conjugator g hg)) := by
      rw [← cyclicWaist_range g hg]
      rfl
    rw [he]
    exact ConvexDomain.volume_conjugateAxis _
  have hCover : Ω ⊆ (Ω ∩ Epos ∪ Ω ∩ Eneg) ∪ W := by
    intro q hq
    rcases lt_trichotomy 0 (actualCyclicRadius Γ g hg hΓ q) with h | h | h
    · exact Or.inl (Or.inl ⟨hq, by change 0 < 1 * actualCyclicRadius Γ g hg hΓ q; rwa [one_mul]⟩)
    · exact Or.inr h.symm
    · exact Or.inl (Or.inr ⟨hq, by change 0 < (-1) * actualCyclicRadius Γ g hg hΓ q; rwa [neg_one_mul, neg_pos]⟩)
  have hBound (sign : ℝ) (hs : sign ≠ 0) :
      OrbitSurface.area Γ (Ω ∩ actualCyclicFunnel Γ g hg hΓ sign) ≤
        H (frontier Ω ∩ actualCyclicFunnel Γ g hg hΓ sign) :=
    actual_cyclic_funnel_area_le_original_frontier Γ g hg hΓ sign hs Ω hΩ
      (ne_top_of_le_ne_top hfinite (measure_mono inter_subset_left)) hlocal
  calc
    OrbitSurface.area Γ Ω ≤ OrbitSurface.area Γ ((Ω ∩ Epos ∪ Ω ∩ Eneg) ∪ W) := measure_mono hCover
    _ ≤ OrbitSurface.area Γ (Ω ∩ Epos) + OrbitSurface.area Γ (Ω ∩ Eneg) := by
      have hh := measure_union_le (μ := OrbitSurface.area Γ) (Ω ∩ Epos ∪ Ω ∩ Eneg) W
      rw [hW, add_zero] at hh
      exact hh.trans (measure_union_le _ _)
    _ ≤ H (frontier Ω ∩ Epos) + H (frontier Ω ∩ Eneg) :=
      add_le_add (hBound 1 one_ne_zero) (hBound (-1) (by norm_num))
    _ = H (frontier Ω ∩ Epos ∪ frontier Ω ∩ Eneg) := by
      rw [measure_union (hDis.mono inter_subset_right inter_subset_right)
        (isClosed_frontier.measurableSet.inter hNeg.measurableSet)]
    _ ≤ H (frontier Ω) := measure_mono (union_subset inter_subset_left inter_subset_left)

end WP.V5.Local.ConformalWitness.AnchoredHull
