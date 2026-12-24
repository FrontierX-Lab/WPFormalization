import Papers.WP.Proof.Spectral.Funnel.Energy.FunnelExteriorCover
import Papers.WP.Proof.Spectral.Funnel.Energy.FunnelExteriorDistance
import Papers.WP.Proof.Spectral.Funnel.Energy.SurfaceRadialCutoff
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicThinStrip

/-! The true area of the retained support: the closed physical core plus
one bounded Fermi period on its exact sole exterior. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0

namespace WP.V5.Spectral.FunnelModes

open Set Filter MeasureTheory Function WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving
open WP.Geometry.HyperbolicModel ConvexDomain Axial Axial.Classification Axial.CyclicCoordinates
open WP.V5.Spectral.CollarInflation WP.V5.Spectral.RelativeCollar WP.Spectral.RelativeGeodesic
open scoped UpperHalfPlane MatrixGroups _root_.Topology ENNReal

private theorem physical_funnel_period_area_le
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hinj : InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1)))
    (T : ℝ) (hT : 0 ≤ T) :
    OrbitSurface.area Γ (OrbitSurface.projection Γ ''
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioc (0 : ℝ) T ×ˢ Ico (0 : ℝ) 1))) ≤
      ENNReal.ofReal (translationLength (γ : SL(2, ℝ)) * Real.sinh T) := by
  let π := OrbitSurface.projection Γ
  let E := axialFermiChart (γ : SL(2, ℝ)) hγ
  let A := conjugator γ hγ
  let s := translationLength (γ : SL(2, ℝ))
  let S := Ioc (0 : ℝ) T ×ˢ Ico (0 : ℝ) 1
  have hs : 0 < s := translationLength_pos _ hγ
  have hEq : actualFermiMap Γ A s = π ∘ E.symm := by
    funext p
    change π (A • fermiPoint p.1 (s * p.2)) = π (E.symm p)
    have h := axialFermiChart_frame (γ : SL(2, ℝ)) hγ p
    exact congrArg π (E.injective (h.trans (E.apply_symm_apply p).symm))
  have hSub : S ⊆ Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1 := prod_mono Ioc_subset_Ioi_self (Subset.refl _)
  have hJ : InjOn (actualFermiMap Γ A s) S := by
    rw [hEq]
    intro x hx y hy he
    exact E.symm.injective (hinj ⟨x,hSub hx,rfl⟩ ⟨y,hSub hy,rfl⟩ he)
  have hM : MeasurableSet S := measurableSet_Ioc.prod measurableSet_Ico
  have h := congrArg (fun μ : Measure (OrbitSurface Γ) => μ univ)
    (actual_fermi_piece_map_eq Γ A s hs S hM hJ)
  rw [Measure.map_apply (actual_fermi_map_continuous Γ A s).measurable MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ, Measure.restrict_apply_univ,hEq,image_comp] at h
  change OrbitSurface.area Γ (π '' (E.symm '' S)) ≤ ENNReal.ofReal (s*Real.sinh T)
  rw [←h]
  calc
    _ ≤ physicalFermiArea s (Icc 0 T ×ˢ Ico (0 : ℝ) 1) :=
      measure_mono (prod_mono Ioc_subset_Icc_self (Subset.refl _))
    _ = _ := by rw [physicalFermiArea_strip s T hs hT _ measurableSet_Ico]; simp [Real.volume_Ico]

/-- The entire original open core neighborhood is contained in the core
plus one physical Fermi band. Its bound includes both complete core cusps. -/
theorem actual_funnel_open_core_neighborhood_area_le
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hconv : GeodesicallyConvex C) (hInv : Invariant Γ C)
    (o : ℍ) (ho : o ∈ interior C) (γ : Γ)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hAxis : range (conjugateAxis (conjugator γ hγ)) ⊆ frontier C)
    (hSide : ((conjugator γ hγ)⁻¹ • o).re < 0)
    (hCover : (imageDomain Γ C)ᶜ ⊆ OrbitSurface.projection Γ ''
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1)))
    (hinj : InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1)))
    (T : ℝ) (hT : 0 ≤ T) :
    OrbitSurface.area Γ {x | Metric.infDist x (imageDomain Γ C) < T} ≤
      OrbitSurface.area Γ (imageDomain Γ C) +
        ENNReal.ofReal (translationLength (γ : SL(2, ℝ)) * Real.sinh T) := by
  let π := OrbitSurface.projection Γ
  let E := axialFermiChart (γ : SL(2, ℝ)) hγ
  let S := Ioc (0 : ℝ) T ×ˢ Ico (0 : ℝ) 1
  let B := π '' (E.symm '' S)
  have hSets : {x | Metric.infDist x (imageDomain Γ C) < T} ⊆ imageDomain Γ C ∪ B := by
    intro q hq
    by_cases h : q ∈ imageDomain Γ C
    · exact Or.inl h
    · obtain ⟨_,⟨p,hp,rfl⟩,rfl⟩ := hCover h
      have hnn : (imageDomain Γ C).Nonempty := ⟨π o,mem_image_of_mem π (interior_subset ho)⟩
      have hr : 0 < (E (E.symm p)).1 := by rw [E.apply_symm_apply]; exact hp.1
      have hd : (E (E.symm p)).1 ≤ Metric.infDist (π (E.symm p)) (imageDomain Γ C) := by
        apply (Metric.le_infDist hnn).mpr
        rintro _ ⟨x,hx,rfl⟩
        exact exterior_fermi_radial_le_quotient_distance_to_core Γ C hconv hInv o ho γ hγ
          hAxis hSide (E.symm p) x hr hx
      rw [E.apply_symm_apply] at hd
      exact Or.inr ⟨E.symm p,⟨p,⟨⟨hp.1,(hd.trans_lt hq).le⟩,hp.2⟩,rfl⟩,rfl⟩
  have hB : OrbitSurface.area Γ B ≤ _ := physical_funnel_period_area_le Γ γ hγ hinj T hT
  exact (measure_mono hSets).trans ((measure_union_le _ _).trans (add_le_add le_rfl hB))

/-- The actual support is contained in the closed core and one bounded
physical Fermi strip. The radial bound does not cut either core cusp. -/
theorem actual_funnel_cutoff_support_subset
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hc : IsClosed C) (hInv : Invariant Γ C)
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hCover : (imageDomain Γ C)ᶜ ⊆ OrbitSurface.projection Γ ''
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1)))
    (hinj : InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1)))
    (u : ActualPDE.Surface Γ → ℂ) (T : ℝ)
    (χ : ℝ → ℝ) (hχ : ∀ r ≥ T, χ r = 0) :
    let w (z : ActualPDE.Surface Γ) := actualFunnelRadialCutoff Γ γ hγ χ z • u z
    tsupport w ⊆ imageDomain Γ C ∪ OrbitSurface.projection Γ ''
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1)) := by
  dsimp only
  let w (z : ActualPDE.Surface Γ) := actualFunnelRadialCutoff Γ γ hγ χ z • u z
  let π := OrbitSurface.projection Γ
  let E := axialFermiChart (γ : SL(2, ℝ)) hγ
  let K := π '' (E.symm '' (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1))
  have hcore : IsClosed (imageDomain Γ C) := imageDomain_closed Γ C hInv hc
  have hK : IsCompact K := ((isCompact_Icc.prod isCompact_Icc).image E.symm.continuous).image
    (OrbitSurface.continuous_projection Γ)
  have hW : Function.support w ⊆ imageDomain Γ C ∪ K := by
    intro q hq
    by_cases h : q ∈ imageDomain Γ C
    · exact Or.inl h
    · obtain ⟨_,⟨p,hp,rfl⟩,rfl⟩ := hCover h
      apply Or.inr
      have hr : 0 < (E (E.symm p)).1 := by rw [E.apply_symm_apply]; exact hp.1
      have hP := actualFunnelRadialCutoff_pullback Γ γ hγ χ hinj (E.symm p) hr
      change actualFunnelRadialCutoff Γ γ hγ χ (π (E.symm p)) = χ (E (E.symm p)).1 at hP
      rw [E.apply_symm_apply] at hP
      have hcut : p.1 ≤ T := by
        by_contra! hnot
        apply hq
        change actualFunnelRadialCutoff Γ γ hγ χ (π (E.symm p)) • u (π (E.symm p)) = 0
        rw [hP, hχ p.1 hnot.le, zero_smul]
      exact ⟨E.symm p,⟨p,⟨⟨hp.1.le,hcut⟩,⟨hp.2.1,hp.2.2.le⟩⟩,rfl⟩,rfl⟩
  exact closure_minimal hW (hcore.union hK.isClosed)

/-- The physical cutoff retains support with area at most the actual core
area plus the exact area of a length-one angular strip. Both original
cusps are included in the same core. -/
theorem actual_funnel_cutoff_support_area
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hc : IsClosed C) (hInv : Invariant Γ C)
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hAxis : range (conjugateAxis (conjugator γ hγ)) ⊆ frontier C)
    (hCover : (imageDomain Γ C)ᶜ ⊆ OrbitSurface.projection Γ ''
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1)))
    (hinj : InjOn (OrbitSurface.projection Γ)
      ((axialFermiChart (γ : SL(2, ℝ)) hγ).symm '' (Ioi (0 : ℝ) ×ˢ Ico (0 : ℝ) 1)))
    (u : ActualPDE.Surface Γ → ℂ) (T : ℝ) (hT : 0 ≤ T)
    (χ : ℝ → ℝ) (hχ : ∀ r ≥ T, χ r = 0) :
    let w (z : ActualPDE.Surface Γ) := actualFunnelRadialCutoff Γ γ hγ χ z • u z
    OrbitSurface.area Γ (tsupport w) ≤ OrbitSurface.area Γ (imageDomain Γ C) +
      ENNReal.ofReal (translationLength (γ : SL(2, ℝ)) * Real.sinh T) := by
  dsimp only
  let w (z : ActualPDE.Surface Γ) := actualFunnelRadialCutoff Γ γ hγ χ z • u z
  let π := OrbitSurface.projection Γ
  let E := axialFermiChart (γ : SL(2, ℝ)) hγ
  let A := conjugator γ hγ
  let s := translationLength (γ : SL(2, ℝ))
  let S := Ioc (0 : ℝ) T ×ˢ Ico (0 : ℝ) 1
  let K := π '' (E.symm '' (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1))
  let B := π '' (E.symm '' S)
  have hSupp : tsupport w ⊆ imageDomain Γ C ∪ K :=
    actual_funnel_cutoff_support_subset Γ C hc hInv γ hγ hCover hinj u T χ hχ
  have hFrame (p : ℝ × ℝ) : E.symm p = A • fermiPoint p.1 (s * p.2) := by
    apply E.injective
    rw [E.apply_symm_apply]
    exact (axialFermiChart_frame (γ : SL(2, ℝ)) hγ p).symm
  have hKB : K ⊆ imageDomain Γ C ∪ B := by
    rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
    by_cases h0 : p.1 = 0
    · apply Or.inl
      have hp0 : E.symm p ∈ range (conjugateAxis A) := by
        apply (frame_axis_iff A _).mpr
        rw [hFrame, inv_smul_smul, h0]
        change Real.exp (s * p.2) * Real.sinh 0 / Real.cosh 0 = 0
        simp
      exact ⟨E.symm p, hc.frontier_subset (hAxis hp0),rfl⟩
    · apply Or.inr
      have hr : 0 < p.1 := lt_of_le_of_ne hp.1.1 (Ne.symm h0)
      have hHalf : p.1 ∈ Ioc (0 : ℝ) T := ⟨hr,hp.1.2⟩
      rcases hp.2.2.lt_or_eq with hlt | heq
      · exact ⟨E.symm p,⟨p,⟨hHalf,⟨hp.2.1,hlt⟩⟩,rfl⟩,rfl⟩
      · have hOne : E.symm p = γ • E.symm (p.1,0) := by
          apply E.injective
          change E (E.symm p) = E ((γ : SL(2, ℝ)) • E.symm (p.1,0))
          have hPow := axialFermiChart_zpow (γ : SL(2, ℝ)) hγ 1 (E.symm (p.1, 0))
          change E ((γ : SL(2, ℝ)) ^ (1 : ℤ) • E.symm (p.1,0)) =
            ((E (E.symm (p.1,0))).1, (E (E.symm (p.1,0))).2 + ((1 : ℤ) : ℝ)) at hPow
          simp only [zpow_one, Int.cast_one, E.apply_symm_apply, zero_add] at hPow
          rw [E.apply_symm_apply]
          exact (show p = (p.1,1) from Prod.ext rfl heq).trans hPow.symm
        refine ⟨E.symm (p.1,0),⟨(p.1,0),⟨hHalf,le_rfl,zero_lt_one⟩,rfl⟩,?_⟩
        change OrbitSurface.projection Γ (E.symm (p.1,0)) = OrbitSurface.projection Γ (E.symm p)
        rw [hOne, OrbitSurface.projection_smul]
  have hBound : OrbitSurface.area Γ B ≤ ENNReal.ofReal (s * Real.sinh T) :=
    physical_funnel_period_area_le Γ γ hγ hinj T hT
  have hSupp' : tsupport w ⊆ imageDomain Γ C ∪ B := fun q h =>
    (hSupp h).elim Or.inl (fun hk => hKB hk)
  exact (measure_mono hSupp').trans ((measure_union_le _ _).trans (add_le_add le_rfl hBound))

end WP.V5.Spectral.FunnelModes
