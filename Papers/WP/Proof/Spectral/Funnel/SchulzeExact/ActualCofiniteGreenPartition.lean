import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualCuspRadialPlateaus

/-! The cofinite endpoint uses the same fixed-depth radial cutoffs as
ordinary positive-waist cusps on each of its original primitive cusps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped BigOperators ContDiff MatrixGroups UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.UniformCusps

/-- For a cofinite original quotient the fixed cusp heights give the
literal smooth compact interior and an exact finite squared partition. -/
theorem exists_actual_cofinite_green_partition
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    [Fintype (ParabolicCuspClass Γ)] (hArea : OrbitSurface.area Γ univ ≠ ⊤)
    (e m : ℝ) (he : 0 < e) (hem : e < m) (hmQ : m < 1 / 4) :
    let T := OrbitSurface Γ
    let O := cuspClassRegionAt Γ (1 / 4)
    ∃ (θ : T → ℝ) (χ : ParabolicCuspClass Γ → T → ℝ),
      Continuous θ ∧ HasCompactSupport θ ∧
      ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift Γ (fun q => (θ q : ℂ)))
        UpperHalfPlane.upperHalfPlaneSet ∧
      (∀ c, Continuous (χ c) ∧ tsupport (χ c) ⊆ O c ∧
        ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift Γ (fun q => (χ c q : ℂ)))
          UpperHalfPlane.upperHalfPlaneSet) ∧
      (∀ c x, x ∈ displacementRegion (cuspClassPrimitive Γ c).val (1 / 4) →
        χ c (OrbitSurface.projection Γ x) = physicalEndExteriorCutoff
          (uniformHeight m) (uniformHeight e) ((classUnitFrame Γ c)⁻¹ • x).im) ∧
      (∀ c q, q ∈ cuspClassRegionAt Γ e c → χ c q = 1) ∧
      ∀ q, θ q ^ 2 + ∑ c, χ c q ^ 2 = 1 := by
  dsimp only
  classical
  let O := cuspClassRegionAt Γ (1 / 4)
  let K (c : ParabolicCuspClass Γ) := closedDisplacementImage Γ (cuspClassPrimitive Γ c).val (2 * m)
  let D := cuspClassRegionAt Γ e
  have hC (c : ParabolicCuspClass Γ) :=
    exists_actual_unit_cusp_radial_plateaus Γ c (1 / 4) m e he hem hmQ le_rfl
  choose r hO hK hKO hDO hAB hr hA hB hRead using hC
  have hCompact : IsCompact (⋃ c ∈ (Finset.univ : Finset (ParabolicCuspClass Γ)), D c)ᶜ := by
    simpa only [deepParabolicTruncation,parabolicThinPart_eq_cuspClassRegions,
      D,Finset.mem_univ,iUnion_true] using isCompact_deepParabolicTruncation Γ hArea e he
  obtain ⟨θ,χ,hθ,hθK,hθDiff,hχ,hSq⟩ := exists_actual_squared_end_partition Γ Finset.univ O K D r
    (fun _ => uniformHeight m) (fun _ => uniformHeight e)
    (fun c _ => hO c) (fun c _ => hK c) (fun c _ => hKO c) (fun c _ => hDO c)
    (fun _ _ _ _ h => cuspClassQuarterRegions_pairwiseDisjoint Γ h)
    (fun c _ => hA c) (fun c _ => hB c) (fun c _ => hAB c) (fun c _ => hr c) hCompact
  refine ⟨θ,χ,hθ,hθK,hθDiff,?_,?_,?_,hSq⟩
  · intro c
    exact ⟨(hχ c (Finset.mem_univ _)).1,(hχ c (Finset.mem_univ _)).2.1,
      (hχ c (Finset.mem_univ _)).2.2.1⟩
  · intro c x hx
    have hOq : OrbitSurface.projection Γ x ∈ O c := by
      change OrbitSurface.projection Γ x ∈ cuspClassRegionAt Γ (1 / 4) c
      rw [cuspClassRegionAt_representative]
      exact ⟨x,hx,rfl⟩
    have h := (hχ c (Finset.mem_univ _)).2.2.2.1 _ hOq
    rwa [hRead c x hx] at h
  · intro c q hq
    exact (hχ c (Finset.mem_univ _)).2.2.2.2 q hq

end WP.V5.Spectral.SchulzeExact
