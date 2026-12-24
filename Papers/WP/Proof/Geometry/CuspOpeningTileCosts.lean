import Papers.WP.Proof.Geometry.CuspOpeningQuotientPasting
import Papers.WP.Proof.Geometry.ActualFramedCyclicWeak.ActualMoebiusWeakEnergy
import Papers.WP.Proof.Geometry.ActualWeakGradient.CompleteWeakEnergy

/-! Surviving opening tiles have the same energy and support area on
their original and opened quotients. The equalities use the native
Poincare measures and the actual weak derivatives. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.CuspOpening
open WP.Geometry.HyperbolicModel
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets

theorem actual_opening_unchanged_tile_energy
    (Γ Γ' : Subgroup SL(2,ℝ))
    (u : OrbitSurface Γ → ℂ) (v : OrbitSurface Γ' → ℂ)
    (gx gy Gx Gy : Plane → ℂ)
    (hu : IsWeakGradient Γ u gx gy) (hv : IsWeakGradient Γ' v Gx Gy)
    (A : SL(2,ℝ)) {Ω : Set Plane} (hΩ : IsOpen Ω) (hUp : Ω ⊆ upperPlane)
    (S : Set ℍ) (hS : MeasurableSet S) (hSΩ : ∀ z ∈ S, (z.re,z.im) ∈ Ω)
    (hSame : EqOn (planeLift Γ u ∘ moebiusPlane A⁻¹) (planeLift Γ' v) (framedOpenSet A Ω)) :
    actualWeakPieceEnergy ((fun z : ℍ => A • z) '' S) Gx Gy =
      actualWeakPieceEnergy S gx gy := by
  let T := (fun z : ℍ => A • z) '' S
  let X := moebiusWeakGradientX A gx gy
  let Y := moebiusWeakGradientY A gx gy
  have hOpen := isOpen_framedOpenSet A hΩ
  have hw := actual_moebius_weakGradient_transport A hΩ hUp _ _ _
    (weakGradientOn_mono hUp hu)
  have hw' := weakGradientOn_congr_function hOpen.measurableSet hSame hw
  have hEq := weakGradientOn_unique hOpen (weakGradientOn_mono inter_subset_left hv) hw'
  have hX := (ae_restrict_iff' hOpen.measurableSet).mp hEq.1
  have hY := (ae_restrict_iff' hOpen.measurableSet).mp hEq.2
  have hT : MeasurableSet T := (Homeomorph.smul A).measurableEmbedding.measurableSet_image.mpr hS
  have htΩ (z : ℍ) (hz : z ∈ T) : (z.re,z.im) ∈ framedOpenSet A Ω := by
    obtain ⟨p,hp,rfl⟩ := hz
    refine ⟨(A • p).im_pos,?_⟩
    change moebiusPlane A⁻¹ ((A • p).re,(A • p).im) ∈ Ω
    rw [moebiusPlane_actual,inv_smul_smul]
    exact hSΩ p hp
  calc
    _ = actualWeakPieceEnergy T X Y := by
      unfold actualWeakPieceEnergy
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hT,ae_restrict_of_ae (upperHalfPlane_ae_of_plane_ae (hX.and hY))]
        with z hz he
      rw [he.1 (htΩ z hz),he.2 (htΩ z hz)]
    _ = _ := actual_framed_weak_piece_energy A S gx gy

/-- A surviving tile has the same support area after the actual
isometric change of representatives and both native projections. -/
theorem actual_opening_unchanged_tile_support_area
    (Γ Γ' : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    [DiscreteTopology Γ'] [IsCancelSMul Γ' ℍ]
    (u : OrbitSurface Γ → ℂ) (v : OrbitSurface Γ' → ℂ)
    (hu : Continuous u) (A : SL(2,ℝ)) (S : Set ℍ) (hS : MeasurableSet S)
    (hInj : InjOn (OrbitSurface.projection Γ) S)
    (hInj' : InjOn (OrbitSurface.projection Γ') ((fun z : ℍ => A • z) '' S))
    (hSame : ∀ z ∈ S, v (OrbitSurface.projection Γ' (A • z)) = u (OrbitSurface.projection Γ z)) :
    OrbitSurface.area Γ'
        ((OrbitSurface.projection Γ' '' ((fun z : ℍ => A • z) '' S)) ∩ {q | v q ≠ 0}) =
      OrbitSurface.area Γ ((OrbitSurface.projection Γ '' S) ∩ {q | u q ≠ 0}) := by
  let R := S ∩ (u ∘ OrbitSurface.projection Γ) ⁻¹' {0}ᶜ
  have hR : MeasurableSet R := hS.inter ((hu.comp (OrbitSurface.continuous_projection Γ)).measurable
    ((isClosed_singleton (x := (0:ℂ))).isOpen_compl.measurableSet))
  have hEq : (OrbitSurface.projection Γ '' S) ∩ {q | u q ≠ 0} =
      OrbitSurface.projection Γ '' R := by
    ext q
    constructor
    · rintro ⟨⟨z,hz,rfl⟩,hq⟩
      exact ⟨z,⟨hz,hq⟩,rfl⟩
    · rintro ⟨z,⟨hz,hq⟩,rfl⟩
      exact ⟨⟨z,hz,rfl⟩,hq⟩
  have hEq' : (OrbitSurface.projection Γ' '' ((fun z : ℍ => A • z) '' S)) ∩ {q | v q ≠ 0} =
      OrbitSurface.projection Γ' '' ((fun z : ℍ => A • z) '' R) := by
    ext q
    constructor
    · rintro ⟨⟨p,⟨z,hz,rfl⟩,rfl⟩,hq⟩
      have hq' : v (OrbitSurface.projection Γ' (A • z)) ≠ 0 := hq
      exact ⟨A • z,⟨z,⟨hz,by
        change u (OrbitSurface.projection Γ z) ≠ 0
        exact hSame z hz ▸ hq'⟩,rfl⟩,rfl⟩
    · rintro ⟨p,⟨z,⟨hz,hq⟩,rfl⟩,rfl⟩
      refine ⟨⟨A • z,⟨z,hz,rfl⟩,rfl⟩,?_⟩
      change v (OrbitSurface.projection Γ' (A • z)) ≠ 0
      rw [hSame z hz]
      exact hq
  have hRA : MeasurableSet ((fun z : ℍ => A • z) '' R) :=
    (Homeomorph.smul A).measurableEmbedding.measurableSet_image.mpr hR
  have hm : MeasurePreserving (fun z : ℍ => A • z) volume volume :=
    measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ A) volume
  rw [hEq,hEq',OrbitSurface.area_image Γ hR (hInj.mono inter_subset_left),
    OrbitSurface.area_image Γ' hRA (hInj'.mono (image_mono inter_subset_left))]
  rw [←hm.measure_preimage hRA.nullMeasurableSet]
  congr 1
  exact Set.preimage_image_eq _ (show Function.Injective (fun z : ℍ => A • z) from
    (Homeomorph.smul A).injective)

end WP.V5.CuspOpening
