import Papers.WP.Proof.Geometry.ActualCutRestrictionH1.ActualCutFormEnergy
import Papers.WP.Proof.Spectral.Cheeger.RelaxedCheegerCenteredMass
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicSlopeMeasurable

/-! With an empty physical cut the canonical piece is isometric to the
complete original quotient and carries its original hyperbolic area. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Set MeasureTheory WP.Analysis.MetricRelaxation WP.Analysis.RelaxedCheeger
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.V5.Stage1.FermiCollar
open scoped ENNReal UpperHalfPlane MatrixGroups _root_.Topology

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] (z : ℍ)

local notation "F" => (∅ : Finset (Classes.Primitive Δ))
local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "X" => Space Γ C
local notation "ν" => canonicalArea Γ C

omit [IsCancelSMul Δ ℍ] in
private theorem emptyCutAmbientMap_isometry : Isometry (closedPieceAmbientMap Δ F z) := by
  apply Isometry.of_dist_eq
  intro p q
  obtain ⟨x, hx⟩ := OrbitSurface.projection_surjective Γ p.val
  obtain ⟨y, hy⟩ := OrbitSurface.projection_surjective Γ q.val
  change dist (ambientMap Δ F z p.val) (ambientMap Δ F z q.val) = dist p.val q.val
  rw [← hx, ← hy, ambientMap_project, ambientMap_project, OrbitSurface.dist_projection,
    OrbitSurface.dist_projection, pieceGroup_empty]

/-- The uncut canonical carrier and the original complete quotient have the
same distance, via the usual closed-piece ambient map. -/
def emptyCutIsometry : X ≃ᵢ OrbitSurface Δ where
  toEquiv := Equiv.ofBijective (closedPieceAmbientMap Δ F z) ⟨
    (emptyCutAmbientMap_isometry Δ z).injective, fun y => by
      obtain ⟨x, rfl⟩ := OrbitSurface.projection_surjective Δ y
      have hmem : OrbitSurface.projection Γ x ∈ imageDomain Γ C :=
        ⟨x, by simp, rfl⟩
      exact ⟨⟨OrbitSurface.projection Γ x, hmem⟩, ambientMap_project Δ F z x⟩⟩
  isometry_toFun := emptyCutAmbientMap_isometry Δ z

omit [IsCancelSMul Δ ℍ] in
@[simp] theorem emptyCutIsometry_project (p₀ : C) (x : ℍ) :
    emptyCutIsometry Δ z (projection Γ C p₀ x) = OrbitSurface.projection Δ x := by
  change ambientMap Δ F z (projection Γ C p₀ x).val = _
  rw [projection_val_of_mem Γ C p₀ x (by simp), ambientMap_project]

/-- The uncut isometry preserves the same hyperbolic area used in the
original relaxed perimeter and weak energy. -/
theorem emptyCutIsometry_measurePreserving :
    MeasurePreserving (emptyCutIsometry Δ z) ν (OrbitSurface.area Δ) := by
  have hm := (emptyCutIsometry Δ z).continuous.measurable
  refine ⟨hm, Measure.ext fun A hA => ?_⟩
  let f := A.indicator (1 : OrbitSurface Δ → ℝ≥0∞)
  have hf : Measurable f := measurable_const.indicator hA
  rw [← lintegral_indicator_one hA, ← lintegral_indicator_one hA, lintegral_map hf hm]
  change (∫⁻ x, f (closedPieceAmbientMap Δ F z x) ∂ν) = ∫⁻ x, f x ∂OrbitSurface.area Δ
  rw [actual_cut_density_integral Δ F z f hf, pieceDomain_empty, inter_univ]
  have hdomain : OrbitSurface.fundamentalDomain Γ = OrbitSurface.fundamentalDomain Δ := by
    have heq (D : Subgroup SL(2, ℝ)) [DiscreteTopology D] [IsCancelSMul D ℍ] (hD : D = Δ) :
        OrbitSurface.fundamentalDomain D = OrbitSurface.fundamentalDomain Δ := by
      subst D
      rfl
    exact heq Γ (pieceGroup_empty Δ z)
  rw [hdomain]
  exact (lintegral_map hf (OrbitSurface.measurable_projection Δ)).symm

section Metric

variable {U V : Type*} [MetricSpace U] [MetricSpace V]

/-- The pointwise local slope transports across a bijective isometry. -/
theorem localSlope_comp_isometryEquiv (e : U ≃ᵢ V) (f : V → ℝ) (x : U) :
    localSlope (f ∘ e) x = localSlope f (e x) := by
  unfold localSlope
  apply iInf_congr
  intro r
  let E : {y : U // y ≠ x ∧ dist y x < r.val} ≃
      {y : V // y ≠ e x ∧ dist y (e x) < r.val} :=
    e.toEquiv.subtypeEquiv (fun y => by
      change (y ≠ x ∧ dist y x < r.val) ↔ (e y ≠ e x ∧ dist (e y) (e x) < r.val)
      rw [e.isometry.dist_eq, e.injective.ne_iff])
  rw [← E.surjective.iSup_comp]
  apply iSup_congr
  intro y
  change ENNReal.ofReal (|f (e y.val) - f (e x)| / dist y.val x) =
    ENNReal.ofReal (|f (e y.val) - f (e x)| / dist (e y.val) (e x))
  rw [e.isometry.dist_eq]

end Metric

/-- The centered mass and integrated slope of an ambient test are computed
on the identical measure and metric of the uncut canonical carrier. -/
theorem emptyCut_centeredL1Mass_and_slope (u : OrbitSurface Δ → ℝ) (hu : Continuous u) :
    centeredL1Mass ν (u ∘ emptyCutIsometry Δ z) = centeredL1Mass (OrbitSurface.area Δ) u ∧
      (∫⁻ x, localSlope (u ∘ emptyCutIsometry Δ z) x ∂ν) =
        ∫⁻ x, localSlope u x ∂OrbitSurface.area Δ := by
  have hpres := emptyCutIsometry_measurePreserving Δ z
  refine ⟨?_, ?_⟩
  · unfold centeredL1Mass
    apply iInf_congr
    intro c
    exact hpres.lintegral_comp (hu.measurable.sub measurable_const).enorm
  · simp_rw [localSlope_comp_isometryEquiv]
    exact hpres.lintegral_comp (measurable_localSlope_of_continuous _ hu)

end WP.Spectral.RelativeGeodesic
