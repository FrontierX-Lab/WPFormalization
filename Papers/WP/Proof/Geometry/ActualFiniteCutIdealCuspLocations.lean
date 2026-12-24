import Papers.WP.Proof.Geometry.FiniteFramedIdealCuspLocations
import Papers.WP.Proof.Geometry.ActualFiniteCutRelativeCuspCover

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain Axial.AxisClassification
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicGaussBonnet

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)
variable (hf : OrbitSurface.area Δ univ ≠ ⊤)
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))

local notation "Γ" => pieceGroup Δ F z
local notation "o" => finiteCutInteriorCoreCenter Δ F z hz hf
local notation "e" => finiteCutCoreDepth Δ F z hz
local notation "S" => relativeMeetingPrimitiveFinset Δ F z hz hf hs hd
local notation "D" => relativeFiniteCutDomain Δ F z hz hf

/-- Universal on any GIVEN same-object cover tuple. Every ideal point of the actual
true-domain closure is located at an actual meeting primitive cusp, with no polygon choice. -/
theorem relative_ideal_points_from_given_cusp_cover
    (P : S → SL(2, ℝ)) (q Y : S → ℝ)
    (hdata : ∀ i : S, q i ≠ 0 ∧
      (inFrame (P i) (i.val : SL(2, ℝ)) = unipotent (q i) ∨
        inFrame (P i) (i.val : SL(2, ℝ)) = -unipotent (q i)) ∧
      |q i| / (2 * Real.sinh e) < Y i)
    (K : Set ℍ) (hK : IsCompact K)
    (hcover : D ⊆ K ∪ ⋃ i : S, {x : ℍ | Y i < ((P i)⁻¹ • x).im}) :
    ∀ v ∈ closure (klein '' D), ‖v‖ = 1 →
      ∃ i : S, i.val ∈ primitiveParabolics Γ ∧
        (closedCuspLiftAtDepth Γ i.val e ∩ D).Nonempty ∧
        v ∈ closure (klein '' closedCuspLiftAtDepth Γ i.val e) ∧
        v = kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P i)) Complex.I ∧
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (i.val : SL(2, ℝ))) v = v ∧
        (∀ w : ℂ, ‖w‖ = 1 → w ∈ closure (klein '' closedCuspLiftAtDepth Γ i.val e) → w = v) ∧
        (∀ w : ℂ, ‖w‖ ≤ 1 →
          kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (i.val : SL(2, ℝ))) w = w → w = v) := by
  have he := finiteCutCoreDepth_pos Δ F z hz
  have hY (i : S) : 0 < Y i :=
    (div_pos (abs_pos.mpr (hdata i).1)
      (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr he))).trans (hdata i).2.2
  intro v hv hvnorm
  obtain ⟨i, hi, hpole⟩ := ideal_in_finite_framed_height_cover D K hK P Y hY hcover v hv hvnorm
  have hm := (mem_relativeMeetingPrimitiveFinset Δ F z hz hf hs hd i.val).mp i.property
  have hsub : {x : ℍ | Y i < ((P i)⁻¹ • x).im} ⊆ closedCuspLiftAtDepth Γ i.val e := by
    intro x hx
    have hdisp : x ∈ displacementRegion i.val e := by
      rw [displacementRegion_horoball (P i) i.val (q i) e he (hdata i).2.1]
      exact ⟨(P i)⁻¹ • x, (hdata i).2.2.trans hx, smul_inv_smul (P i) x⟩
    change dist x ((i.val : SL(2, ℝ)) • x) < 2 * e at hdisp
    exact hdisp.le
  refine ⟨i, hm.1, hm.2, closure_mono (image_mono hsub) hi, hpole, ?_, ?_, ?_⟩
  · rw [hpole]
    exact framed_parabolic_klein_pole_fixed (P i) i.val (q i) (hdata i).2.1
  · intro w hwnorm hw
    exact (ideal_mem_closed_displacement_klein_eq_pole (P i) i.val (q i) e (hdata i).1 he
      (hdata i).2.1 w hwnorm hw).trans hpole.symm
  · intro w hwnorm hfix
    exact (framed_parabolic_klein_fixed_unique (P i) i.val (q i) (hdata i).1
      (hdata i).2.1 w hwnorm hfix).trans hpole.symm

/-- The original TRUE cover producer is selected once and every original field retained.
The new conclusion is universal on its true closure, so any existing cycle/region can use it. -/
theorem exists_actual_relative_ideal_cusp_locations :
    ∃ (P : S → SL(2, ℝ)) (q Y : S → ℝ) (Fhigh : S → Finset Γ),
      (∀ i : S, q i ≠ 0 ∧
        (inFrame (P i) (i.val : SL(2, ℝ)) = unipotent (q i) ∨
          inFrame (P i) (i.val : SL(2, ℝ)) = -unipotent (q i)) ∧
        |q i| / (2 * Real.sinh e) < Y i ∧
        ∀ x : ℍ, Y i < ((P i)⁻¹ • x).im →
          (x ∈ D ↔ x ∈ pieceDomain Δ F z ∧
            ∀ a ∈ Fhigh i, dist x o ≤ dist x (a • o))) ∧
      ∃ K : Set ℍ, IsCompact K ∧ ∃ R : ℝ, 0 < R ∧ K ⊆ closedBall o R ∧
        relativeFiniteCutCoreLift Δ F z hz hf ⊆ K ∧
        (∀ i : S, D ∩ closedCuspLiftAtDepth Γ i.val e ∩
          {x : ℍ | ((P i)⁻¹ • x).im ≤ Y i} ⊆ K) ∧
        (D ⊆ K ∪ ⋃ i : S, {x : ℍ | Y i < ((P i)⁻¹ • x).im}) ∧
        ∀ v ∈ closure (klein '' D), ‖v‖ = 1 →
          ∃ i : S, i.val ∈ primitiveParabolics Γ ∧
            (closedCuspLiftAtDepth Γ i.val e ∩ D).Nonempty ∧
            v ∈ closure (klein '' closedCuspLiftAtDepth Γ i.val e) ∧
            v = kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P i)) Complex.I ∧
            kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (i.val : SL(2, ℝ))) v = v ∧
            (∀ w : ℂ, ‖w‖ = 1 → w ∈ closure (klein '' closedCuspLiftAtDepth Γ i.val e) →
              w = v) ∧
            (∀ w : ℂ, ‖w‖ ≤ 1 →
              kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (i.val : SL(2, ℝ))) w = w →
                w = v) := by
  obtain ⟨P, q, Y, Fhigh, hdata, K, hK, R, hR, hball, hcore, hlow, hcover⟩ :=
    exists_relative_finiteCut_compact_low_cusp_cover Δ F z hz hf hs hd
  refine ⟨P, q, Y, Fhigh, hdata, K, hK, R, hR, hball, hcore, hlow, hcover, ?_⟩
  exact relative_ideal_points_from_given_cusp_cover Δ F z hz hf hs hd P q Y
    (fun i => ⟨(hdata i).1, (hdata i).2.1, (hdata i).2.2.1⟩) K hK hcover

end WP.Geometry.HyperbolicModel.FiniteCut
