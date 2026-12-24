import Papers.WP.Proof.Geometry.ActualCallerTrialDescent.ActualCallerBandFunction
import Papers.WP.Proof.Geometry.ActualCallerTrialDescent.ActualDomainFunctionL2Descent
import Papers.WP.Proof.Geometry.ActualDomainInjectiveCell.ActualCallerCellL2

/-! The whole actual physical band has the same quotient image as its true
half-open angular period cell. A genuine weighted L2 trial therefore descends
with L2 on the entire actual child band, not merely a chosen coordinate cell. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain

variable (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (z : ℍ) (hz : z ∈ cutOpen Gamma F) (c : Classes.Primitive Gamma) (hc : c ∈ F)
    (delta : Gamma) (hfrontier : axisLift Gamma c delta ⊆ frontier (pieceDomain Gamma F z))
    (C : Set ℍ) (base : C) (lo hi : ℝ)
    (hsub : (actualCutLiftFermiChart Gamma c delta).symm ''
      (Icc lo hi ×ˢ (univ : Set ℝ)) ⊆ C)

include hs hd hz hc hfrontier hsub

theorem actual_child_band_period_cell_image :
    projection (pieceGroup Gamma F z) C base ''
      ((actualCutLiftFermiChart Gamma c delta).symm '' (Icc lo hi ×ˢ Ico (0 : ℝ) 1)) =
    projection (pieceGroup Gamma F z) C base ''
      ((actualCutLiftFermiChart Gamma c delta).symm '' (Icc lo hi ×ˢ (univ : Set ℝ))) := by
  apply Subset.antisymm
  · exact image_mono (image_mono (prod_mono Subset.rfl (subset_univ _)))
  · rintro q ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    refine ⟨(actualCutLiftFermiChart Gamma c delta).symm (p.1, Int.fract p.2),
      ⟨(p.1, Int.fract p.2), ⟨hp.1, Int.fract_nonneg _, Int.fract_lt_one _⟩, rfl⟩, ?_⟩
    apply Subtype.ext
    rw [projection_val_of_mem _ C base _ (hsub
        ⟨(p.1, Int.fract p.2), ⟨hp.1, mem_univ _⟩, rfl⟩),
      projection_val_of_mem _ C base _ (hsub ⟨p, hp, rfl⟩)]
    exact actual_caller_projection_normalize_angle Gamma F hs hd z hz c hc delta hfrontier p

theorem actual_child_band_L2_function
    (hInv : Invariant (pieceGroup Gamma F z) C) (hC : IsClosed C)
    (hwidth : ∀ r ∈ Icc lo hi, |r| <
      Real.arsinh (1 / Real.sinh (Classes.length Gamma c / 2)))
    (w : Plane → ℂ) (hp : cylinderPeriodic w)
    (hw : MemLp w 2 ((physicalFermiArea (Classes.length Gamma c)).restrict
      (Icc lo hi ×ˢ Ico (0 : ℝ) 1))) :
    ∃ U : Space (pieceGroup Gamma F z) C → ℂ,
      (∀ p : Plane, p.1 ∈ Icc lo hi →
        U (projection (pieceGroup Gamma F z) C base
          ((actualCutLiftFermiChart Gamma c delta).symm p)) = w p) ∧
      MemLp U 2 ((canonicalArea (pieceGroup Gamma F z) C).restrict
        (projection (pieceGroup Gamma F z) C base ''
          ((actualCutLiftFermiChart Gamma c delta).symm ''
            (Icc lo hi ×ˢ (univ : Set ℝ))))) := by
  obtain ⟨U, hU⟩ := actual_child_band_function Gamma F hs hd z hz c hc delta hfrontier
    C base lo hi hwidth hsub w hp
  refine ⟨U, hU, ?_⟩
  let e := actualCutLiftFermiChart Gamma c delta
  let P : Set Plane := Icc lo hi ×ˢ Ico (0 : ℝ) 1
  let S := e.symm '' P
  have hS : MeasurableSet S := e.symm.measurableEmbedding.measurableSet_image.mpr
    (measurableSet_Icc.prod measurableSet_Ico)
  have hinj := actual_child_lift_closed_cell_projection_inj Gamma F z c delta
    (hs c hc) lo hi hwidth
  have hmap := e.symm.measurableEmbedding.restrict_map
    (physicalFermiArea (Classes.length Gamma c)) (e.symm '' P)
  rw [(actualCutLiftFermiChart_symm_measurePreserving Gamma c delta).map_eq,
    preimage_image_eq _ e.symm.injective] at hmap
  have hsource : MemLp (U ∘ projection (pieceGroup Gamma F z) C base) 2
      (volume.restrict S) := by
    rw [show S = e.symm '' P from rfl, hmap]
    apply e.symm.measurableEmbedding.memLp_map_measure_iff.mpr
    refine (memLp_congr_ae ?_).mp hw
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Ico)] with p hpr
    exact (hU p hpr.1).symm
  have hlp := actual_domain_piece_memLp (pieceGroup Gamma F z) C hInv hC base S hS
    ((image_mono (prod_mono Subset.rfl (subset_univ _))).trans hsub) hinj U hsource
  have he := actual_child_band_period_cell_image Gamma F hs hd z hz c hc delta hfrontier
    C base lo hi hsub
  rwa [show S = (actualCutLiftFermiChart Gamma c delta).symm ''
      (Icc lo hi ×ˢ Ico (0 : ℝ) 1) from rfl, he] at hlp

end WP.V5.Stage1.FermiCollar
