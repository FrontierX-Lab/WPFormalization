import Papers.WP.Proof.Geometry.ActualCallerTrialDescent.ActualCallerBandL2
import Papers.WP.Proof.Geometry.ActualNativeCollarFamily.ActualNativeCollarsDisjoint

/-! A full actual caller band is a compact image of the true closed radial
and angular cell, by the original signed deck period. Different physical
boundary components give genuinely disjoint band point sets. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain

theorem actual_caller_full_band_isCompact (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (z : ℍ) (hz : z ∈ cutOpen Gamma F) (c : Classes.Primitive Gamma) (hc : c ∈ F)
    (delta : Gamma) (hfrontier : axisLift Gamma c delta ⊆ frontier (pieceDomain Gamma F z))
    (base : pieceDomain Gamma F z) (lo hi : ℝ)
    (hsub : (actualCutLiftFermiChart Gamma c delta).symm ''
      (Icc lo hi ×ˢ (univ : Set ℝ)) ⊆ pieceDomain Gamma F z) :
    IsCompact (projection (pieceGroup Gamma F z) (pieceDomain Gamma F z) base ''
      ((actualCutLiftFermiChart Gamma c delta).symm '' (Icc lo hi ×ˢ (univ : Set ℝ)))) := by
  let K := pieceGroup Gamma F z
  let C := pieceDomain Gamma F z
  let e := actualCutLiftFermiChart Gamma c delta
  let S := Icc lo hi ×ˢ Icc (0 : ℝ) 1
  let j : S → Space K C := fun p => projection K C base (e.symm p)
  have hj : Continuous j := by
    apply continuous_induced_rng.mpr
    have he : (fun p : S => (j p).val) = fun p : S => OrbitSurface.projection K (e.symm p) := by
      funext p
      exact projection_val_of_mem K C base _ (hsub ⟨p, ⟨p.property.1, mem_univ _⟩, rfl⟩)
    change Continuous (fun p : S => (j p).val)
    rw [he]
    exact (OrbitSurface.continuous_projection K).comp
      (e.symm.continuous.comp continuous_subtype_val)
  have hcompact : IsCompact S := isCompact_Icc.prod isCompact_Icc
  let := isCompact_iff_compactSpace.mp hcompact
  have hrange : range j = projection K C base '' (e.symm '' S) := by
    ext q
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨e.symm p, ⟨p, p.property, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨⟨p, hp⟩, rfl⟩
  have heq : projection K C base '' (e.symm '' S) =
      projection K C base '' (e.symm '' (Icc lo hi ×ˢ (univ : Set ℝ))) := by
    apply Subset.antisymm
    · exact image_mono (image_mono (prod_mono Subset.rfl (subset_univ _)))
    · rw [← actual_child_band_period_cell_image Gamma F hs hd z hz c hc delta hfrontier
        C base lo hi hsub]
      exact image_mono (image_mono (prod_mono Subset.rfl Ico_subset_Icc_self))
  change IsCompact (projection K C base '' (e.symm '' (Icc lo hi ×ˢ (univ : Set ℝ))))
  rw [← heq, ← hrange]
  exact isCompact_range hj

end WP.V5.Stage1.FermiCollar
