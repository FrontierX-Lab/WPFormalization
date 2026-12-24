import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicRailCrossingElimination
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicJointMotion

/-! Translate between two literal Fermi rails inside the same protected
finite-cut band while keeping every original longitudinal coordinate. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.External.ShortLoopStraighteningGeometry WP.V5.Stage1.FermiCollar

namespace WP.Spectral.RelativeGeodesic

/-- A protected open physical band permits an exact supported radial
translation from one of its actual Fermi rails to any other. -/
theorem exists_actual_cut_fermi_reference_translation
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (C : Set ℍ)
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (L : C(unitInterval, ℍ)) (hLift : ∀ t, OrbitSurface.projection Γ (L t) = f.map t)
    (γ : Γ) (hEnd : L 1 = (γ : SL(2, ℝ)) • L 0)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) (ρ : ℝ)
    (hρ : ρ ≤ Real.arsinh (1 / Real.sinh (translationLength (γ : SL(2, ℝ)) / 2)))
    (lo hi r R : ℝ) (hLo : -ρ < lo) (hHi : hi < ρ)
    (hr : r ∈ Ioo lo hi) (hR : R ∈ Ioo lo hi) (Protected : Set (OrbitSurface Γ)) :
    let P := conjugator γ hγ
    (∀ x ∈ Ioo lo hi, ∀ s : ℝ, OrbitSurface.projection Γ (P • fermiPoint x s) ∈
      interior (imageDomain Γ C) \ Protected) →
    ∃ M : CompactCutIsotopy Γ C,
      (∀ s : ℝ, M.coverLift (1,P • fermiPoint r s) = P • fermiPoint R s) ∧
      ∀ (t : unitInterval) z, OrbitSurface.projection Γ z ∈ Protected → M.coverLift (t,z) = z := by
  let P := conjugator γ hγ
  let a := min r R
  let b := max r R
  let l := (lo+a)/2
  let u := (b+hi)/2
  have ha : lo < a := lt_min hr.1 hR.1
  have hb : b < hi := max_lt hr.2 hR.2
  have hl : l < a := by dsimp [l]; linarith
  have hu : b < u := by dsimp [u]; linarith
  have hBounds : Icc l u ⊆ Ioo lo hi := by
    intro x hx
    exact ⟨(by dsimp [l]; linarith : lo < l).trans_le hx.1,
      hx.2.trans_lt (by dsimp [u]; linarith : u < hi)⟩
  have hS : Icc l u ⊆ {x : ℝ | |x| < ρ} := fun x hx =>
    abs_lt.mpr ⟨hLo.trans (hBounds hx).1,(hBounds hx).2.trans hHi⟩
  let d (t : ℝ) := Real.smoothTransition t * (R-r)
  have hd : ContDiff ℝ ∞ d := Real.smoothTransition.contDiff.mul contDiff_const
  have hd0 : d 0 = 0 := by simp [d,Real.smoothTransition.zero]
  have hd1 : d 1 = R-r := by simp [d,Real.smoothTransition.one]
  have hB (t : ℝ) : |d t| ≤ |R-r| := by
    rw [show |d t| = |Real.smoothTransition t * (R-r)| from rfl,abs_mul,
      abs_of_nonneg (Real.smoothTransition.nonneg t)]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one t)
  obtain ⟨move,hMove0,hMoveSmooth,hMoveInv,hFixed,hTranslate⟩ :=
    exists_supported_line_translation hl (min_le_max : a ≤ b) hu d hd hd0 (abs_nonneg _) hB
  dsimp only
  intro hAll
  obtain ⟨M,hFix,hAction⟩ := exists_actual_fermi_radial_motion (C := C) Γ f hf L hLift
    γ hEnd hγ ρ hρ (Icc l u) isCompact_Icc hS (fun x hx s => (hAll x (hBounds hx) s).1)
    move hMove0 hMoveSmooth hMoveInv (fun t x hx => hFixed t x (fun hx' => hx (Ioo_subset_Icc_self hx')))
  have hMove : move 1 r = R := by
    have hr0 : r ∈ Icc a b := ⟨min_le_left _ _,le_max_left _ _⟩
    have hR0 : R ∈ Icc a b := ⟨min_le_right _ _,le_max_right _ _⟩
    have he : r + d 1 = R := by rw [hd1]; ring
    exact (hTranslate 1 r hr0 (he.symm ▸ hR0)).trans he
  refine ⟨M,fun s => ?_,fun t z hz => ?_⟩
  · change M.coverLift (1,P • fermiPoint r s) = P • fermiPoint R s
    rw [M.coverLift_fermi_radial P ρ move hMove0 hMoveSmooth.continuous hAction 1 r s
      (abs_lt.mpr ⟨hLo.trans hr.1,hr.2.trans hHi⟩)]
    rw [show ((1 : unitInterval) : ℝ) = 1 from rfl,hMove]
  · apply M.coverLift_eq_self_of_projected_fixed
    intro v
    apply hFix
    rintro ⟨⟨x,b⟩,⟨hx,_⟩,he⟩
    obtain ⟨s,rfl⟩ := QuotientAddGroup.mk_surjective b
    rw [actualFermiCylinder_apply] at he
    exact (hAll x (hBounds hx) s).2 (he.symm ▸ hz)

end WP.Spectral.RelativeGeodesic
