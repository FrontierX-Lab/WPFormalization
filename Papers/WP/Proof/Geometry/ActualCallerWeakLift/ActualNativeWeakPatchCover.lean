import Papers.WP.Proof.Geometry.ActualCallerWeakLift.ActualCallerBandWeakLift
import Papers.WP.Proof.Geometry.ActualNativeCollarCover.ActualNativeCallerOpenCover
import Papers.WP.Proof.Geometry.ActualNativeCollarCover.ActualCallerRadialSign

/-! The ACTUAL original caller interior is covered by its literal trimmed
interior and REAL child-deck images of the chosen inward Fermi bands. The
selected half is recovered from actual connectedness, not an extra cover field. -/

noncomputable section

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut

theorem actual_native_band_deck_cover (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (z : ℍ) (hz : z ∈ cutOpen Gamma F) (b : ℝ)
    (hb : ∀ c ∈ F, Classes.length Gamma c < b) (hsmall : b ≤ (2 * Real.exp 1)⁻¹) :
    let K := pieceGroup Gamma F z
    let C := pieceDomain Gamma F z
    let B := ConnectedComponents (boundary K C)
    let lift := boundaryComponentLift Gamma F hs hd z hz
    let ell := finiteCutBoundaryPeriod Gamma F hs hd z hz
    let R := fun k : B => physicalTrimmingRadius (ell k) b
    let e := fun k : B => actualCutLiftFermiChart Gamma (lift k).val.1.val (lift k).val.2
    let A := fun k : B => actualCutLiftFrame Gamma (lift k).val.1.val (lift k).val.2
    ∀ lo hi : B → ℝ,
      (∀ k, (e k).symm '' (Icc (lo k) (hi k) ×ˢ (univ : Set ℝ)) ⊆ C) →
      (∀ k, (lo k = 0 ∧ hi k = R k + 1) ∨ (lo k = -(R k + 1) ∧ hi k = 0)) →
      ∀ x ∈ interior C, x ∈ interior (actualTrimmedPieceDomain Gamma F z b) ∨
        ∃ (k : B) (gamma : K), (x.re, x.im) ∈
          framedOpenSet (gamma : SL(2, ℝ))
            (framedOpenSet (A k) (physicalFermiStrip (ell k) (lo k) (hi k))) := by
  dsimp only
  intro lo hi hfull hside x hx
  let K := pieceGroup Gamma F z
  let C := pieceDomain Gamma F z
  let B := ConnectedComponents (boundary K C)
  let lift := boundaryComponentLift Gamma F hs hd z hz
  let ell := finiteCutBoundaryPeriod Gamma F hs hd z hz
  let R := fun k : B => physicalTrimmingRadius (ell k) b
  let e := fun k : B => actualCutLiftFermiChart Gamma (lift k).val.1.val (lift k).val.2
  let A := fun k : B => actualCutLiftFrame Gamma (lift k).val.1.val (lift k).val.2
  have hpoint (k : B) (p : Plane) (hp : p ∈ openCylinder (lo k) (hi k)) :
      (e k).symm p ∈ cutComponent Gamma F z := by
    rw [← pieceDomain_interior_eq_component Gamma F z hz]
    have hsub : (e k).symm '' openCylinder (lo k) (hi k) ⊆ C := by
      rintro _ ⟨q, hq, rfl⟩
      exact hfull k ⟨q, ⟨⟨hq.1.le, hq.2.le⟩, mem_univ _⟩, rfl⟩
    have hopen : IsOpen ((e k).symm '' openCylinder (lo k) (hi k)) :=
      (e k).symm.isOpenMap _
        ((isOpen_lt continuous_const continuous_fst).inter
          (isOpen_lt continuous_fst continuous_const))
    exact interior_maximal hsub hopen ⟨p, hp, rfl⟩
  obtain htrim | ⟨k, hcover⟩ := actual_trimmed_caller_native_tube_cover
    Gamma F hs hd z hz b hb hsmall x hx
  · exact Or.inl htrim
  right
  change OrbitSurface.projection K x ∈ OrbitSurface.projection K ''
    ((e k).symm '' {p : Plane | |p.1| < R k + 1}) at hcover
  obtain ⟨_, ⟨p, hp, rfl⟩, he⟩ := hcover
  change |p.1| < R k + 1 at hp
  let Y := (e k).symm p
  have hyI : Y ∈ interior C := by
    rw [← preimage_interior K C (pieceDomain_invariant Gamma F z)]
    change OrbitSurface.projection K Y ∈ interior (imageDomain K C)
    rw [he]
    change x ∈ OrbitSurface.projection K ⁻¹' interior (imageDomain K C)
    rwa [preimage_interior K C (pieceDomain_invariant Gamma F z)]
  have hY : Y ∈ C := interior_subset hyI
  have hnonzero : p.1 ≠ 0 := by
    have h := actual_caller_radial_ne_zero Gamma F z (lift k).val.1.val
      (lift k).val.1.property (lift k).val.2 Y
      ((pieceDomain_interior_eq_component Gamma F z hz) ▸ hyI)
    change ((e k) ((e k).symm p)).1 ≠ 0 at h
    simpa only [Homeomorph.apply_symm_apply] using h
  have hR : 0 < R k := physicalTrimmingRadius_pos _ b
    (finiteCutBoundaryPeriod_pos Gamma F hs hd z hz k) (hb _ (lift k).val.1.property)
  have hpc : p ∈ openCylinder (lo k) (hi k) := by
    rcases hside k with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    · have hw : (R k + 1 / 2, 0) ∈ openCylinder (lo k) (hi k) := by
        rw [hlo, hhi]
        constructor <;> linarith
      have hsigned := actual_closed_caller_radial_nonneg Gamma F z (lift k).val.1.val
        (lift k).val.1.property (lift k).val.2 ((e k).symm (R k + 1 / 2, 0))
        (hpoint k _ hw) (by
          change 0 < ((e k) ((e k).symm (R k + 1 / 2, 0))).1
          rw [Homeomorph.apply_symm_apply]
          linarith) Y hY
      have hp0 : 0 ≤ p.1 := by
        change 0 ≤ ((e k) ((e k).symm p)).1 at hsigned
        simpa only [Homeomorph.apply_symm_apply] using hsigned
      rw [hlo, hhi]
      exact ⟨lt_of_le_of_ne hp0 hnonzero.symm, (abs_lt.mp hp).2⟩
    · have hw : (-R k - 1 / 2, 0) ∈ openCylinder (lo k) (hi k) := by
        rw [hlo, hhi]
        constructor <;> linarith
      have hsigned := actual_closed_caller_radial_nonpos Gamma F z (lift k).val.1.val
        (lift k).val.1.property (lift k).val.2 ((e k).symm (-R k - 1 / 2, 0))
        (hpoint k _ hw) (by
          change ((e k) ((e k).symm (-R k - 1 / 2, 0))).1 < 0
          rw [Homeomorph.apply_symm_apply]
          linarith) Y hY
      have hp0 : p.1 ≤ 0 := by
        change ((e k) ((e k).symm p)).1 ≤ 0 at hsigned
        simpa only [Homeomorph.apply_symm_apply] using hsigned
      rw [hlo, hhi]
      exact ⟨(abs_lt.mp hp).1, lt_of_le_of_ne hp0 hnonzero⟩
  have hYframe : Y = A k • fermiPoint p.1 (ell k * p.2) :=
    actualCutLiftFermiChart_symm_frame Gamma (lift k).val.1.val (lift k).val.2 p
  have hV : (Y.re, Y.im) ∈ framedOpenSet (A k)
      (physicalFermiStrip (ell k) (lo k) (hi k)) := by
    refine ⟨Y.im_pos, ?_⟩
    change moebiusPlane (A k)⁻¹ (Y.re, Y.im) ∈ physicalFermiStrip (ell k) (lo k) (hi k)
    rw [moebiusPlane_actual, hYframe, inv_smul_smul]
    exact fermiPlane_maps_strip (ell k) (lo k) (hi k)
      (finiteCutBoundaryPeriod_pos Gamma F hs hd z hz k).ne' hpc
  obtain ⟨gamma, hgamma⟩ := (OrbitSurface.projection_eq_iff K Y x).mp he
  change (gamma : SL(2, ℝ)) • Y = x at hgamma
  refine ⟨k, gamma, x.im_pos, ?_⟩
  have hback : moebiusPlane (gamma : SL(2, ℝ))⁻¹ (x.re, x.im) ∈
      framedOpenSet (A k) (physicalFermiStrip (ell k) (lo k) (hi k)) := by
    rw [moebiusPlane_actual, ← hgamma, inv_smul_smul]
    exact hV
  exact hback

end WP.V5.Stage1.FermiCollar
