import Papers.WP.Proof.Geometry.ActualCallerWeakLift.ActualNativeWeakPatchCover
import Papers.WP.Proof.Geometry.ActualCallerTrialDescent.ActualCallerBandFibres

/-! All real child-deck patches are accounted for by the saturations of the
ORIGINAL finite native period cells. True signed deck powers reduce the full
real angular coordinate to [0,1), without discarding any physical band point. -/

noncomputable section

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut

theorem actual_lift_point_of_framed_strip (Gamma : Subgroup SL(2, ℝ))
    [IsCancelSMul Gamma ℍ] (c : Classes.Primitive Gamma) (delta : Gamma)
    (lo hi : ℝ) (x : ℍ)
    (hx : (x.re, x.im) ∈ framedOpenSet (actualCutLiftFrame Gamma c delta)
      (physicalFermiStrip (Classes.length Gamma c) lo hi)) :
    ∃ p ∈ openCylinder lo hi, (actualCutLiftFermiChart Gamma c delta).symm p = x := by
  let A := actualCutLiftFrame Gamma c delta
  let ell := Classes.length Gamma c
  let e := actualCutLiftFermiChart Gamma c delta
  let p := physicalFermiInverse ell (moebiusPlane A⁻¹ (x.re, x.im))
  have hp : p ∈ openCylinder lo hi := physicalFermiInverse_maps_strip ell lo hi hx.2
  refine ⟨p, hp, ?_⟩
  have hpair : ((e.symm p).re, (e.symm p).im) = (x.re, x.im) := by
    rw [actualCutLiftFermiChart_symm_frame, ← moebiusPlane_actual]
    change moebiusPlane A (fermiPlane ell p) = (x.re, x.im)
    rw [fermiPlane_physicalFermiInverse ell (Classes.length_pos Gamma c).ne' _ hx.2.1,
      moebiusPlane_inv_right A (x.re, x.im) x.im_pos]
  exact UpperHalfPlane.ext (Complex.ext (congrArg Prod.fst hpair) (congrArg Prod.snd hpair))

theorem actual_native_period_cell_saturation_cover (Gamma : Subgroup SL(2, ℝ))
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
    ∀ lo hi : B → ℝ,
      (∀ k, (e k).symm '' (Icc (lo k) (hi k) ×ˢ (univ : Set ℝ)) ⊆ C) →
      (∀ k, (lo k = 0 ∧ hi k = R k + 1) ∨ (lo k = -(R k + 1) ∧ hi k = 0)) →
      interior C ⊆ interior (actualTrimmedPieceDomain Gamma F z b) ∪
        ⋃ k : B, OrbitSurface.projection K ⁻¹' (OrbitSurface.projection K ''
          ((e k).symm '' (Ioo (lo k) (hi k) ×ˢ Ico (0 : ℝ) 1))) := by
  dsimp only
  intro lo hi hfull hside x hx
  let K := pieceGroup Gamma F z
  let B := ConnectedComponents (boundary K (pieceDomain Gamma F z))
  let lift := boundaryComponentLift Gamma F hs hd z hz
  let ell := finiteCutBoundaryPeriod Gamma F hs hd z hz
  let e := fun k : B => actualCutLiftFermiChart Gamma (lift k).val.1.val (lift k).val.2
  let A := fun k : B => actualCutLiftFrame Gamma (lift k).val.1.val (lift k).val.2
  obtain htrim | ⟨k, gamma, hpatch⟩ := actual_native_band_deck_cover Gamma F hs hd z hz b hb hsmall
    lo hi hfull hside x hx
  · exact Or.inl htrim
  right
  let Y := (gamma : SL(2, ℝ))⁻¹ • x
  have hY : (Y.re, Y.im) ∈ framedOpenSet (A k) (physicalFermiStrip (ell k) (lo k) (hi k)) := by
    have h := hpatch.2
    change moebiusPlane (gamma : SL(2, ℝ))⁻¹ (x.re, x.im) ∈
      framedOpenSet (A k) (physicalFermiStrip (ell k) (lo k) (hi k)) at h
    rwa [moebiusPlane_actual] at h
  obtain ⟨p, hp, he⟩ := actual_lift_point_of_framed_strip Gamma (lift k).val.1.val
    (lift k).val.2 (lo k) (hi k) Y hY
  have hnormalize := actual_caller_projection_normalize_angle Gamma F hs hd z hz
    (lift k).val.1.val (lift k).val.1.property (lift k).val.2 (lift k).property p
  have hYproj : OrbitSurface.projection K Y = OrbitSurface.projection K x := by
    change OrbitSurface.projection K (gamma⁻¹ • x) = _
    exact OrbitSurface.projection_smul K gamma⁻¹ x
  have hproj : OrbitSurface.projection K ((e k).symm (p.1, Int.fract p.2)) =
      OrbitSurface.projection K x :=
    hnormalize.trans ((congrArg (OrbitSurface.projection K) he).trans hYproj)
  exact mem_iUnion.mpr ⟨k, ⟨(e k).symm (p.1, Int.fract p.2),
    ⟨(p.1, Int.fract p.2), ⟨hp, Int.fract_nonneg _, Int.fract_lt_one _⟩, rfl⟩, hproj⟩⟩

end WP.V5.Stage1.FermiCollar
