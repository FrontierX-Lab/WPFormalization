import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualCuspFamiliesPlacement
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualCuspClassTerminalBlock
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualPositiveCuspFrames
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualCuspTailSeparation
import Papers.WP.Proof.Geometry.ActualJointCuspCylinders

/-! Assemble the exact terminal data of the finitely many original cusp
classes using one actual ambient placement and separated closed tails. -/

noncomputable section
set_option autoImplicit false
open Function Set Topology
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.External.ShortLoopStraighteningGeometry

namespace WP.Spectral.RelativeGeodesic

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "π" => OrbitSurface.projection Γ

include hz in
/-- Construct all exact cusp terminal blocks after a single original
placement. All local motions are supported in the selected closed tails. -/
theorem exists_actual_original_cusp_class_terminal_blocks_of_aligned {m : ℕ}
    (n : Fin m → ℕ) (c : Fin m → ParabolicCuspClass Γ) (hc : Injective c)
    (f : (j : Fin m) → Fin (n j) → ClosedLoop (Space Γ C))
    (e : ℝ) (he : 0 < e) (heMax : e ≤ finiteCutCuspDepth Δ F z hz / 2)
    (q : (j : Fin m) → Fin (n j) → ℝ → ℍ)
    (reverse : (j : Fin m) → Fin (n j) → Bool)
    (hq : ∀ j i, ContDiff ℝ ∞ (fun t => (q j i t : ℂ)))
    (hReg : ∀ j i t, deriv (fun t => (q j i t : ℂ)) t ≠ 0)
    (hSimple : ∀ j i, InjOn (π ∘ q j i) (Ico (0 : ℝ) 1))
    (hDeck : ∀ j i t, q j i (t + 1) = positiveCuspDeck Γ (c j) • q j i t)
    (hProj : ∀ j i (t : unitInterval),
      π (q j i (if reverse j i then -t.val else t.val)) = ((f j i).map t).val)
    (hInterior : ∀ j i t, π (q j i t) ∈ interior (imageDomain Γ C))
    (hOld : Pairwise (fun a b : (Σ j : Fin m, Fin (n j)) =>
      Disjoint (range (π ∘ q a.1 a.2)) (range (π ∘ q b.1 b.2)))) :
    ∃ (A : CompactCutIsotopy Γ C) (B : (j : Fin m) → CuspClassTerminalBlock (f j)),
      (∀ j, (B j).initialMotion = A) ∧
      (∀ j k, (B j).region k ⊆ closure (cuspClassRegionAt Γ e (c j))) ∧
      Pairwise (fun j l => ∀ k, Disjoint ((B j).region k) ((B l).region k)) ∧
      ∀ j i, range (fun t : ℝ => π (A.coverLift (1,q j i t))) ⊆
        closure (cuspClassRegionAt Γ e (c j)) := by
  let γ (j : Fin m) := positiveCuspDeck Γ (c j)
  let P (j : Fin m) := cuspClassFrame Γ (c j)
  let L (j : Fin m) := |cuspClassShift Γ (c j)|
  have hL (j : Fin m) : 0 < L j := abs_pos.mpr (cuspClassShift_ne_zero Γ (c j))
  have hSmall : e < 1 / 4 := by linarith [finiteCutCuspDepth_lt_quarter Δ F z hz]
  have hRegion (j : Fin m) : cuspRegion Γ e (γ j) ⊆ interior (imageDomain Γ C) := by
    rw [positiveCuspDeck_region, ← componentOrbitImage_eq_domain_interior Δ F z hz]
    exact subset_closure.trans ((closure_cuspClassRegionAt_mono Γ (c j) heMax).trans
      (finiteCut_closed_cusp_inside Δ F z hz (c j)))
  have hClass : Pairwise (fun j l => ∀ a : Γ,
      ((a⁻¹ * γ l * a : Γ) : SL(2, ℝ)) ∉ Subgroup.zpowers (γ j).val) :=
    fun _ _ hjl => positiveCuspDeck_excludes_other_zpowers Γ (hc.ne hjl)
  obtain ⟨A,r,hDistinct,hDepth,hPlaced⟩ :=
    exists_actual_cusp_families_placement Δ F z hz n γ
      (fun j => positiveCuspDeck_primitive Γ (c j)) P L hL
      (fun j => positiveCuspDeck_frame Γ (c j)) e he hSmall hRegion
      q hq hReg hSimple hDeck hInterior hOld hClass
  have hExact (j : Fin m) (i : Fin (n j)) : cuspCutHeight (cuspClassShift Γ (c j)) e < -r j i := by
    have h := hDepth j i
    change r j i < -cuspCutHeight |cuspClassShift Γ (c j)| e at h
    simp only [cuspCutHeight, abs_abs] at h ⊢
    linarith only [h]
  have hEach (j : Fin m) := exists_actual_cusp_class_terminal_block_of_placed Δ F z hz
    (f j) (c j) A (γ j) (L j) e he heMax (positiveCuspDeck_frame Γ (c j))
    (q j) (reverse j) (hq j) (hDeck j) (hProj j) (fun i => -r j i)
    (neg_injective.comp (hDistinct j)) (hExact j) (by
      intro i
      simpa only [neg_neg, originalCuspChartPoint_eq, ite_true] using hPlaced j i)
  choose B hCommon hSupport using hEach
  refine ⟨A,B,hCommon,hSupport,fun j l hjl k => ?_,?_⟩
  · exact (cuspClassClosedTails_pairwiseDisjoint Γ e he hSmall (hc.ne hjl)).mono
      (hSupport j k) (hSupport l k)
  · intro j i x hx
    obtain ⟨t, ht⟩ := hx
    have hOn := (hPlaced j i).subset (mem_range_self t)
    obtain ⟨s, hs⟩ := hOn
    change π (A.coverLift (1, q j i t)) = x at ht
    rw [← ht, ← hs]
    apply subset_closure
    rw [← positiveCuspDeck_region,
      ← range_actualOpenCuspCylinder Γ (γ j) (P j) (L j)
        (positiveCuspDeck_frame Γ (c j)) (hL j).ne' e he]
    have hCut : cuspCutHeight (L j) e < -r j i := by linarith [hDepth j i]
    refine ⟨((s : AddCircle (L j)), ⟨-r j i, hCut⟩), ?_⟩
    change actualCylinderInclusion Γ (γ j) (P j) (L j)
      (positiveCuspDeck_frame Γ (c j)) ((s : AddCircle (L j)), -r j i) =
      π (originalCuspChartPoint (P j) true (r j i) s)
    rw [originalCuspChartPoint_eq]
    change actualCylinderInclusion Γ (γ j) (P j) (L j)
      (positiveCuspDeck_frame Γ (c j)) ((s : AddCircle (L j)), -r j i) =
      actualAmbientCuspMap Γ (P j) 0 ((if True then r j i else -r j i), s)
    simpa only [zero_sub, ite_true] using
      (actualAmbientCuspMap_eq_cylinder Γ (γ j) (P j) (L j)
        (positiveCuspDeck_frame Γ (c j)) 0 (r j i, s)).symm

end WP.Spectral.RelativeGeodesic
