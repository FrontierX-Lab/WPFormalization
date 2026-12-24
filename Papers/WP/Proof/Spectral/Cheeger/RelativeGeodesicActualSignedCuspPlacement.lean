import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualDeepCuspPlacement
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! Preserve the original parameter direction also when the written
parabolic deck has negative signed translation. -/

noncomputable section
set_option autoImplicit false
open Function Set Topology
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.External.ShortLoopStraighteningGeometry WP.Topology.SimpleLoopPrimitive

namespace WP.Spectral.RelativeGeodesic

private theorem original_cusp_unipotent_inv (L : ℝ) : (unipotent L)⁻¹ = unipotent (-L) := by
  apply Subtype.ext
  change Matrix.adjugate (unipotent L).val = (unipotent (-L)).val
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.adjugate_fin_two, unipotent]

/-- Inverting the written deck negates its true parabolic displacement in
the same original cusp frame. -/
theorem original_cusp_frame_inverse (P γ : SL(2, ℝ)) (L : ℝ)
    (hForm : inFrame P γ = unipotent L ∨ inFrame P γ = -unipotent L) :
    inFrame P γ⁻¹ = unipotent (-L) ∨ inFrame P γ⁻¹ = -unipotent (-L) := by
  have he : inFrame P γ⁻¹ = (inFrame P γ)⁻¹ := by
    unfold inFrame
    group
  rw [he]
  rcases hForm with h | h
  · exact Or.inl (h ▸ original_cusp_unipotent_inv L)
  · exact Or.inr (by rw [h, WP.Geometry.HyperbolicCollar.specialLinear_inv_neg,
      original_cusp_unipotent_inv])

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "π" => OrbitSurface.projection Γ

include hz in
/-- The original deep cusp motion preserves the written deck and
parametrization for either nonzero sign of the true parabolic period. -/
theorem exists_actual_original_signed_deep_cusp_placement {ι : Type*} [Finite ι]
    (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ) (P : SL(2, ℝ)) (L : ℝ) (hL : L ≠ 0)
    (hForm : inFrame P γ.val = unipotent L ∨ inFrame P γ.val = -unipotent L)
    (e : ℝ) (he : 0 < e) (heSmall : e < 1 / 4)
    (hInside : cuspRegion Γ e γ ⊆ interior (imageDomain Γ C))
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun t => (q t : ℂ)))
    (hReg : ∀ t, deriv (fun s => (q s : ℂ)) t ≠ 0)
    (hSimple : InjOn (π ∘ q) (Ico (0 : ℝ) 1)) (hDeck : ∀ t, q (t + 1) = γ • q t)
    (hInterior : ∀ t, π (q t) ∈ interior (imageDomain Γ C))
    (fixed : ι → ClosedLoop (OrbitSurface Γ)) (hNonNull : ∀ i, basedClass (fixed i) ≠ 1)
    (δ : ι → Γ) (lifts : ι → C(unitInterval, ℍ))
    (hLift : ∀ i, π ∘ lifts i = (fixed i).map)
    (hEnd : ∀ i, lifts i 1 = (δ i : SL(2, ℝ)) • lifts i 0)
    (hDis : ∀ i, Disjoint (fixed i).trace (range (π ∘ q)))
    (hOutside : ∀ i (c : Γ), ((c⁻¹ * δ i * c : Γ) : SL(2, ℝ)) ∉ Subgroup.zpowers γ.val) :
    ∃ (H : ℝ) (M : CompactCutIsotopy Γ C) (w : ℝ → ℍ),
      cuspCutHeight L e < H ∧
      (∀ t, w t = M.coverLift (1, q t)) ∧ (∀ t, w (t + 1) = γ • w t) ∧
      ContDiff ℝ ∞ (fun t => (w t : ℂ)) ∧ (∀ t, deriv (fun s => (w s : ℂ)) t ≠ 0) ∧
      InjOn (π ∘ w) (Ico (0 : ℝ) 1) ∧
      range w = range (fun s : ℝ => P • ambientCuspUpper 0 (-H, s)) ∧
      ∀ i (t : unitInterval) x, π x ∈ (fixed i).trace → M.coverLift (t, x) = x := by
  rcases lt_or_gt_of_ne hL with hNeg | hPos
  · have hInv : γ⁻¹ ∈ primitiveParabolics Γ := by
      refine ⟨inv_ne_one.mpr hγ.1, ?_, primitive_inverse γ hγ.2.2⟩
      rw [Subgroup.coe_inv, Axial.Uniqueness.trace_inv]
      exact hγ.2.1
    have hFormInv : inFrame P (γ⁻¹ : Γ).val = unipotent (-L) ∨
        inFrame P (γ⁻¹ : Γ).val = -unipotent (-L) := by
      exact original_cusp_frame_inverse P γ.val L hForm
    have hInsideInv : cuspRegion Γ e γ⁻¹ ⊆ interior (imageDomain Γ C) := by
      change OrbitSurface.projection Γ '' displacementRegion γ.val⁻¹ e ⊆ _
      rw [displacementRegion_inv]
      exact hInside
    let qInv (t : ℝ) := q (-t)
    have hQInv : ContDiff ℝ ∞ (fun t => (qInv t : ℂ)) := hq.comp contDiff_id.neg
    have hRegInv (t : ℝ) : deriv (fun s => (qInv s : ℂ)) t ≠ 0 := by
      change deriv (fun s => (q (-s) : ℂ)) t ≠ 0
      rw [deriv_comp_neg (f := fun s => (q s : ℂ)), neg_ne_zero]
      exact hReg (-t)
    have hDeckInv (t : ℝ) : qInv (t + 1) = γ⁻¹ • qInv t := by
      have h := hDeck (-t - 1)
      rw [sub_add_cancel] at h
      change q (-(t + 1)) = γ⁻¹ • q (-t)
      rw [show -(t + 1) = -t - 1 by ring, h, inv_smul_smul]
    have hBase : Periodic (π ∘ q) 1 := by
      intro t
      change π (q (t + 1)) = π (q t)
      rw [hDeck, OrbitSurface.projection_smul]
    have hSimpleInv : InjOn (π ∘ qInv) (Ico (0 : ℝ) 1) := by
      intro x hx y hy he
      have hFract (t : ℝ) : (π ∘ q) (Int.fract t) = (π ∘ q) t := by
        simpa only [Int.fract, mul_one] using hBase.sub_int_mul_eq (⌊t⌋) (x := t)
      have heq : Int.fract (-x) = Int.fract (-y) := hSimple
        ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
        ((hFract (-x)).trans (he.trans (hFract (-y)).symm))
      let n : ℤ := ⌊-x⌋ - ⌊-y⌋
      have hn : -x - (-y) = (n : ℝ) := by
        simp only [Int.fract] at heq
        push_cast [n]
        linarith only [heq]
      have hl : (-1 : ℝ) < (n : ℝ) := by rw [← hn]; linarith [hx.2, hy.1]
      have hu : (n : ℝ) < 1 := by rw [← hn]; linarith [hx.1, hy.2]
      have hl' : (-1 : ℤ) < n := by exact_mod_cast hl
      have hu' : n < (1 : ℤ) := by exact_mod_cast hu
      have hzero : n = 0 := by omega
      rw [hzero, Int.cast_zero] at hn
      linarith only [hn]
    have hRangeInv : range (π ∘ qInv) = range (π ∘ q) := by
      change range ((π ∘ q) ∘ Neg.neg) = _
      rw [range_comp, neg_surjective.range_eq, image_univ]
    have hOutsideInv (i : ι) (c : Γ) :
        ((c⁻¹ * δ i * c : Γ) : SL(2, ℝ)) ∉ Subgroup.zpowers (γ⁻¹ : Γ).val := by
      simpa only [Subgroup.coe_inv, Subgroup.zpowers_inv] using hOutside i c
    obtain ⟨H, M, wInv, hCut, hMoveInv, _, _, _, _, hRange, hFixed⟩ :=
      exists_actual_original_deep_cusp_placement Δ F z hz γ⁻¹ hInv P (-L)
        (neg_pos.mpr hNeg) hFormInv e he heSmall hInsideInv qInv hQInv hRegInv hSimpleInv
        hDeckInv (fun t => hInterior (-t)) fixed hNonNull δ lifts hLift hEnd
        (hRangeInv.symm ▸ hDis) hOutsideInv
    let w (t : ℝ) := M.coverLift (1, q t)
    have hSame : w = wInv ∘ Neg.neg := by
      funext t
      change M.coverLift (1, q t) = wInv (-t)
      rw [hMoveInv]
      change _ = M.coverLift (1, q (- -t))
      rw [neg_neg]
    have hWDeck (t : ℝ) : w (t + 1) = γ • w t := by
      change M.coverLift (1, q (t + 1)) = _
      rw [hDeck, M.coverLift_smul]
    obtain ⟨hSmooth, hRegular, hInj⟩ := M.regular_endpoint_coverLift q hq hReg
    refine ⟨H, M, w, ?_, (fun _ => rfl), hWDeck, hSmooth, hRegular, hInj _ hSimple, ?_, hFixed⟩
    · simpa only [cuspCutHeight, abs_neg] using hCut
    · rw [hSame, range_comp, neg_surjective.range_eq, image_univ]
      exact hRange
  · exact exists_actual_original_deep_cusp_placement Δ F z hz γ hγ P L hPos
      hForm e he heSmall hInside q hq hReg hSimple hDeck hInterior fixed hNonNull
      δ lifts hLift hEnd hDis hOutside

end WP.Spectral.RelativeGeodesic
