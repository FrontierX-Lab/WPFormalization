import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualCuspProtectedCarrier
import Papers.WP.Proof.Geometry.ActualClosedCuspTails
import Papers.WP.Proof.Geometry.ActualJointCuspCylinders
import Papers.WP.Proof.Local.ConformalWitness.CuspEscape.CompactHeight

/-! Select a simple actual horocycle deep in the original closed cusp tail
and place the original peripheral contour onto it. -/

noncomputable section
set_option autoImplicit false
open Function Set Topology
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.External.ShortLoopStraighteningGeometry WP.Topology.SimpleLoopPrimitive
open WP.V5.Local.ConformalWitness.CuspEscape

namespace WP.Spectral.RelativeGeodesic

private theorem cusp_scaled_angle_injOn (L : ℝ) (hL : 0 < L) :
    InjOn (fun t : ℝ => ((L*t : ℝ) : AddCircle L)) (Ico (0 : ℝ) 1) := by
  intro x hx y hy he
  change ((L*x : ℝ) : AddCircle L) = ((L*y : ℝ) : AddCircle L) at he
  rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff] at he
  obtain ⟨n, hn⟩ := he
  simp only [zsmul_eq_mul] at hn
  have heq : (n : ℝ) = x - y := by
    have hMul : (n : ℝ) * L = (x - y) * L := by linarith only [hn]
    exact (mul_left_inj' hL.ne').mp hMul
  have hl : (-1 : ℝ) < (n : ℝ) := by rw [heq]; linarith [hx.1,hy.2]
  have hu : (n : ℝ) < 1 := by rw [heq]; linarith [hy.1,hx.2]
  have hl' : (-1 : ℤ) < n := by exact_mod_cast hl
  have hu' : n < (1 : ℤ) := by exact_mod_cast hu
  have hN : n = 0 := by omega
  rw [hN, Int.cast_zero] at heq
  exact sub_eq_zero.mp heq.symm

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "π" => OrbitSurface.projection Γ

include hz in
/-- A literal regular original peripheral contour can be placed on a
sufficiently deep original horocycle, fixing disjoint companions whose
original deck classes lie outside the chosen cusp class. -/
theorem exists_actual_original_deep_cusp_placement {ι : Type*} [Finite ι]
    (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ) (P : SL(2, ℝ)) (L : ℝ) (hL : 0 < L)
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
  let cut := cuspCutHeight L e
  let tail := actualClosedTail Γ γ P L hForm e
  have hTail := actualClosedTail_isClosedEmbedding Γ γ hγ P L hForm hL.ne' e he heSmall
  let openTail := actualOpenCuspCylinder Γ γ P L hForm e
  let d := originalCuspSecantChart P true
  let ρ (t : ℝ) := (d (q t)).im
  have hQCont : Continuous q := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr hq.continuous
  have hBaseStep : Periodic (π ∘ q) 1 := by
    intro t
    change π (q (t + 1)) = π (q t)
    rw [hDeck, OrbitSurface.projection_smul]
  have hρStep : Periodic ρ 1 := by
    intro t
    change (d (q (t + 1))).im = (d (q t)).im
    rw [hDeck]
    change (d (γ.val • q t)).im = _
    rw [originalCuspSecantChart_deck_add P γ.val true L hForm, Complex.add_im,
      Complex.ofReal_im, add_zero]
  have hρCont : Continuous ρ := Complex.continuous_im.comp (d.continuous.comp hQCont)
  have hTrace : IsCompact (range (π ∘ q)) := by
    rw [← hBaseStep.image_Icc zero_lt_one 0, zero_add]
    exact isCompact_Icc.image ((OrbitSurface.continuous_projection Γ).comp hQCont)
  let S := range (π ∘ q) ∪ ⋃ i, (fixed i).trace
  have hS : IsCompact S := hTrace.union
    (isCompact_iUnion (fun i => isCompact_range (fixed i).map.continuous))
  obtain ⟨B, hCutB, hB⟩ := closed_strip_escapes_compact cut tail hTail S hS
  obtain ⟨R, hR⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).bddBelow_image
    (f := ρ) hρCont.continuousOn
  let H := max B (-R) + 1
  have hBH : B ≤ H := by dsimp [H]; linarith [le_max_left B (-R)]
  have hCutH : cut < H := hCutB.trans_le hBH
  have hRH : -H < R := by dsimp [H]; linarith [le_max_right B (-R)]
  have hOuter (t : ℝ) : -H < ρ t := by
    obtain ⟨u, hu, huEq⟩ := hρStep.exists_mem_Ico₀ zero_lt_one t
    rw [huEq]
    exact hRH.trans_le (hR (mem_image_of_mem ρ (Ico_subset_Icc_self hu)))
  have hRailPoint (s : ℝ) : π (originalCuspChartPoint P true (-H) s) =
      tail ((s : AddCircle L), ⟨H, hCutH.le⟩) := by
    rw [originalCuspChartPoint_eq]
    change actualAmbientCuspMap Γ P 0 (-H, s) = _
    rw [actualAmbientCuspMap_eq_cylinder Γ γ P L hForm]
    change actualCylinderInclusion Γ γ P L hForm ((s : AddCircle L), 0 - -H) = _
    rw [zero_sub, neg_neg]
    rfl
  have hRailInterior : range (fun s : ℝ => π (originalCuspChartPoint P true (-H) s)) ⊆
      interior (imageDomain Γ C) := by
    rintro _ ⟨s, rfl⟩
    apply hInside
    rw [← range_actualOpenCuspCylinder Γ γ P L hForm hL.ne' e he]
    exact ⟨((s : AddCircle L), ⟨H, hCutH⟩), (hRailPoint s).symm⟩
  have hRailSimple : InjOn (fun t : ℝ => π (originalCuspChartPoint P true (-H) (L*t)))
      (Ico (0 : ℝ) 1) := by
    intro x hx y hy he
    change π (originalCuspChartPoint P true (-H) (L*x)) =
      π (originalCuspChartPoint P true (-H) (L*y)) at he
    rw [hRailPoint, hRailPoint] at he
    exact cusp_scaled_angle_injOn L hL hx hy (congrArg Prod.fst (hTail.injective he))
  have hRailAway : Disjoint S (range (fun s : ℝ => π (originalCuspChartPoint P true (-H) s))) := by
    apply disjoint_left.mpr
    rintro _ hSx ⟨s, rfl⟩
    change π (originalCuspChartPoint P true (-H) s) ∈ S at hSx
    rw [hRailPoint] at hSx
    exact hB _ hBH hSx
  have hFixedAway (i : ι) : Disjoint (fixed i).trace
      (range (fun s : ℝ => π (originalCuspChartPoint P true (-H) s))) :=
    hRailAway.mono_left (subset_union_right.trans' ((subset_iUnion (fun i => (fixed i).trace) i)))
  obtain ⟨M, w, hMove, hWDeck, hSmooth, hRegular, hInj, hRange, hFixed⟩ :=
    exists_actual_original_cusp_horocycle_placement_with_separated_companions Δ F z hz
      γ P L hL hForm hγ.1 hγ.2.2 true (-H) hRailSimple q hq hReg hSimple hDeck hInterior
      fixed hNonNull δ lifts hLift hEnd hRailInterior
      (hRailAway.mono_left subset_union_left) hDis hFixedAway hOuter (fun i => Or.inl (hOutside i))
  refine ⟨H, M, w, hCutH, hMove, hWDeck, hSmooth, hRegular, hInj, ?_, hFixed⟩
  rw [hRange]
  simp only [originalCuspChartPoint_eq, ite_true]

end WP.Spectral.RelativeGeodesic
