import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualCuspProtectedCarrier
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicSeparatedParallelLevels
import Papers.WP.Proof.Geometry.ActualClosedCuspTails
import Papers.WP.Proof.Geometry.ActualJointCuspCylinders
import Papers.WP.Proof.Local.ConformalWitness.CuspEscape.CompactHeight

/-! Place the next original contour of a repeated cusp class within its
existing physical horocyclic gap, preserving already placed curves. -/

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

private theorem isOpen_signed_cusp_levels (Γ : Subgroup SL(2, ℝ)) (γ : Γ)
    (P : SL(2, ℝ)) (L : ℝ) (hL : L ≠ 0)
    (hForm : inFrame P γ.val = unipotent L ∨ inFrame P γ.val = -unipotent L)
    (cut : ℝ) (S : Set (OrbitSurface Γ)) (hS : IsClosed S) :
    IsOpen {R : ℝ | R < -cut ∧ ∀ θ, actualCylinderInclusion Γ γ P L hForm (θ, -R) ∉ S} := by
  let : CompactSpace (AddCircle L) := compactSpace_addCircle_of_ne_zero L hL
  let W : Set (ℝ × AddCircle L) := (fun x => actualCylinderInclusion Γ γ P L hForm
    (x.2, -x.1)) ⁻¹' Sᶜ
  have hW : IsOpen W := hS.isOpen_compl.preimage
    ((actualCylinderInclusion Γ γ P L hForm).continuous.comp
      (continuous_snd.prodMk continuous_fst.neg))
  rw [isOpen_iff_mem_nhds]
  rintro r ⟨hr, hCircles⟩
  have hSub : {r} ×ˢ (univ : Set (AddCircle L)) ⊆ W := by
    rintro ⟨x, a⟩ ⟨hx, _⟩
    rcases mem_singleton_iff.mp hx with rfl
    exact hCircles a
  obtain ⟨I, J, hI, _, hrI, hJ, hIJ⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hW hSub
  exact Filter.mem_of_superset ((isOpen_Iio.inter hI).mem_nhds ⟨hr, hrI rfl⟩)
    (fun u hu => ⟨hu.1, fun a => by
      change (u, a) ∈ W
      exact hIJ (show (u, a) ∈ I ×ˢ J from ⟨hu.2, hJ (mem_univ a)⟩)⟩)

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "π" => OrbitSurface.projection Γ

include hz in
/-- Select the next exact horocycle in the actual cusp. The already
positioned contours may belong to the same original primitive cusp class
or have an excluded original deck class. Every retained contour is fixed. -/
theorem exists_actual_next_cusp_horocycle_in_original_gap {ι : Type*} [Finite ι]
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
    (B : Finset ℝ) :
    let Rail (R : ℝ) := range (fun s : ℝ => π (originalCuspChartPoint P true R s))
    let Different (i : ι) := ∀ a : Γ,
      ((a⁻¹ * δ i * a : Γ) : SL(2, ℝ)) ∉ Subgroup.zpowers γ.val
    (∀ i, Disjoint (fixed i).trace (range (π ∘ q))) →
    (∀ r ∈ B, r < -cuspCutHeight L e ∧ Disjoint (range (π ∘ q)) (Rail r)) →
    (∀ i, Different i → ∀ r ∈ B, Disjoint (fixed i).trace (Rail r)) →
    (∀ i, Different i ∨ ∃ r ∈ B, (δ i = γ ∨ δ i = γ⁻¹) ∧
      ∀ t : unitInterval, (originalCuspSecantChart P true (lifts i t)).im = r) →
    ∃ (R : ℝ) (M : CompactCutIsotopy Γ C) (w : ℝ → ℍ),
      R < -cuspCutHeight L e ∧ R ∉ B ∧
      (∀ t, w t = M.coverLift (1, q t)) ∧ (∀ t, w (t + 1) = γ • w t) ∧
      ContDiff ℝ ∞ (fun t => (w t : ℂ)) ∧ (∀ t, deriv (fun s => (w s : ℂ)) t ≠ 0) ∧
      InjOn (π ∘ w) (Ico (0 : ℝ) 1) ∧
      range w = range (fun s : ℝ => originalCuspChartPoint P true R s) ∧
      ∀ i (t : unitInterval) x, π x ∈ (fixed i).trace → M.coverLift (t, x) = x := by
  classical
  let : Fact (0 < L) := ⟨hL⟩
  let cut := cuspCutHeight L e
  let d := originalCuspSecantChart P true
  let Rail (R : ℝ) := range (fun s : ℝ => π (originalCuspChartPoint P true R s))
  let Different (i : ι) := ∀ a : Γ,
    ((a⁻¹ * δ i * a : Γ) : SL(2, ℝ)) ∉ Subgroup.zpowers γ.val
  let S := range (π ∘ q) ∪ ⋃ i : {i // Different i}, (fixed i.val).trace
  let T := actualClosedTail Γ γ P L hForm e
  let cyl := actualCylinderInclusion Γ γ P L hForm
  let U := {r : ℝ | r < -cut ∧ ∀ θ, cyl (θ, -r) ∉ S}
  let u (t : ℝ) := (d (q t)).im
  change (∀ i, Disjoint (fixed i).trace (range (π ∘ q))) → _
  intro hFixedq hPrior hOther hCompanion
  have hCont : Continuous q := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr hq.continuous
  have hP : Periodic (π ∘ q) 1 := by
    intro t
    change π (q (t+1)) = π (q t)
    rw [hDeck, OrbitSurface.projection_smul]
  have hCompact : IsCompact (range (π ∘ q)) := by
    rw [← hP.image_Icc zero_lt_one 0, zero_add]
    exact isCompact_Icc.image ((OrbitSurface.continuous_projection Γ).comp hCont)
  have hCompactS : IsCompact S := hCompact.union
    (isCompact_iUnion (fun i => isCompact_range (fixed i.val).map.continuous))
  have hOpen : IsOpen U := isOpen_signed_cusp_levels Γ γ P L hL.ne' hForm cut S
    hCompactS.isClosed
  have hT := actualClosedTail_isClosedEmbedding Γ γ hγ P L hForm hL.ne' e he heSmall
  obtain ⟨b, hCutb, hb⟩ := closed_strip_escapes_compact cut T hT S hCompactS
  have hReach (a : ℝ) : ∃ r ∈ U, r < a := by
    let r := -max b (-a) - 1
    have hH : b ≤ -r := by dsimp [r]; linarith [le_max_left b (-a)]
    have hCut : cut < -r := hCutb.trans_le hH
    refine ⟨r, ⟨by linarith, fun θ => ?_⟩, ?_⟩
    · exact hb (θ, ⟨-r, hCut.le⟩) hH
    · dsimp [r]
      linarith [le_max_right b (-a)]
  have hRailPoint (r s : ℝ) : π (originalCuspChartPoint P true r s) =
      cyl ((s : AddCircle L), -r) := by
    rw [originalCuspChartPoint_eq]
    change actualAmbientCuspMap Γ P 0 (r, s) = _
    rw [actualAmbientCuspMap_eq_cylinder Γ γ P L hForm, zero_sub]
  have hBU : (B : Set ℝ) ⊆ U := by
    intro r hr
    refine ⟨(hPrior r hr).1, fun a => ?_⟩
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective a
    rw [← hRailPoint]
    have hOn : π (originalCuspChartPoint P true r s) ∈ Rail r := mem_range_self s
    rintro (hq' | hFixed')
    · exact disjoint_left.mp (hPrior r hr).2 hq' hOn
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hFixed'
      exact disjoint_left.mp (hOther i.val i.property r hr) hi hOn
  have hRep (x : ℍ) : originalCuspChartPoint P true (d x).im (d x).re = x := by
    apply d.injective
    rw [originalCuspSecantChart_chartPoint]
  have hu : Continuous u := Complex.continuous_im.comp (d.continuous.comp hCont)
  have huPer : Periodic u 1 := by
    intro t
    change (d (q (t+1))).im = (d (q t)).im
    rw [hDeck]
    change (d (γ.val • q t)).im = _
    rw [originalCuspSecantChart_deck_add P γ.val true L hForm,
      Complex.add_im, Complex.ofReal_im, add_zero]
  have huCompact : IsCompact (range u) := by
    rw [← huPer.image_Icc zero_lt_one 0, zero_add]
    exact isCompact_Icc.image hu
  have huDis : Disjoint (range u) (B : Set ℝ) := by
    apply disjoint_left.mpr
    rintro _ ⟨t, rfl⟩ hr
    exact disjoint_left.mp (hPrior (u t) hr).2 (mem_range_self t)
      ⟨(d (q t)).re, congrArg π (hRep (q t))⟩
  obtain ⟨R, hR, hLower, hGap⟩ := exists_lower_level_in_same_finite_parallel_gap
    B U (range u) hOpen hBU hReach huCompact (isPreconnected_range hu) (range_nonempty u) huDis
  have hFresh : R ∉ B := fun hr =>
    (hGap R hr).elim (fun h => lt_irrefl _ h.1) (fun h => lt_irrefl _ h.1)
  have hNewAvoid (s : ℝ) : π (originalCuspChartPoint P true R s) ∉ S := by
    rw [hRailPoint]
    exact hR.2 s
  have hCutR : cut < -R := by linarith [hR.1]
  have hNewIn : Rail R ⊆ interior (imageDomain Γ C) := by
    rintro _ ⟨s, rfl⟩
    apply hInside
    rw [← range_actualOpenCuspCylinder Γ γ P L hForm hL.ne' e he]
    exact ⟨((s : AddCircle L), ⟨-R, hCutR⟩), (hRailPoint R s).symm⟩
  have hDis : Disjoint (range (π ∘ q)) (Rail R) := by
    apply disjoint_left.mpr
    rintro _ hq' ⟨s, rfl⟩
    exact hNewAvoid s (Or.inl hq')
  have hRailSimple : InjOn (fun t : ℝ => π (originalCuspChartPoint P true R (L*t)))
      (Ico (0 : ℝ) 1) := by
    intro x hx y hy he
    change π (originalCuspChartPoint P true R (L*x)) =
      π (originalCuspChartPoint P true R (L*y)) at he
    rw [hRailPoint, hRailPoint] at he
    have heq := hT.injective (show T (((L*x : ℝ) : AddCircle L), ⟨-R,hCutR.le⟩) =
      T (((L*y : ℝ) : AddCircle L), ⟨-R,hCutR.le⟩) from he)
    have hPoint (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : L*t ∈ Ico (0 : ℝ) (0 + L) :=
      ⟨mul_nonneg hL.le ht.1, by simpa using (mul_lt_mul_of_pos_left ht.2 hL)⟩
    exact (mul_right_inj' hL.ne').mp
      ((AddCircle.coe_eq_coe_iff_of_mem_Ico (p := L) (a := 0)
        (hPoint x hx) (hPoint y hy)).mp (congrArg Prod.fst heq))
  have hRails (r : ℝ) (hr : r ∈ B) : Disjoint (Rail r) (Rail R) := by
    apply disjoint_left.mpr
    rintro _ ⟨s, rfl⟩ ⟨t, hEq⟩
    change π (originalCuspChartPoint P true R t) = π (originalCuspChartPoint P true r s) at hEq
    rw [hRailPoint, hRailPoint] at hEq
    have hrCut : cut ≤ -r := by linarith [(hPrior r hr).1]
    have he := hT.injective (show T ((t : AddCircle L), ⟨-R,hCutR.le⟩) =
      T ((s : AddCircle L), ⟨-r,hrCut⟩) from hEq)
    have hNeg : -R = -r := congrArg (fun a : AddCircle L × Ici cut => a.2.val) he
    exact hFresh (neg_injective hNeg ▸ hr)
  have hFixedNew (i : ι) : Disjoint (fixed i).trace (Rail R) := by
    rcases hCompanion i with hDiff | ⟨r, hr, _, hRadius⟩
    · apply disjoint_left.mpr
      rintro _ hi ⟨s, rfl⟩
      exact hNewAvoid s (Or.inr (mem_iUnion.mpr ⟨⟨i,hDiff⟩, hi⟩))
    · apply (hRails r hr).mono_left
      rintro _ ⟨t, rfl⟩
      refine ⟨(d (lifts i t)).re, ?_⟩
      change π (originalCuspChartPoint P true r (d (lifts i t)).re) = (fixed i).map t
      rw [← hRadius t, hRep]
      exact congrFun (hLift i) t
  obtain ⟨M,w,hMove,hWDeck,hSmooth,hRegular,hInj,hRange,hFixed⟩ :=
    exists_actual_original_cusp_horocycle_placement_with_separated_companions Δ F z hz
      γ P L hL hForm hγ.1 hγ.2.2 true R hRailSimple q hq hReg hSimple hDeck hInterior
      fixed hNonNull δ lifts hLift hEnd hNewIn hDis hFixedq hFixedNew
      (fun t => hLower (mem_range_self t)) (by
        intro i
        rcases hCompanion i with hDiff | ⟨r, hr, hSame, hAt⟩
        · exact Or.inl hDiff
        · refine Or.inr ⟨r, hSame, hAt, ?_⟩
          rcases hGap r hr with hLeft | hRight
          · exact Or.inl hLeft.1
          · exact Or.inr (fun t => hRight.2 (mem_range_self t)))
  exact ⟨R,M,w,hR.1,hFresh,hMove,hWDeck,hSmooth,hRegular,hInj,hRange,hFixed⟩

end WP.Spectral.RelativeGeodesic
