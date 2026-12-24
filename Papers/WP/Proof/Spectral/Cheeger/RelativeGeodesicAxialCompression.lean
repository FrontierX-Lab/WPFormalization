import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicFermiPlacement
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicFermiParallelCompression

/-! Shrinking supports for concurrent parallels in an actual cyclic cover. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Filter Set Metric
open scoped MatrixGroups _root_.Topology UpperHalfPlane
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open WP.Geometry.HyperbolicCollar WP.External.ShortLoopStraighteningGeometry
open WP.V5.Stage1.FermiCollar

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  {C : Set ℍ}

/-- The parallel family contracts on an actual cyclic Fermi band. The
successive supports are closed neighborhoods of its actual axis trace.
The ambient motions fix the original boundary when the trajectories are
in the physical interior, even if the limiting axis is a cuff. -/
theorem exists_ambient_axial_compression_sequence_proved
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (F : C(unitInterval, ℍ)) (hF : ∀ t, OrbitSurface.projection Γ (F t) = f.map t)
    (γ : Γ) (hEnd : F 1 = (γ : SL(2, ℝ)) • F 0)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hAxisClosed : IsClosed (OrbitSurface.projection Γ '' range (hyperbolicAxis γ hγ)))
    (radius : ℝ) (hRadius : 0 < radius)
    (hCollar : radius ≤ Real.arsinh (1 / Real.sinh (translationLength γ / 2)))
    (u : ℕ → Icc (0 : ℝ) 1) (hPositive : ∀ k, 0 < (u k).val)
    (hAnti : Antitone fun k => (u k).val) (hZero : Tendsto (fun k => (u k).val) atTop (𝓝 0))
    {n : ℕ} (r phase orient : Fin n → ℝ)
    (hRadii : Function.Injective r) (hInner : ∀ i, |r i| < radius)
    (hOrient : ∀ i, orient i = 1 ∨ orient i = -1) :
    let axis := OrbitSurface.projection Γ '' range (hyperbolicAxis γ hγ)
    let region (k : ℕ) := cthickening ((u k).val * radius) axis
    let point (a : ℝ) (i : Fin n) (s : ℝ) := conjugator γ hγ •
      fermiPoint (a * r i) (translationLength γ * (phase i + orient i * s))
    (∀ a, 0 < a → a ≤ 1 → ∀ i s, OrbitSurface.projection Γ (point a i s) ∈
      interior (imageDomain Γ C)) →
    ∃ A : ℕ → CompactCutIsotopy Γ C,
      (∀ k, IsClosed (region k)) ∧ Antitone region ∧ (⋂ k, region k) = axis ∧
      (∀ k i s, OrbitSurface.projection Γ (point (u k).val i s) ∈ region k) ∧
      (∀ k t x, x ∉ region k → (A k).map t x = x) ∧
      (∀ k i s, (A k).coverLift (1, point (u k).val i s) = point (u (k + 1)).val i s) := by
  let axis := OrbitSurface.projection Γ '' range (hyperbolicAxis γ hγ)
  let R (k : ℕ) := (u k).val * radius
  let region (k : ℕ) := cthickening (R k) axis
  let point (a : ℝ) (i : Fin n) (s : ℝ) := conjugator γ hγ •
    fermiPoint (a * r i) (translationLength γ * (phase i + orient i * s))
  change (∀ a, 0 < a → a ≤ 1 → ∀ i s, OrbitSurface.projection Γ (point a i s) ∈
    interior (imageDomain Γ C)) → ∃ A : ℕ → CompactCutIsotopy Γ C,
    (∀ k, IsClosed (region k)) ∧ Antitone region ∧ (⋂ k, region k) = axis ∧
    (∀ k i s, OrbitSurface.projection Γ (point (u k).val i s) ∈ region k) ∧
    (∀ k t x, x ∉ region k → (A k).map t x = x) ∧
    (∀ k i s, (A k).coverLift (1, point (u k).val i s) = point (u (k + 1)).val i s)
  intro hInside
  have hThin (k : ℕ) {a : ℝ} (ha : 0 < a) (hak : a ≤ (u k).val)
      (i : Fin n) (s : ℝ) : OrbitSurface.projection Γ (point a i s) ∈ thickening (R k) axis := by
    apply (mem_thickening_iff_infDist_lt ((range_nonempty (hyperbolicAxis γ hγ)).image _)).mpr
    change OrbitSurface.projection Γ (point a i s) ∈ {x | infDist x axis < R k}
    rw [← projection_image_metric_tube Γ _ (range_nonempty (hyperbolicAxis γ hγ)) (R k)]
    refine ⟨point a i s, ?_, rfl⟩
    change infDist (point a i s) (range (hyperbolicAxis γ hγ)) < R k
    dsimp only [point]
    rw [conjugated_fermi_axis_distance, abs_mul, abs_of_pos ha]
    exact (mul_le_mul_of_nonneg_right hak (abs_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_left (hInner i) (hPositive k))
  have hActions (k : ℕ) : ∃ A : CompactCutIsotopy Γ C,
      (∀ t x, x ∉ region k → A.map t x = x) ∧
      (∀ i s, A.coverLift (1, point (u k).val i s) = point (u (k + 1)).val i s) := by
    let w := (u k).val
    let scale := (u (k + 1)).val / w
    have hScale : 0 < scale := div_pos (hPositive _) (hPositive _)
    have hScaleLe : scale ≤ 1 := (div_le_one (hPositive _)).mpr (hAnti (Nat.le_succ k))
    have hCollarK : R k ≤ Real.arsinh (1 / Real.sinh (translationLength γ / 2)) :=
      (mul_le_of_le_one_left hRadius.le (u k).property.2).trans hCollar
    let U := thickening (R k) axis ∩ interior (imageDomain Γ C)
    have hLarge (k : ℕ) (i : Fin n) : |(u k).val * r i| < R k := by
      rw [abs_mul, abs_of_pos (hPositive k)]
      exact mul_lt_mul_of_pos_left (hInner i) (hPositive k)
    have hTrajectory (i : Fin n) (t s : ℝ) :
        OrbitSurface.projection Γ
          (conjugator γ hγ • fermiPoint ((1 - (1 - scale) * Real.smoothTransition t) * (w * r i))
          (translationLength γ * (phase i + orient i * s))) ∈ U := by
      let v := 1 - (1 - scale) * Real.smoothTransition t
      have hv : 0 < v := by
        have h := mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one t) (sub_nonneg.mpr hScaleLe)
        dsimp [v]
        linarith
      have hvOne : v ≤ 1 :=
        sub_le_self _ (mul_nonneg (sub_nonneg.mpr hScaleLe) (Real.smoothTransition.nonneg t))
      have hvw : 0 < v * w := mul_pos hv (hPositive k)
      have hvwLe : v * w ≤ w := mul_le_of_le_one_left (hPositive k).le hvOne
      change OrbitSurface.projection Γ (conjugator γ hγ • fermiPoint (v * (w * r i)) _) ∈ U
      rw [← mul_assoc]
      exact ⟨hThin k hvw hvwLe i s, hInside _ hvw (hvwLe.trans (u k).property.2) i s⟩
    obtain ⟨A, hFix, hEndA⟩ := exists_ambient_parallel_compression_proved Γ f hf F hF γ hEnd
      hγ (R k) scale hScale hScaleLe hCollarK U (isOpen_thickening.inter isOpen_interior)
      inter_subset_right (fun i => w * r i) phase orient
      (fun i j h => hRadii (mul_left_cancel₀ (hPositive k).ne' h))
      (hLarge k) hOrient hTrajectory
    refine ⟨A, fun t x hx => hFix t x (fun h => hx (thickening_subset_cthickening _ _ h.1)), ?_⟩
    intro i s
    have hc : Real.smoothTransition ((1 : unitInterval) : ℝ) = 1 := Real.smoothTransition.one
    have hRscale : scale * w = (u (k + 1)).val := div_mul_cancel₀ _ (hPositive k).ne'
    simpa only [point, hc, mul_one, sub_sub_cancel, ← mul_assoc, hRscale] using hEndA i 1 s
  choose A hFixed hEnds using hActions
  refine ⟨A, fun _ => isClosed_cthickening, ?_, ?_, ?_, hFixed, hEnds⟩
  · exact fun a b hab => cthickening_mono (mul_le_mul_of_nonneg_right (hAnti hab) hRadius.le) axis
  · have hRzero : Tendsto R atTop (𝓝 0) := by simpa [R] using hZero.mul_const radius
    change (⋂ k, cthickening (R k) axis) = axis
    refine Subset.antisymm ?_ (subset_iInter fun _ => self_subset_cthickening _)
    calc
      (⋂ k, cthickening (R k) axis) ⊆ ⋂ (ε : ℝ) (_ : 0 < ε), cthickening ε axis := by
        apply subset_iInter
        intro ε
        apply subset_iInter
        intro hε
        obtain ⟨k, hk⟩ := (hRzero.eventually (Iio_mem_nhds hε)).exists
        exact (iInter_subset _ k).trans (cthickening_mono (le_of_lt hk) axis)
      _ = axis := (closure_eq_iInter_cthickening axis).symm.trans hAxisClosed.closure_eq
  · intro k i s
    exact thickening_subset_cthickening _ _ (hThin k (hPositive k) le_rfl i s)

set_option linter.unusedVariables false in
/-- The parallel family contracts on an actual cyclic Fermi band. The
successive supports are closed neighborhoods of its actual axis trace.
The ambient motions fix the original boundary when the trajectories are
in the physical interior, even if the limiting axis is a cuff. -/
theorem exists_ambient_axial_compression_sequence
    (hExtend : SmoothMulticurveIsotopyExtension Γ C)
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (F : C(unitInterval, ℍ)) (hF : ∀ t, OrbitSurface.projection Γ (F t) = f.map t)
    (γ : Γ) (hEnd : F 1 = (γ : SL(2, ℝ)) • F 0)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hAxisClosed : IsClosed (OrbitSurface.projection Γ '' range (hyperbolicAxis γ hγ)))
    (radius : ℝ) (hRadius : 0 < radius)
    (hCollar : radius ≤ Real.arsinh (1 / Real.sinh (translationLength γ / 2)))
    (u : ℕ → Icc (0 : ℝ) 1) (hPositive : ∀ k, 0 < (u k).val)
    (hAnti : Antitone fun k => (u k).val) (hZero : Tendsto (fun k => (u k).val) atTop (𝓝 0))
    {n : ℕ} (r phase orient : Fin n → ℝ)
    (hRadii : Function.Injective r) (hInner : ∀ i, |r i| < radius)
    (hOrient : ∀ i, orient i = 1 ∨ orient i = -1) :
    let axis := OrbitSurface.projection Γ '' range (hyperbolicAxis γ hγ)
    let region (k : ℕ) := cthickening ((u k).val * radius) axis
    let point (a : ℝ) (i : Fin n) (s : ℝ) := conjugator γ hγ •
      fermiPoint (a * r i) (translationLength γ * (phase i + orient i * s))
    (∀ a, 0 < a → a ≤ 1 → ∀ i s, OrbitSurface.projection Γ (point a i s) ∈
      interior (imageDomain Γ C)) →
    ∃ A : ℕ → CompactCutIsotopy Γ C,
      (∀ k, IsClosed (region k)) ∧ Antitone region ∧ (⋂ k, region k) = axis ∧
      (∀ k i s, OrbitSurface.projection Γ (point (u k).val i s) ∈ region k) ∧
      (∀ k t x, x ∉ region k → (A k).map t x = x) ∧
      (∀ k i s, (A k).coverLift (1, point (u k).val i s) = point (u (k + 1)).val i s) := by
  clear hExtend
  exact exists_ambient_axial_compression_sequence_proved Γ (C := C) f hf F hF γ hEnd hγ
    hAxisClosed radius hRadius hCollar u hPositive hAnti hZero r phase orient hRadii hInner hOrient

end WP.Spectral.RelativeGeodesic
