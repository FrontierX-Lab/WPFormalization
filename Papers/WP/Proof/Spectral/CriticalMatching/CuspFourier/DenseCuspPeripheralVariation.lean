import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspPenaltyGeometry
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.BoundaryStraightening

/-! The exact cusp perimeter charge for the actual topological parameters
of the original smooth boundary. The proof uses metric variation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

open Set Filter Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Topology BigOperators

namespace WP.V5.Stage1.DenseCuspZero

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicModel.FreeLoops WP.V5.Local.ConformalWitness.AnchoredHull
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.External.ShortLoopStraighteningGeometry

private theorem sinh_le_linear_near_zero (c : ℝ) (hc : 1 < c) :
    ∃ r > 0, ∀ t ∈ Ico 0 r, Real.sinh t ≤ c * t := by
  have hn : {x : ℝ | Real.cosh x < c} ∈ 𝓝 (0 : ℝ) :=
    (isOpen_lt Real.continuous_cosh continuous_const).mem_nhds (by simpa using hc)
  obtain ⟨r, hr, hR⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨r, hr, fun t ht => ?_⟩
  rcases ht.1.eq_or_lt with he | ht0
  · simp [← he]
  obtain ⟨u, hu, hEq⟩ := exists_hasDerivAt_eq_slope Real.sinh Real.cosh ht0
    Real.continuous_sinh.continuousOn (fun u _ => Real.hasDerivAt_sinh u)
  have huR : u ∈ ball 0 r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hu.1]
    exact hu.2.trans ht.2
  have hCos : Real.cosh u < c := hR huR
  have hs : Real.sinh t = Real.cosh u * t := by
    rw [Real.sinh_zero, sub_zero, sub_zero] at hEq
    exact ((eq_div_iff ht0.ne').mp hEq).symm
  rw [hs]
  exact mul_le_mul_of_nonneg_right hCos.le ht0.le

private theorem horizontal_displacement_le_sinh_distance (A : ℝ) (hA : 0 ≤ A) (z w : ℍ)
    (hz : z.im ≤ A) (hw : w.im ≤ A) :
    dist z.re w.re ≤ 2 * A * Real.sinh (dist z w / 2) := by
  have hp : 0 < 2 * Real.sqrt (z.im * w.im) := by positivity [z.im_pos, w.im_pos]
  have hEq : dist z w / 2 = Real.arsinh (dist (z : ℂ) (w : ℂ) /
      (2 * Real.sqrt (z.im * w.im))) := by
    rw [UpperHalfPlane.dist_eq]
    ring
  have hs : Real.sqrt (z.im * w.im) ≤ A :=
    (Real.sqrt_le_iff).mpr ⟨hA, by
      simpa only [pow_two] using mul_le_mul hz hw w.im_pos.le hA⟩
  calc
    dist z.re w.re ≤ dist (z : ℂ) (w : ℂ) := by
      rw [Real.dist_eq, dist_eq_norm]
      change |(z : ℂ).re - (w : ℂ).re| ≤ _
      rw [← Complex.sub_re]
      exact Complex.abs_re_le_norm _
    _ = 2 * Real.sqrt (z.im * w.im) * Real.sinh (dist z w / 2) := by
      rw [hEq, Real.sinh_arsinh]
      field_simp
    _ ≤ 2 * A * Real.sinh (dist z w / 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num))
        (Real.sinh_nonneg_iff.mpr (by positivity))

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem peripheral_variation_of_signed_lift
    (β : ℝ) (hβ : 0 < β) (a : Γ) (ha : a ≠ 1) (P : SL(2, ℝ)) (s : ℝ) (hs : s ≠ 0)
    (hFrame : inFrame P (a : SL(2, ℝ)) = unipotent s ∨
      inFrame P (a : SL(2, ℝ)) = -unipotent s)
    (f : ClosedLoop (OrbitSurface Γ)) (F : C(unitInterval, ℍ))
    (hF : OrbitSurface.projection Γ ∘ F = f.map) (hEnd : F 1 = (a : SL(2, ℝ)) • F 0)
    (hCore : f.trace ⊆ deepParabolicTruncation Γ (circumferenceDepth β)) :
    ENNReal.ofReal β ≤ f.length := by
  let S := |s|
  let A := S / β
  have hS : 0 < S := abs_pos.mpr hs
  let F₀ (t : unitInterval) : ℍ := P⁻¹ • F t
  have hTrace : |Matrix.trace (a : SL(2, ℝ)).val| = 2 := by
    rw [← trace_inFrame P (a : SL(2, ℝ))]
    exact signed_unipotent_abs_trace _ s hFrame
  have hHeight (t : unitInterval) : (F₀ t).im ≤ A := by
    have hn : F t ∉ displacementRegion (a : SL(2, ℝ)) (circumferenceDepth β) := by
      intro hz
      have hPt : OrbitSurface.projection Γ (F t) ∈ f.trace :=
        ⟨t, (congrFun hF t).symm⟩
      exact hCore hPt ⟨F t, rfl, a, ha, hTrace, hz⟩
    have hn' := not_congr (displacementRegion_coordinate_height P (a : SL(2, ℝ)) s hFrame hs
      (circumferenceDepth β) (depth_pos hβ) (F t))
    apply le_of_not_gt
    intro hh
    apply hn'.mp hn
    change Real.log (|s| / (2 * Real.sinh (circumferenceDepth β))) < Real.log (F₀ t).im
    simpa only [circumferenceDepth, Real.sinh_arsinh,
      show 2 * (β / 2) = β from by ring] using Real.log_lt_log (div_pos hS hβ) hh
  have hShift : (F₀ 1).re = (F₀ 0).re + s := by
    have h := congrArg Prod.fst (cuspCoordinates_smul P (a : SL(2, ℝ)) s hFrame (F 0))
    rw [← hEnd] at h
    exact h
  have hFine (b : ℝ) (hb : 0 < b) (hbb : b < β) : ENNReal.ofReal b ≤ f.length := by
    obtain ⟨r, hr, hsinh⟩ := sinh_le_linear_near_zero (β / b) ((one_lt_div hb).mpr hbb)
    choose ρ hρ hIso using OrbitSurface.exists_ball_projection_isometry Γ
    let U (z : ℍ) := F ⁻¹' ball z (min (ρ z) (r / 2))
    have hU (z : ℍ) : IsOpen (U z) := isOpen_ball.preimage F.continuous
    have hCov : univ ⊆ ⋃ z, U z := by
      intro t _
      exact mem_iUnion.mpr ⟨F t, mem_ball_self (lt_min (hρ _) (half_pos hr))⟩
    obtain ⟨t, ht₀, hmono, ⟨m, hm⟩, htU⟩ :=
      exists_monotone_Icc_subset_open_cover_Icc (by norm_num : (0 : ℝ) ≤ 1) hU hCov
    let v (i : ℕ) := (F₀ (t i)).re
    have h0 : t 0 = 0 := Subtype.ext ht₀
    have h1 : t m = 1 := Subtype.ext (hm m le_rfl)
    have hAbs : dist (v 0) (v m) = S := by
      change dist (F₀ (t 0)).re (F₀ (t m)).re = |s|
      rw [h0, h1, hShift, dist_comm, Real.dist_eq, add_sub_cancel_left]
    have hStep (i : ℕ) : (b / S) * dist (v i) (v (i + 1)) ≤
        dist (f.map (t i)) (f.map (t (i + 1))) := by
      obtain ⟨z, hz⟩ := htU i
      have hLeft : F (t i) ∈ ball z (min (ρ z) (r / 2)) :=
        hz (left_mem_Icc.mpr (hmono (Nat.le_succ i)))
      have hRight : F (t (i + 1)) ∈ ball z (min (ρ z) (r / 2)) :=
        hz (right_mem_Icc.mpr (hmono (Nat.le_succ i)))
      have hDis : dist (F (t i)) (F (t (i + 1))) < r := by
        have hx := (mem_ball.mp hLeft).trans_le (min_le_right _ _)
        have hy := (mem_ball.mp hRight).trans_le (min_le_right _ _)
        have hTri := dist_triangle (F (t i)) z (F (t (i + 1)))
        rw [dist_comm z] at hTri
        linarith
      have hMetric : dist (F₀ (t i)) (F₀ (t (i + 1))) =
          dist (F (t i)) (F (t (i + 1))) := (isometry_smul ℍ P⁻¹).dist_eq _ _
      have he : dist (F (t i)) (F (t (i + 1))) =
          dist (f.map (t i)) (f.map (t (i + 1))) := by
        have hi := (hIso z).dist_eq
          ⟨_, ball_subset_ball (min_le_left _ _) hLeft⟩
          ⟨_, ball_subset_ball (min_le_left _ _) hRight⟩
        rw [← congrFun hF (t i), ← congrFun hF (t (i + 1))]
        exact hi.symm
      let d := dist (F₀ (t i)) (F₀ (t (i + 1)))
      have hApprox : Real.sinh (d / 2) ≤ (β / b) * (d / 2) := by
        apply hsinh
        refine ⟨by positivity, ?_⟩
        have hd : d < r := by
          change dist (F₀ (t i)) (F₀ (t (i + 1))) < r
          exact hMetric.trans_lt hDis
        linarith
      have hBound : dist (v i) (v (i + 1)) ≤ (S / b) * d := by
        calc
          _ ≤ 2 * A * Real.sinh (d / 2) :=
            horizontal_displacement_le_sinh_distance A (div_nonneg hS.le hβ.le) _ _
              (hHeight (t i)) (hHeight (t (i + 1)))
          _ ≤ 2 * A * ((β / b) * (d / 2)) :=
            mul_le_mul_of_nonneg_left hApprox (by positivity [show 0 < A from div_pos hS hβ])
          _ = _ := by
            dsimp only [A]
            field_simp
      rw [← he, ← hMetric]
      change (b / S) * dist (v i) (v (i + 1)) ≤ d
      exact (mul_le_mul_of_nonneg_left hBound (div_nonneg hb.le hS.le)).trans_eq (by field_simp)
    have hSum : b ≤ ∑ i ∈ Finset.range m, dist (f.map (t i)) (f.map (t (i + 1))) := by
      calc
        b = (b / S) * dist (v 0) (v m) := by rw [hAbs, div_mul_cancel₀ _ hS.ne']
        _ ≤ (b / S) * ∑ i ∈ Finset.range m, dist (v i) (v (i + 1)) :=
          mul_le_mul_of_nonneg_left (dist_le_range_sum_dist v m) (div_nonneg hb.le hS.le)
        _ = ∑ i ∈ Finset.range m, (b / S) * dist (v i) (v (i + 1)) := Finset.mul_sum _ _ _
        _ ≤ _ := Finset.sum_le_sum (fun i _ => hStep i)
    refine (ENNReal.ofReal_le_ofReal hSum).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => dist_nonneg)]
    calc
      _ = ∑ i ∈ Finset.range m, edist (f.map (t (i + 1))) (f.map (t i)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [edist_dist, dist_comm]
      _ ≤ f.length := eVariationOn.sum_le (f := f.map) (n := m) hmono (fun _ => mem_univ _)
  by_contra h
  have hInf : f.length ≠ ⊤ := fun he => h (by rw [he]; exact le_top)
  have hReal : f.length.toReal < β := by
    exact lt_of_not_ge (fun he => h ((ENNReal.ofReal_le_iff_le_toReal hInf).mpr he))
  let b := (β + f.length.toReal) / 2
  have hb : 0 < b := by dsimp [b]; linarith [ENNReal.toReal_nonneg (a := f.length)]
  have hbb : b < β := by dsimp [b]; linarith
  have hLower : b ≤ f.length.toReal := (ENNReal.ofReal_le_iff_le_toReal hInf).mp (hFine b hb hbb)
  dsimp [b] at hLower
  linarith

/-- The actual cusp charge is a lower bound on metric variation even for the
topological parameter of a boundary circle. Only its original cusp deck
endpoint and confinement outside the removed tails are used. -/
theorem original_core_peripheral_variation
    (β : ℝ) (hβ : 0 < β) (f : ClosedLoop (OrbitSurface Γ)) (F : C(unitInterval, ℍ))
    (hF : OrbitSurface.projection Γ ∘ F = f.map) (a : Γ) (ha : a ≠ 1)
    (hTrace : |Matrix.trace (a : SL(2, ℝ)).val| = 2)
    (hEnd : F 1 = (a : SL(2, ℝ)) • F 0)
    (hCore : f.trace ⊆ deepParabolicTruncation Γ (circumferenceDepth β)) :
    ENNReal.ofReal β ≤ f.length := by
  obtain ⟨P, s, hFrame⟩ := exists_signed_unipotent_frame (a : SL(2, ℝ)) hTrace
  have hs : s ≠ 0 := by
    intro hs
    have h := cuspCoordinates_smul P (a : SL(2, ℝ)) s hFrame UpperHalfPlane.I
    rw [hs, add_zero] at h
    have he : (a : SL(2, ℝ)) • UpperHalfPlane.I = UpperHalfPlane.I :=
      (cuspCoordinates P).injective (by simpa only [Prod.mk.eta] using h)
    apply ha (IsCancelSMul.right_cancel a 1 UpperHalfPlane.I ?_)
    change (a : SL(2, ℝ)) • UpperHalfPlane.I = (1 : SL(2, ℝ)) • UpperHalfPlane.I
    rw [one_smul]
    exact he
  exact peripheral_variation_of_signed_lift Γ β hβ a ha P s hs hFrame f F hF hEnd hCore

/-- The exact physical perimeter cost of a simple original boundary in
the unoriented free-homotopy class of a parabolic deck loop. -/
theorem original_core_peripheral_simple_boundary_penalty
    (β : ℝ) (hβ : 0 < β) (f g : ClosedLoop (OrbitSurface Γ))
    (hSimple : g.Simple) (hHom : f.UnorientedFreelyHomotopic g) (F : C(unitInterval, ℍ))
    (hF : OrbitSurface.projection Γ ∘ F = f.map) (a : Γ) (ha : a ≠ 1)
    (hTrace : |Matrix.trace (a : SL(2, ℝ)).val| = 2)
    (hEnd : F 1 = (a : SL(2, ℝ)) • F 0)
    (hCore : g.trace ⊆ deepParabolicTruncation Γ (circumferenceDepth β)) :
    ENNReal.ofReal β ≤ (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Γ)) g.trace := by
  apply le_trans ?_ (simple_closedLoop_length_le_trace_h1 g hSimple)
  rcases hHom with h | h
  · obtain ⟨G, hG, hEndG⟩ := exists_lift_of_freelyHomotopic Γ f g h F hF a hEnd
    exact original_core_peripheral_variation Γ β hβ g G hG a ha hTrace hEndG hCore
  · obtain ⟨G, hG, hEndG⟩ := exists_lift_of_freelyHomotopic Γ f g.reverse h F hF a hEnd
    have hCoreRev : g.reverse.trace ⊆ deepParabolicTruncation Γ (circumferenceDepth β) := by
      rintro _ ⟨t, rfl⟩
      exact hCore ⟨unitInterval.symm t, rfl⟩
    rw [← reverse_length g]
    exact original_core_peripheral_variation Γ β hβ g.reverse G hG a ha hTrace hEndG hCoreRev

/-- Charge the geodesic lengths and the cusp circumferences to the same
physical frontier. Each original simple circle contributes at most once. -/
theorem original_core_joint_perimeter_penalty
    (β : ℝ) (hβ : 0 < β) (D : Set (OrbitSurface Γ))
    (hCore : closure D ⊆ deepParabolicTruncation Γ (circumferenceDepth β))
    {r n : ℕ} (κ : Fin r → Classes.Primitive Γ)
    (g : Fin r ⊕ Fin n → ClosedLoop (OrbitSurface Γ))
    (hSimple : ∀ i, (g i).Simple) (hTrace : ∀ i, (g i).trace ⊆ frontier D)
    (hDisjoint : Pairwise (fun i j => Disjoint (g i).trace (g j).trace))
    (hGeodesic : ∀ i,
      (primitiveLoop Γ (Classes.representative Γ (κ i))).UnorientedFreelyHomotopic (g (Sum.inl i)))
    (hPeripheral : ∀ j, ∃ (f : ClosedLoop (OrbitSurface Γ)) (F : C(unitInterval, ℍ)) (a : Γ),
      f.UnorientedFreelyHomotopic (g (Sum.inr j)) ∧
      OrbitSurface.projection Γ ∘ F = f.map ∧ a ≠ 1 ∧
      |Matrix.trace (a : SL(2, ℝ)).val| = 2 ∧ F 1 = (a : SL(2, ℝ)) • F 0) :
    ENNReal.ofReal ((∑ i, Classes.length Γ (κ i)) + β * n) ≤
      (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Γ)) (frontier D) := by
  let H := (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Γ))
  let charge : Fin r ⊕ Fin n → ℝ := Sum.elim (fun i => Classes.length Γ (κ i)) (fun _ => β)
  have hSum : (∑ i, charge i) = (∑ i, Classes.length Γ (κ i)) + β * n := by
    simp [charge, Fintype.sum_sum_type, nsmul_eq_mul, mul_comm]
  have hChargeNonneg (i : Fin r ⊕ Fin n) : 0 ≤ charge i := by
    cases i with
    | inl i => exact (Classes.length_pos Γ (κ i)).le
    | inr j => exact hβ.le
  have hBound (i : Fin r ⊕ Fin n) : ENNReal.ofReal (charge i) ≤ H (g i).trace := by
    cases i with
    | inl i =>
      exact (primitiveLoop_length_minimal Γ _ _ (hGeodesic i)).trans
        (simple_closedLoop_length_le_trace_h1 (g (Sum.inl i)) (hSimple (Sum.inl i)))
    | inr j =>
      obtain ⟨f, F, a, hHom, hF, ha, hParabolic, hEnd⟩ := hPeripheral j
      exact original_core_peripheral_simple_boundary_penalty Γ β hβ f (g (Sum.inr j))
        (hSimple (Sum.inr j)) hHom F hF a ha hParabolic hEnd
        ((hTrace (Sum.inr j)).trans (frontier_subset_closure.trans hCore))
  have hMeas (i : Fin r ⊕ Fin n) : MeasurableSet (g i).trace :=
    (isCompact_range (g i).map.continuous).isClosed.measurableSet
  rw [← hSum, ENNReal.ofReal_sum_of_nonneg (fun i _ => hChargeNonneg i)]
  calc
    _ ≤ ∑ i, H (g i).trace := Finset.sum_le_sum (fun i _ => hBound i)
    _ = H (⋃ i, (g i).trace) := by rw [measure_iUnion hDisjoint hMeas, tsum_fintype]
    _ ≤ H (frontier D) := measure_mono (iUnion_subset hTrace)

end WP.V5.Stage1.DenseCuspZero
