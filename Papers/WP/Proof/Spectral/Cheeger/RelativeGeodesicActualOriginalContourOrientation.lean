import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualOriginalSignedSideLevel
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicOriginalContourOrientation
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualFluxCoordinateChange

/-! The regular open original side gives one orientation to each
complete written contour. The orientation survives changes of sheets. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1450000
open Filter Function Set
open scoped ContDiff MatrixGroups Topology UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain
open WP.External.ShortLoopStraighteningGeometry

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}

private theorem real_pair_square_sum_positive (v : ℝ × ℝ) (hv : v ≠ 0) :
    0 < v.1^2 + v.2^2 := by
  by_contra! h
  apply hv
  apply Prod.ext <;> change _ = (0 : ℝ) <;> nlinarith [sq_nonneg v.1,sq_nonneg v.2]

/-- An orientation-preserving original chart change carries the left
normal sign of a level that annihilates the contour tangent. -/
theorem original_left_normal_sign_pos_of_positive_differential
    (T : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (hT : 0 < T.det)
    (L : (ℝ × ℝ) →L[ℝ] ℝ) (v : ℝ × ℝ) (hv : v ≠ 0) (hTv : T v ≠ 0)
    (hTan : L (T v) = 0) (s : ℝ)
    (hSign : 0 < s * L (T (originalLeftNormal v))) :
    0 < s * L (originalLeftNormal (T v)) := by
  let a := T v
  let b := T (originalLeftNormal v)
  let C := ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v) +
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (originalLeftNormal v))
  have h₁ : C (1,0) = v := by simp [C]
  have h₂ : C (0,1) = originalLeftNormal v := by simp [C]
  have hDet := LinearMap.det_comp T.toLinearMap C.toLinearMap
  change (T.comp C).det = T.det * C.det at hDet
  rw [original_realPair_det (T.comp C),original_realPair_det C] at hDet
  simp only [ContinuousLinearMap.comp_apply,h₁,h₂] at hDet
  have hab : a.1*b.2 - b.1*a.2 = T.det * (v.1^2 + v.2^2) := by
    change a.1*b.2 - b.1*a.2 =
      T.det * (v.1 * (originalLeftNormal v).2 - (originalLeftNormal v).1 * v.2) at hDet
    rw [hDet]
    congr 1
    simp only [originalLeftNormal]
    ring
  have ha := real_pair_square_sum_positive a hTv
  let c := (b.1*a.1 + b.2*a.2)/(a.1^2+a.2^2)
  let d := (a.1*b.2 - b.1*a.2)/(a.1^2+a.2^2)
  have hd : 0 < d := by
    change 0 < (a.1*b.2 - b.1*a.2)/(a.1^2+a.2^2)
    rw [hab]
    exact div_pos (mul_pos hT (real_pair_square_sum_positive v hv)) ha
  have hBasis : b = c • a + d • originalLeftNormal a := by
    apply Prod.ext <;> dsimp [c,d,originalLeftNormal] <;> field_simp [ha.ne'] <;> ring
  have he : L b = d * L (originalLeftNormal a) := by
    rw [hBasis,map_add,map_smul,map_smul]
    change c * L (T v) + d * L (originalLeftNormal a) = _
    rw [hTan,mul_zero,zero_add]
  change 0 < s * L b at hSign
  have hs : 0 < d * (s * L (originalLeftNormal a)) := by
    simpa only [he,mul_left_comm s d] using hSign
  apply pos_of_mul_pos_left _ hd.le
  simpa only [mul_comm d] using hs

/-- A single signed side determines one sign for every original
contour, uniformly in the written real parameter and independently of
the ambient motion chosen later. -/
theorem actual_original_contours_have_constant_orientations
    {n : ℕ} (D : Set (Space Γ C)) (f : Fin n → ClosedLoop (Space Γ C))
    (hD : IsOpen D) (hReg : interior (closure D) = D)
    (hF : ∀ i, (f i).Simple ∧ smoothClosedLoop Γ C (f i) ∧ (f i).trace ⊆ relativeInterior Γ C)
    (hDis : Pairwise (fun i j => Disjoint (f i).trace (f j).trace))
    (hFront : frontier D = ⋃ i, (f i).trace) :
    let φ := OrbitSurface.projection Γ ∘ originalLogHeightChart.symm
    let D₀ := φ ⁻¹' interior (closure ((Subtype.val : Space Γ C → OrbitSurface Γ) '' D))
    let F := φ ⁻¹' ⋃ i, (Subtype.val : Space Γ C → OrbitSurface Γ) '' (f i).trace
    ∃ (U : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) (q : Fin n → ℝ → ℍ)
      (δ : Fin n → Γ) (sign : Fin n → ℝ),
      IsOpen U ∧ F ⊆ U ∧ ContDiff ℝ ∞ u ∧
      (∀ p ∈ U, (0 < u p ↔ p ∈ D₀) ∧ (u p = 0 ↔ p ∈ frontier D₀)) ∧
      ∀ i : Fin n,
        ContDiff ℝ ∞ (fun s => (q i s : ℂ)) ∧
        (∀ t, deriv (fun s => (q i s : ℂ)) t ≠ 0) ∧
        (∀ t, q i (t+1) = δ i • q i t) ∧
        (∀ t : unitInterval, OrbitSurface.projection Γ (q i t.val) = ((f i).map t).val) ∧
        |sign i| = 1 ∧
        ∀ t : ℝ, 0 < sign i * fderiv ℝ u (originalLogHeightChart (q i t))
          (originalLeftNormal (deriv (fun s => originalLogHeightChart (q i s)) t)) := by
  let π := OrbitSurface.projection Γ
  let Q := originalLogHeightChart.symm
  let φ := π ∘ Q
  let J := interior (imageDomain Γ C)
  let E := interior (closure ((Subtype.val : Space Γ C → OrbitSurface Γ) '' D))
  let D₀ := φ ⁻¹' E
  let F := φ ⁻¹' ⋃ i, (Subtype.val : Space Γ C → OrbitSurface Γ) '' (f i).trace
  obtain ⟨U,u,hU,hFU,hUV,hu,hSide⟩ := actual_original_signed_side_level D f hD hReg hF hDis hFront
  obtain ⟨hE,hEreg,hBase⟩ := regular_relative_side_ambient_interior (imageDomain Γ C) D hD hReg
  have hφC : Continuous φ := (OrbitSurface.continuous_projection Γ).comp Q.continuous
  have hφO : IsOpenMap φ := (OrbitSurface.projection_isCoveringMap Γ).isOpenMap.comp Q.isOpenMap
  obtain ⟨_,_,hFrontier⟩ := regular_open_pullback_frontier φ hφC hφO E hE hEreg
  change frontier D₀ = φ ⁻¹' frontier E at hFrontier
  have hFV (p : ℝ × ℝ) (hp : p ∈ F) : p ∈ frontier D₀ := by
    have hP : φ p ∈ J := hUV (hFU hp)
    obtain ⟨i,z,hz,hEq⟩ := mem_iUnion.mp (show φ p ∈ ⋃ i, Subtype.val '' (f i).trace from hp)
    have hzJ : z.val ∈ J := hEq.symm ▸ hP
    have hzF : z ∈ frontier D := hFront.symm ▸ mem_iUnion.mpr ⟨i,hz⟩
    have hzE : z.val ∈ frontier E := (hBase z hzJ).2.mpr hzF
    rw [hFrontier,mem_preimage,← hEq]
    exact hzE
  have hExist (i : Fin n) := smoothClosedLoop_exists_smooth_regular_deck_lift Γ (f i) (hF i).2.1
  choose q δ hq hqR hProj hDeck using hExist
  have hMember (i : Fin n) (t : ℝ) : originalLogHeightChart (q i t) ∈ F := by
    have hp : Periodic (π ∘ q i) 1 := by
      intro t
      change π (q i (t+1)) = π (q i t)
      rw [hDeck]
      exact OrbitSurface.projection_smul Γ (δ i) (q i t)
    obtain ⟨s,hs,hEq⟩ := hp.exists_mem_Ico₀ zero_lt_one t
    let s' : unitInterval := ⟨s,hs.1,hs.2.le⟩
    change π (Q (originalLogHeightChart (q i t))) ∈ ⋃ i, Subtype.val '' (f i).trace
    rw [originalLogHeightChart.symm_apply_apply]
    exact mem_iUnion.mpr ⟨i,⟨(f i).map s',⟨s',rfl⟩,
      (hProj i s').symm.trans hEq.symm⟩⟩
  have hOrientation (i : Fin n) := original_contour_has_constant_signed_orientation u
    (fun s => originalLogHeightChart (q i s)) (hu.of_le (by simp))
    ((contDiff_originalLogHeightChart_comp (q i) (hq i)).of_le (by simp))
    (fun t => ((hSide _ (hFU (hMember i t))).2.1).mpr (hFV _ (hMember i t)))
    (fun t => (hSide _ (hFU (hMember i t))).2.2 (hFV _ (hMember i t)))
    (fun t => original_log_height_derivative_ne_zero (q i) (hq i) t (hqR i t))
  choose sign hSign hOr using hOrientation
  refine ⟨U,u,q,δ,sign,hU,hFU,hu,fun p hp => ⟨(hSide p hp).1,(hSide p hp).2.1⟩,?_⟩
  intro i
  exact ⟨hq i,hqR i,hDeck i,hProj i,hSign i,hOr i⟩

end WP.Spectral.RelativeGeodesic
