import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualOriginalSideGraph
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicSignedLevelGluing

/-! A single signed regular defining function along all original cut
contours is obtained from their exact local sides. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Filter Function Set
open scoped ContDiff Manifold MatrixGroups Topology UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain
open WP.External.ShortLoopStraighteningGeometry

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}

/-- A globally smooth signed equation on the original lifted plane
agrees with the actual original side near every lift of its original
frontier, and has no critical point there. -/
theorem actual_original_signed_side_level
    {n : ℕ} (D : Set (Space Γ C)) (f : Fin n → ClosedLoop (Space Γ C))
    (hD : IsOpen D) (hReg : interior (closure D) = D)
    (hF : ∀ i, (f i).Simple ∧ smoothClosedLoop Γ C (f i) ∧ (f i).trace ⊆ relativeInterior Γ C)
    (hDis : Pairwise (fun i j => Disjoint (f i).trace (f j).trace))
    (hFront : frontier D = ⋃ i, (f i).trace) :
    let φ := OrbitSurface.projection Γ ∘ originalLogHeightChart.symm
    let D₀ := φ ⁻¹' interior (closure ((Subtype.val : Space Γ C → OrbitSurface Γ) '' D))
    let F := φ ⁻¹' ⋃ i, (Subtype.val : Space Γ C → OrbitSurface Γ) '' (f i).trace
    ∃ (U : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ),
      IsOpen U ∧ F ⊆ U ∧
      U ⊆ φ ⁻¹' interior (imageDomain Γ C) ∧ ContDiff ℝ ∞ u ∧
      ∀ p ∈ U, (0 < u p ↔ p ∈ D₀) ∧ (u p = 0 ↔ p ∈ frontier D₀) ∧
        (p ∈ frontier D₀ → fderiv ℝ u p ≠ 0) := by
  classical
  let φ := OrbitSurface.projection Γ ∘ originalLogHeightChart.symm
  let J := interior (imageDomain Γ C)
  let V := φ ⁻¹' J
  let E := interior (closure ((Subtype.val : Space Γ C → OrbitSurface Γ) '' D))
  let D₀ := φ ⁻¹' E
  let B := ⋃ i, (Subtype.val : Space Γ C → OrbitSurface Γ) '' (f i).trace
  let F := φ ⁻¹' B
  have hφ : Continuous φ :=
    (OrbitSurface.continuous_projection Γ).comp originalLogHeightChart.symm.continuous
  have hDO : IsOpen D₀ := isOpen_interior.preimage hφ
  have hB : IsCompact B := isCompact_iUnion (fun i => by
    change IsCompact (Subtype.val '' range (f i).map)
    rw [← range_comp]
    exact isCompact_range (continuous_subtype_val.comp (f i).map.continuous))
  have hBJ : B ⊆ J := by
    intro y hy
    obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp hy
    exact (hF i).2.2 hz
  obtain ⟨K,hK,hBK,hKJ⟩ := exists_compact_between hB isOpen_interior hBJ
  let S := φ ⁻¹' K
  let U := φ ⁻¹' interior K
  have hS : IsClosed S := hK.isClosed.preimage hφ
  have hU : IsOpen U := isOpen_interior.preimage hφ
  have hFU : F ⊆ U := preimage_mono hBK
  have hUS : U ⊆ S := preimage_mono interior_subset
  have hSV : S ⊆ V := preimage_mono hKJ
  let d (p : ℝ × ℝ) : ℝ := if p ∈ D₀ then 1 else if p ∈ frontier D₀ then 0 else -1
  have hDF (p : ℝ × ℝ) (hp : p ∈ frontier D₀) : p ∉ D₀ := by
    rw [frontier,hDO.interior_eq] at hp
    exact hp.2
  have hZero (p : ℝ × ℝ) : d p = 0 ↔ p ∈ frontier D₀ := by
    by_cases h : p ∈ frontier D₀
    · simp [d,h,hDF p h]
    · by_cases h' : p ∈ D₀ <;> simp [d,h,h']
  have hPos (p : ℝ × ℝ) : 0 < d p ↔ p ∈ D₀ := by
    by_cases h : p ∈ D₀
    · simp [d,h]
    · by_cases h' : p ∈ frontier D₀ <;> simp [d,h,h']
  have hLocal (p : ℝ × ℝ) :
      ∃ (O : Set (ℝ × ℝ)) (g : ℝ × ℝ → ℝ),
        IsOpen O ∧ p ∈ O ∧ ContDiff ℝ ∞ g ∧
        (∀ y ∈ O, y ∈ S → SignType.sign (g y) = SignType.sign (d y)) ∧
        ∀ y ∈ O, y ∈ U → d y = 0 → fderiv ℝ g y ≠ 0 := by
    by_cases h : p ∈ S
    · obtain ⟨O,g,hO,hp,_,hg,hData⟩ := actual_original_side_has_local_regular_signed_level
        D f hD hReg hF hDis hFront p (hSV h)
      refine ⟨O,g,hO,hp,hg,?_,?_⟩
      · intro y hy _
        obtain ⟨hgp,hgz,_⟩ := hData y hy
        by_cases hIn : y ∈ D₀
        · rw [_root_.sign_pos (hgp.mpr hIn),_root_.sign_pos ((hPos y).mpr hIn)]
        · by_cases hFr : y ∈ frontier D₀
          · rw [hgz.mpr hFr,(hZero y).mpr hFr]
          · have hNegG : g y < 0 := lt_of_le_of_ne (le_of_not_gt fun h => hIn (hgp.mp h))
              (fun h => hFr (hgz.mp h))
            have hNegD : d y < 0 := lt_of_le_of_ne (le_of_not_gt fun h => hIn ((hPos y).mp h))
              (fun h => hFr ((hZero y).mp h))
            rw [_root_.sign_neg hNegG,_root_.sign_neg hNegD]
      · intro y hy _ hdy
        exact (hData y hy).2.2 ((hZero y).mp hdy)
    · exact ⟨Sᶜ,fun _ => 0,hS.isOpen_compl,h,contDiff_const,
        fun _ hy hmem => (hy hmem).elim,fun _ hy hyU _ => (hy (hUS hyU)).elim⟩
  choose O g hO hpO hg hSign hGrad using hLocal
  have hCover : (univ : Set (ℝ × ℝ)) ⊆ ⋃ p, O p :=
    fun p _ => mem_iUnion.mpr ⟨p,hpO p⟩
  obtain ⟨u,hu,hSignU,hGradU⟩ := exists_smooth_glued_signed_level 𝓘(ℝ, ℝ × ℝ)
    O hO hCover g (fun p => (hg p).contMDiff.contMDiffOn) S d hSign
    (id : (ℝ × ℝ) → (ℝ × ℝ)) U hU hUS contMDiff_id.contMDiffOn
    (fun i p hp hPO hdp => hGrad i p hPO hp hdp)
  refine ⟨U,u,hU,hFU,hUS.trans hSV,hu.contDiff,?_⟩
  intro p hp
  have hs := hSignU p (hUS hp)
  refine ⟨?_,?_,fun h => hGradU p hp ((hZero p).mpr h)⟩
  · rw [← _root_.sign_eq_one_iff,hs,_root_.sign_eq_one_iff,hPos]
  · rw [← _root_.sign_eq_zero_iff,hs,_root_.sign_eq_zero_iff,hZero]

end WP.Spectral.RelativeGeodesic
