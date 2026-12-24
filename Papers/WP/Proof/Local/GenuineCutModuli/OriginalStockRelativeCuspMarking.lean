import Papers.WP.Proof.Local.GenuineCutModuli.OriginalFilledIsotopyLift
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalFilledCuspDiskOrientation
import Papers.WP.Proof.Local.GenuineCutModuli.ReferenceCompactEndPermutation

/-! An arbitrary original positive stock marking has a representative
fixed on all original closed cusp tails with precisely the same deck action. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 950000

open Set Function Metric Topology
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Local.MarkedReference

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.FN WP.V5.Local.BorderedSource WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk WP.V5.Local.ConformalWitness.FiniteCuspCap
open WP.Topology.RelativeHomeomorphGerm WP.Topology.PlanarDiskCollarGerm

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

local notation "π" => OrbitSurface.projection Δ
local notation "P" c:max => (cuspClassPrimitive Δ c).val
local notation "chart" c:max => (centerFilledChart Δ c).symm

private theorem cast_center_isotopy_motion {X ι : Type*} [TopologicalSpace X] {p q : ι → X}
    (h : p = q) (J : MarkedCenterIsotopy p) :
    (show MarkedCenterIsotopy q from h ▸ J).motion = J.motion := by
  subst q
  rfl

/-- Fixing the original labelled primitive classes gives a representative
fixed on the actual closed stock cusp tails, preserving the given exact
based deck automorphism and its positive orientation. -/
theorem exists_original_stock_relative_cusp_marking
    (hArea : OrbitSurface.area Δ univ ≠ ⊤) (F : ℍ ≃ₜ ℍ) (hF : IsotopicToIdentity F)
    (M : MulAut Δ) (hDeck : ∀ (a : Δ) z, F (a • z) = M a • F z)
    (hLabel : ∀ c : ParabolicCuspClass Δ, ∃ a : Δ,
      M (P c) = a*(P c)*a⁻¹ ∨ M (P c) = a*(P c)⁻¹*a⁻¹)
    (d : ℝ) (hd : 0 < d) (hdF : d < fillCut) :
    ∃ (f : OrbitSurface Δ ≃ₜ OrbitSurface Δ) (G : ℍ ≃ₜ ℍ),
      IsotopicToIdentity G ∧ (∀ (a : Δ) x, G (a • x) = M a • G x) ∧
      (∀ x, π (G x) = f (π x)) ∧
      ∀ c : ParabolicCuspClass Δ, EqOn f id (closure (cuspClassRegionAt Δ d c)) := by
  let _ : Finite (ParabolicCuspClass Δ) := finite_parabolicCuspClass Δ hArea
  let e := (d+fillCut)/2
  have hde : d < e := left_lt_add_div_two.mpr hdF
  have he : 0 < e := hd.trans hde
  have heF : e < fillCut := add_div_two_lt_right.mpr hdF
  let a := cuspDiskRadius d
  let R := cuspDiskRadius e
  have ha : 0 < a := cuspDiskRadius_pos d
  have hR : 0 < R := cuspDiskRadius_pos e
  have haR : a < R := cuspDiskRadius_strictMono hd hde
  have hChart (c : ParabolicCuspClass Δ) : closedBall (0 : ℂ) R ⊆ (chart c).source := by
    rw [OpenPartialHomeomorph.symm_source,centerFilledChart_target]
    exact fun _ hz => (mem_closedBall_zero_iff.mp hz).trans_lt (cuspDiskRadius_strictMono he heF)
  have hDis : Pairwise (fun c c' : ParabolicCuspClass Δ =>
      Disjoint ((chart c) '' closedBall (0 : ℂ) R) ((chart c') '' closedBall (0 : ℂ) R)) := by
    intro c c' hne
    have hSep := cuspClassClosedTails_pairwiseDisjoint Δ e he (heF.trans_le fillCut_small) hne
    change Disjoint ((chart c) '' closedBall (0 : ℂ) (cuspDiskRadius e))
      ((chart c') '' closedBall (0 : ℂ) (cuspDiskRadius e))
    rw [reference_filledEndChart_image_closedBall Δ c e he heF,
      reference_filledEndChart_image_closedBall Δ c' e he heF]
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases hx with ⟨x,hx,rfl⟩ | hx
    · rcases hy with ⟨y,hy,heq⟩ | heq
      · exact Set.disjoint_left.mp hSep hx ((Sum.inl.inj heq) ▸ hy)
      · have h := mem_singleton_iff.mp heq
        change Sum.inl x = Sum.inr c' at h
        cases h
    · rw [mem_singleton_iff.mp hx] at hy
      rcases hy with ⟨y,hy,heq⟩ | heq
      · change Sum.inl y = Sum.inr c at heq
        cases heq
      · exact hne (Sum.inr.inj (mem_singleton_iff.mp heq))
  have hZero (c : ParabolicCuspClass Δ) : (chart c) 0 = newPoint Δ c := by
    rw [centerFilledChart_symm_apply Δ c 0 (by simpa only [norm_zero] using cuspDiskRadius_pos fillCut)]
    simp [centerChart]
  obtain ⟨H,hH,hCenters⟩ :=
    exists_original_filled_marking_fixing_cusp_centers Δ hArea F M hDeck hLabel
  have hCenters' (c : ParabolicCuspClass Δ) : H ((chart c) 0) = (chart c) 0 := by
    rw [hZero,hCenters]
  obtain ⟨L,K,s,hS,hK⟩ := exists_marked_end_disk_relative_marking (fun c => chart c)
    R hR hChart hDis a ha haR H hCenters'
  have hFproj (x : ℍ) : oldPoint Δ (π (F x)) = H (oldPoint Δ (π x)) := (hH (π x)).symm
  let L₀ : MarkedCenterIsotopy (newPoint Δ) := (funext hZero) ▸ L
  let K₀ : MarkedCenterIsotopy (newPoint Δ) := (funext hZero) ▸ K
  have hL₀ : L₀.motion = L.motion := cast_center_isotopy_motion (funext hZero) L
  have hK₀ : K₀.motion = K.motion := cast_center_isotopy_motion (funext hZero) K
  obtain ⟨G,hG,hGD,hGH⟩ := exists_corrected_original_marking_lift
    Δ F hF M hDeck H hFproj L₀ K₀
  rw [hL₀,hK₀] at hGH
  let H₀ := (L.motion 1).trans ((H.trans (K.motion 1)).trans (L.motion 1).symm)
  have hK' (c : ParabolicCuspClass Δ) (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) a) :
      H₀ ((chart c) z) = (chart c) (signMap (s c) 0 z) := hK c z hz
  have hSign (c : ParabolicCuspClass Δ) : s c = 1 :=
    original_filled_cusp_disk_sign_eq_one Δ c a ha (s c) (hS c) H₀ G hG hGH (hK' c)
  let f := originalSLOrbitHomeomorph Δ Δ G M hGD
  have hProj (x : ℍ) : π (G x) = f (π x) :=
    (originalSLOrbitHomeomorph_projection Δ Δ G M hGD x).symm
  refine ⟨f,G,hG,hGD,hProj,fun c x hx => ?_⟩
  have hMk : oldPoint Δ x ∈ (chart c) '' closedBall (0 : ℂ) a := by
    change oldPoint Δ x ∈ (chart c) '' closedBall (0 : ℂ) (cuspDiskRadius d)
    rw [reference_filledEndChart_image_closedBall Δ c d hd hdF]
    exact Or.inl ⟨x,hx,rfl⟩
  obtain ⟨z,hz,hzX⟩ := hMk
  obtain ⟨y,hy⟩ := OrbitSurface.projection_surjective Δ x
  apply Sum.inl_injective (β := ParabolicCuspClass Δ)
  change oldPoint Δ (f x) = oldPoint Δ x
  rw [← hy,← hProj,hGH,hy,← hzX,hK' c z hz,hSign,signMap,ite_eq_left rfl,Homeomorph.refl_apply]
  rfl

end WP.V5.Local.MarkedReference
