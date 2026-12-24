import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.KleinEdgeParameter
import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.RibbonVertexSector
import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.DeckCongruentEdgeLifts

/-! A vertex's written outgoing ray agrees with the entire directed edge,
and its opposite endpoint parametrization uses an actual single deck lift. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Stage1.GeodesicNeighborhood

open WP.Critical.ShortConfiguration WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet

/-- The real coefficient of a point along the written outgoing unit ray. -/
def kleinRayCoordinate (origin : ℂ) (angle : ℝ) (z : ℂ) : ℝ :=
  ((z-origin)/unitRay angle).re

theorem kleinRayCoordinate_apply (origin : ℂ) (angle s : ℝ) :
    kleinRayCoordinate origin angle (origin + s • unitRay angle) = s := by
  have hU : unitRay angle ≠ 0 := Complex.exp_ne_zero _
  rw [kleinRayCoordinate,add_comm origin,add_sub_cancel_right,Complex.real_smul,
    mul_div_cancel_right₀ _ hU,Complex.ofReal_re]

private theorem kleinIsometry_segment_coefficient (b : ℝ → ℍ) (hB : Isometry b)
    (s t : ℝ) (hs : s ∈ Icc (0 : ℝ) t) :
    ∃ a : ℝ, 0 ≤ a ∧ klein (b s) = klein (b 0) + a • (klein (b t) - klein (b 0)) := by
  have h : klein (b s) ∈ segment ℝ (klein (b 0)) (klein (b t)) := by
    rw [←klein_image_isometric_interval b hB 0 t]
    exact ⟨b s,mem_image_of_mem b (Icc_subset_uIcc hs),rfl⟩
  obtain ⟨u,v,hu,hv,huv,he⟩ := h
  refine ⟨v,hv,he.symm.trans ?_⟩
  rw [show u = 1-v by linarith,sub_smul,one_smul,smul_sub]
  abel

/-- All forward points of an actual lifted geodesic have the same outgoing
angle as the originally marked local ray, and their coordinate is strictly
positive at every positive travel length. -/
theorem klein_lift_eq_extended_positive_dart_ray_of_direction (b : ℝ → ℍ) (hB : Isometry b)
    (δ : ℝ) (hδ : 0 < δ) (angle q : ℝ) (hq : 0 ≤ q)
    (hDir : klein (b δ) - klein (b 0) = q • unitRay angle)
    (t : ℝ) (ht : 0 ≤ t) :
    let s := kleinRayCoordinate (klein (b 0)) angle (klein (b t))
    0 ≤ s ∧ (0 < s ↔ 0 < t) ∧
      klein (b t) = klein (b 0) + s • unitRay angle := by
  dsimp only
  let A := klein (b 0)
  let B := klein (b δ)
  let T := klein (b t)
  let u := unitRay angle
  have hNE : B - A ≠ 0 := sub_ne_zero.mpr
    (klein_injective.ne (hB.injective.ne hδ.ne'))
  have hBdir : B - A = q • u := hDir
  have hRad : ∃ s : ℝ, 0 ≤ s ∧ T = A + s • u := by
    rcases le_total t δ with htδ | hδt
    · obtain ⟨a,ha,he⟩ := kleinIsometry_segment_coefficient b hB t δ ⟨ht,htδ⟩
      change T = A + a • (B-A) at he
      rw [hBdir,smul_smul] at he
      exact ⟨a*q,mul_nonneg ha hq,he⟩
    · obtain ⟨a,ha,he⟩ := kleinIsometry_segment_coefficient b hB δ t ⟨hδ.le,hδt⟩
      have he' : B-A = a • (T-A) := by change B = A + a • (T-A) at he; rw [he]; abel
      have ha' : 0 < a := ha.lt_of_ne fun h => hNE (by rw [he',←h,zero_smul])
      have he'' : T-A = a⁻¹ • (B-A) := by rw [he',smul_smul,inv_mul_cancel₀ ha'.ne',one_smul]
      rw [hBdir,smul_smul] at he''
      refine ⟨a⁻¹*q,mul_nonneg (inv_nonneg.mpr ha) hq,?_⟩
      rw [←he'']
      abel
  obtain ⟨s,hs,he⟩ := hRad
  have hS : kleinRayCoordinate A angle T = s := by rw [he,kleinRayCoordinate_apply]
  change 0 ≤ kleinRayCoordinate A angle T ∧
    (0 < kleinRayCoordinate A angle T ↔ 0 < t) ∧
    T = A + kleinRayCoordinate A angle T • u
  rw [hS]
  refine ⟨hs,?_,he⟩
  constructor
  · intro hs'
    by_contra hn
    have ht₀ : t = 0 := le_antisymm (not_lt.mp hn) ht
    have hT : T = A := by simp [T,A,ht₀]
    have hEq : A + 0 = A + s • u := (add_zero A).trans (hT.symm.trans he)
    exact (smul_ne_zero hs'.ne' (Complex.exp_ne_zero _)) (add_left_cancel hEq).symm
  · intro ht'
    apply hs.lt_of_ne
    intro h0
    have hT : T = A := by rw [he,←h0,zero_smul,add_zero]
    exact ht'.ne' (hB.injective (klein_injective hT))

/-- The original principal angle is the outgoing ray of the entire
actual lifted geodesic. -/
theorem klein_lift_eq_extended_positive_dart_ray (b : ℝ → ℍ) (hB : Isometry b)
    (δ : ℝ) (hδ : 0 < δ) (angle : ℝ)
    (hAngle : angle = Complex.arg (klein (b δ) - klein (b 0)))
    (t : ℝ) (ht : 0 ≤ t) :
    let s := kleinRayCoordinate (klein (b 0)) angle (klein (b t))
    0 ≤ s ∧ (0 < s ↔ 0 < t) ∧
      klein (b t) = klein (b 0) + s • unitRay angle := by
  apply klein_lift_eq_extended_positive_dart_ray_of_direction b hB δ hδ angle
    ‖klein (b δ)-klein (b 0)‖ (norm_nonneg _) _ t ht
  rw [hAngle,unitRay,Complex.real_smul,Complex.norm_mul_exp_arg_mul_I]

/-- The two genuine incident lifts of a directed edge and its reversal
differ by one actual deck element along the complete reparametrized axis. -/
theorem actual_incident_lifts_agree_under_reversal {Γ : Subgroup SL(2, ℝ)}
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ)) (d : NetworkDart N)
    (b c : ℝ → ℍ) (hb : Continuous b) (hc : Continuous c)
    (hbProj : ∀ t, OrbitSurface.projection Γ (b t) = N.curve d.1 (dartTravel N d t))
    (hcProj : ∀ t, OrbitSurface.projection Γ (c t) =
      N.curve (reverseDart N d).1 (dartTravel N (reverseDart N d) t)) :
    ∃ γ : Γ, ∀ t, γ • b t = c ((N.finish d.1 - N.start d.1) - t) := by
  let L := N.finish d.1 - N.start d.1
  let f : C(ℝ,ℍ) := ⟨b,hb⟩
  let g : C(ℝ,ℍ) := ⟨fun t => c (L-t),hc.comp (continuous_const.sub continuous_id)⟩
  refine actual_projected_lifts_deck_congruent f g 0 fun t => ?_
  change OrbitSurface.projection Γ (b t) = OrbitSurface.projection Γ (c (L-t))
  rw [hbProj,hcProj]
  obtain ⟨e,dir⟩ := d
  cases dir <;> simp [reverseDart,dartTravel,L] <;> ring_nf

end WP.V5.Stage1.GeodesicNeighborhood
