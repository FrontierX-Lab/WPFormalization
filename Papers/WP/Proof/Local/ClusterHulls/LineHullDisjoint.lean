import Papers.WP.Proof.Local.ClusterHulls.KleinRadialCaps
import Papers.WP.Proof.Local.ClusterHulls.CircleSeparation

/-! Separation of two genuine disjoint intersection-connected families
of whole hyperbolic lines, by their ideal directions viewed from a putative
common interior point. -/

noncomputable section
set_option autoImplicit false
open Set Relation Metric
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Local.ClusterHulls

open WP.External.ShortSupportingPieceGeometry
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.ConvexDomain

private theorem klein_basepoint_zero : klein UpperHalfPlane.I = 0 := by
  apply Complex.ext <;> norm_num [klein, kleinDenom]

private theorem mem_lineUnion_iff {A : LineFamily} {z : ℍ} :
    z ∈ lineUnion A ↔ ∃ L ∈ A, z ∈ L := by
  simp only [lineUnion, mem_iUnion]
  exact exists_congr fun _ => exists_prop

private theorem affine_line_relative_to_center
    (A D : LineFamily) (hLA : ∀ L ∈ A, IsLine L)
    (hLD : ∀ L ∈ D, IsLine L) (hD : IntersectionConnected D)
    (hAD : Disjoint (lineUnion A) (lineUnion D))
    (hI : UpperHalfPlane.I ∈ interior (closedGeodesicHull (lineUnion D))) :
    ∃ f : Set ℍ → ℂ →ᴬ[ℝ] ℝ, ∀ L ∈ A, f L 0 < 0 ∧
      (∀ z : ℍ, f L (klein z) = 0 ↔ z ∈ L) ∧
      ∀ z ∈ lineUnion D, f L (klein z) < 0 := by
  classical
  have h (L : Set ℍ) : ∃ f : ℂ →ᴬ[ℝ] ℝ, L ∈ A → f 0 < 0 ∧
      (∀ z : ℍ, f (klein z) = 0 ↔ z ∈ L) ∧
      ∀ z ∈ lineUnion D, f (klein z) < 0 := by
    by_cases hL : L ∈ A
    · obtain ⟨f, hf, hzero⟩ := exists_affine_of_isLine (hLA L hL)
      have havoid z (hz : z ∈ lineUnion D) : f (klein z) ≠ 0 := fun hz' =>
        Set.disjoint_left.mp hAD (mem_lineUnion_iff.mpr ⟨L, hL, (hzero z).mp hz'⟩) hz
      rcases source_strict_side (lineUnion_isPreconnected D hD hLD) f havoid with hn | hp
      · have hneg := affine_neg_of_hull_interior f (fun z hz => (hn z hz).le) hf hI
        rw [klein_basepoint_zero] at hneg
        exact ⟨f, fun _ => ⟨hneg, hzero, hn⟩⟩
      · have hf' : (-f).contLinear ≠ 0 := by
          change -f.contLinear ≠ 0
          exact neg_ne_zero.mpr hf
        have hn z (hz : z ∈ lineUnion D) : (-f) (klein z) < 0 := neg_neg_of_pos (hp z hz)
        have hneg := affine_neg_of_hull_interior (-f) (fun z hz => (hn z hz).le) hf' hI
        rw [klein_basepoint_zero] at hneg
        exact ⟨-f, fun _ => ⟨hneg, fun z => neg_eq_zero.trans (hzero z), hn⟩⟩
    · exact ⟨0, fun h => (hL h).elim⟩
  choose f hf using h
  exact ⟨f, hf⟩

private def idealUnion (A : LineFamily) (f : Set ℍ → ℂ →ᴬ[ℝ] ℝ) : Set ℂ :=
  ⋃ L ∈ A, farIdealArc (f L)

private theorem mem_idealUnion_iff {A : LineFamily} {f : Set ℍ → ℂ →ᴬ[ℝ] ℝ} {w : ℂ} :
    w ∈ idealUnion A f ↔ ∃ L ∈ A, w ∈ farIdealArc (f L) := by
  simp only [idealUnion, mem_iUnion]
  exact exists_congr fun _ => exists_prop

private theorem idealUnion_isPreconnected (A : LineFamily) (hA : IntersectionConnected A)
    (f : Set ℍ → ℂ →ᴬ[ℝ] ℝ)
    (hf : ∀ L ∈ A, f L 0 < 0 ∧ ∀ z : ℍ, f L (klein z) = 0 ↔ z ∈ L) :
    IsPreconnected (idealUnion A f) := by
  apply IsPreconnected.biUnion_of_reflTransGen
  · exact fun L hL => farIdealArc_isPreconnected (hf L hL).1
  · intro L hL K hK
    have hrel : (fun L K : Set ℍ => L ∈ A ∧ K ∈ A ∧ (L ∩ K).Nonempty) ≤
        (fun L K => (farIdealArc (f L) ∩ farIdealArc (f K)).Nonempty ∧ L ∈ A) := by
      rintro L K ⟨hL, hK, z, hzL, hzK⟩
      exact ⟨⟨toIdealDirection (klein z),
        affine_arc_of_on_chord (hf L hL).1 (klein_norm_lt_one z) ((hf L hL).2 z |>.mpr hzL),
        affine_arc_of_on_chord (hf K hK).1 (klein_norm_lt_one z) ((hf K hK).2 z |>.mpr hzK)⟩, hL⟩
    exact ReflTransGen.mono hrel L K (hA L hL K hK)

private theorem idealUnion_has_direction_of_interior (A : LineFamily)
    (f : Set ℍ → ℂ →ᴬ[ℝ] ℝ)
    (hf : ∀ L ∈ A, f L 0 < 0 ∧ ∀ z : ℍ, f L (klein z) = 0 ↔ z ∈ L)
    (hI : UpperHalfPlane.I ∈ interior (closedGeodesicHull (lineUnion A))) :
    (idealUnion A f).Nonempty := by
  suffices h : (lineUnion A).Nonempty by
    obtain ⟨z, hz⟩ := h
    obtain ⟨L, hL, hzL⟩ := mem_lineUnion_iff.mp hz
    exact ⟨_, mem_idealUnion_iff.mpr ⟨L, hL, affine_arc_of_on_chord (hf L hL).1
      (klein_norm_lt_one z) ((hf L hL).2 z |>.mpr hzL)⟩⟩
  by_contra hn
  have he := Set.not_nonempty_iff_eq_empty.mp hn
  have hmem := (interior_subset hI : UpperHalfPlane.I ∈ closedGeodesicHull (lineUnion A))
  exact (mem_sInter.mp hmem ∅ ⟨isClosed_empty, by simp [geodesicallyConvex], he.subset⟩).elim

private theorem center_not_in_hull_of_hemisphere (A : LineFamily)
    (f : Set ℍ → ℂ →ᴬ[ℝ] ℝ)
    (hf : ∀ L ∈ A, f L 0 < 0 ∧ ∀ z : ℍ, f L (klein z) = 0 ↔ z ∈ L)
    {v : ℂ} (hv : ‖v‖ = 1) (hside : ∀ w ∈ idealUnion A f, 0 ≤ (v * w).re) :
    UpperHalfPlane.I ∉ interior (closedGeodesicHull (lineUnion A)) := by
  intro hI
  let F : ℂ →ᴬ[ℝ] ℝ := (-(Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ v))).toContinuousAffineMap
  have hF w : F w = -(v * w).re := rfl
  have hv' : v ≠ 0 := by rintro h; simp [h] at hv
  have hlin : F.contLinear ≠ 0 := by
    intro he
    have hz := congrArg (fun L : ℂ →L[ℝ] ℝ => L v⁻¹) he
    change -(v * v⁻¹).re = 0 at hz
    rw [mul_inv_cancel₀ hv', Complex.one_re] at hz
    norm_num at hz
  have hsource z (hz : z ∈ lineUnion A) : F (klein z) ≤ 0 := by
    obtain ⟨L,hL,hzL⟩ := mem_lineUnion_iff.mp hz
    have h0 : f L (klein z) = 0 := (hf L hL).2 z |>.mpr hzL
    have hz' : klein z ≠ 0 := by
      intro he
      rw [he] at h0
      exact ((hf L hL).1.ne h0)
    have hd := hside _ (mem_idealUnion_iff.mpr ⟨L,hL,
      affine_arc_of_on_chord (hf L hL).1 (klein_norm_lt_one z) h0⟩)
    have hr : (v * toIdealDirection (klein z)).re = ‖klein z‖⁻¹ * (v * klein z).re := by
      rw [toIdealDirection, Complex.real_smul, mul_left_comm, Complex.re_ofReal_mul]
    rw [hr] at hd
    rw [hF]
    exact neg_nonpos.mpr (nonneg_of_mul_nonneg_right hd (inv_pos.mpr (norm_pos_iff.mpr hz')))
  have hn := affine_neg_of_hull_interior F hsource hlin hI
  rw [hF, klein_basepoint_zero, mul_zero, Complex.zero_re, neg_zero] at hn
  exact (lt_irrefl _ hn)

private theorem no_common_interior_at_basepoint (A D : LineFamily)
    (hLA : ∀ L ∈ A, IsLine L) (hA : IntersectionConnected A)
    (hLD : ∀ L ∈ D, IsLine L) (hD : IntersectionConnected D)
    (hAD : Disjoint (lineUnion A) (lineUnion D))
    (hIA : UpperHalfPlane.I ∈ interior (closedGeodesicHull (lineUnion A)))
    (hID : UpperHalfPlane.I ∈ interior (closedGeodesicHull (lineUnion D))) : False := by
  obtain ⟨f, hf⟩ := affine_line_relative_to_center A D hLA hLD hD hAD hID
  obtain ⟨g, hg⟩ := affine_line_relative_to_center D A hLD hLA hA hAD.symm hIA
  have hf' L (hL : L ∈ A) : f L 0 < 0 ∧ ∀ z : ℍ, f L (klein z) = 0 ↔ z ∈ L :=
    ⟨(hf L hL).1, (hf L hL).2.1⟩
  have hg' L (hL : L ∈ D) : g L 0 < 0 ∧ ∀ z : ℍ, g L (klein z) = 0 ↔ z ∈ L :=
    ⟨(hg L hL).1, (hg L hL).2.1⟩
  have hW : Disjoint (idealUnion A f) (idealUnion D g) := by
    apply Set.disjoint_left.mpr
    intro w hAw hDw
    obtain ⟨L,hL,hwL⟩ := mem_idealUnion_iff.mp hAw
    obtain ⟨K,hK,hwK⟩ := mem_idealUnion_iff.mp hDw
    have hfg : ∀ w : ℂ, ‖w‖ < 1 → f L w = 0 → g K w < 0 := by
      intro w hw hz
      let z : ℍ := ⟨inverseKlein w, inverseKlein_im_pos w hw⟩
      have he : klein z = w := klein_inverseKlein w hw
      rw [← he] at hz ⊢
      exact (hg K hK).2.2 z (mem_lineUnion_iff.mpr ⟨L,hL,((hf L hL).2.1 z).mp hz⟩)
    have hgf : ∀ w : ℂ, ‖w‖ < 1 → g K w = 0 → f L w < 0 := by
      intro w hw hz
      let z : ℍ := ⟨inverseKlein w, inverseKlein_im_pos w hw⟩
      have he : klein z = w := klein_inverseKlein w hw
      rw [← he] at hz ⊢
      exact (hf L hL).2.2 z (mem_lineUnion_iff.mpr ⟨K,hK,((hg K hK).2.1 z).mp hz⟩)
    exact Set.disjoint_left.mp (farIdealArc_disjoint (hf L hL).1 (hg K hK).1 hfg hgf) hwL hwK
  have hunit {B : LineFamily} {k : Set ℍ → ℂ →ᴬ[ℝ] ℝ} (w : ℂ) (hw : w ∈ idealUnion B k) :
      ‖w‖ = 1 := by
    obtain ⟨L,hl,hwL⟩ := mem_idealUnion_iff.mp hw
    exact hwL.1
  obtain ⟨p,hp⟩ := idealUnion_has_direction_of_interior D g hg' hID
  have hanti : ∃ v ∈ idealUnion A f, -v ∈ idealUnion A f := by
    by_contra hn
    have hn' v (hv : v ∈ idealUnion A f) : -v ∉ idealUnion A f := fun h => hn ⟨v,hv,h⟩
    obtain ⟨v,hv,hs⟩ := hemisphere_of_no_antipodes (idealUnion_isPreconnected A hA f hf')
      hunit (hunit p hp) (fun h => Set.disjoint_left.mp hW h hp) hn'
    exact center_not_in_hull_of_hemisphere A f hf' hv hs hIA
  obtain ⟨v,hv,hv'⟩ := hanti
  obtain ⟨u,hu,hs⟩ := hemisphere_of_avoids_antipodes (idealUnion_isPreconnected D hD g hg')
    hunit (hunit v hv) (Set.disjoint_left.mp hW hv) (Set.disjoint_left.mp hW hv')
  exact center_not_in_hull_of_hemisphere D g hg' hu hs hID

/-- The actual closed geodesic hull interiors of two disjoint connected
whole-line arrangements are disjoint. -/
theorem lineHulls_interiors_disjoint (A D : LineFamily)
    (hLA : ∀ L ∈ A, IsLine L) (hA : IntersectionConnected A)
    (hLD : ∀ L ∈ D, IsLine L) (hD : IntersectionConnected D)
    (hAD : Disjoint (lineUnion A) (lineUnion D)) :
    Disjoint (interior (closedGeodesicHull (lineUnion A))) (interior (closedGeodesicHull (lineUnion D))) := by
  apply Set.disjoint_left.mpr
  intro z hzA hzD
  obtain ⟨P, hP⟩ := MulAction.exists_smul_eq SL(2, ℝ) z UpperHalfPlane.I
  let E : ℍ ≃ᵢ ℍ := IsometryEquiv.constSMul P
  let A' := moveFamily E A
  let D' := moveFamily E D
  have hL' {B : LineFamily} (hB : ∀ L ∈ B, IsLine L) : ∀ L ∈ moveFamily E B, IsLine L := by
    rintro _ ⟨L,hL,rfl⟩
    exact isLine_image E (hB L hL)
  have hI' {B : LineFamily} (hB : z ∈ interior (closedGeodesicHull (lineUnion B))) :
      UpperHalfPlane.I ∈ interior (closedGeodesicHull (lineUnion (moveFamily E B))) := by
    rw [lineUnion_move, hull_interior_image]
    exact ⟨z,hB,hP⟩
  have hdis' : Disjoint (lineUnion A') (lineUnion D') := by
    dsimp only [A',D']
    rw [lineUnion_move, lineUnion_move]
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    exact Set.disjoint_left.mp hAD hx (E.injective he ▸ hy)
  exact no_common_interior_at_basepoint A' D' (hL' hLA) (intersectionConnected_move E hA)
    (hL' hLD) (intersectionConnected_move E hD) hdis' (hI' hzA) (hI' hzD)

end WP.V5.Local.ClusterHulls
