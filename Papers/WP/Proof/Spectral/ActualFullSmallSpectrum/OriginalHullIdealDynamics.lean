import Papers.WP.Proof.Spectral.ActualFullSmallSpectrum.OriginalHullIdealSet
import Papers.WP.Proof.Spectral.ActualFullSmallSpectrum.OriginalHullBasepoint
import Papers.WP.Proof.Spectral.ActualFullSmallSpectrum.AxialIdealDynamics

/-! A full-dimensional original axial hull has four distinct ideal points.
The fourth is obtained by moving a third point by an actual axial deck element. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.Classical

open WP.Geometry.HyperbolicModel Axial Axial.Classification WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan
open WP.V5.Local WP.V5.Local.CoreCover WP.V5.Local.ConformalWitness.AnchoredHull
open WP.V5.Stage1.CyclicMetric

private abbrev slGL : SL(2, ℝ) →* GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ

/-- Klein ideal ends are transported by the same actual framed homeomorphism. -/
theorem kleinIdealEndpoints_frame_eq_image (W : Set ℍ) (P : SL(2, ℝ)) :
    kleinIdealEndpoints ((fun z : ℍ => P • z) '' W) = kleinAction (slGL P) '' kleinIdealEndpoints W := by
  have hIm : klein '' ((fun z : ℍ => P • z) '' W) = kleinAction (slGL P) '' (klein '' W) := by
    rw [image_image,image_image]
    have he (w : ℍ) : klein (P • w) = kleinAction (slGL P) (klein w) := by
      rw [kleinAction_klein]
      rfl
    simpa only [Function.comp_apply, he]
  have hD : klein '' W ⊆ closedBall (0 : ℂ) 1 := by
    rintro z ⟨w, _, rfl⟩
    exact ball_subset_closedBall (by simpa only [mem_ball, dist_zero_right] using klein_norm_lt_one w)
  have hC := closure_minimal hD isClosed_closedBall
  unfold kleinIdealEndpoints
  rw [hIm, ← kleinAction_image_closure _ _ hD]
  ext z
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, hz⟩
    have hwN : ‖w‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using hC hw
    have hzN : ‖kleinAction (slGL P) w‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using hz
    exact ⟨w, ⟨hw, by simpa only [mem_sphere,dist_zero_right] using
      (kleinAction_norm_one_iff _ hwN).mp hzN⟩, rfl⟩
  · rintro ⟨w, ⟨hw, hwS⟩, rfl⟩
    have hwN : ‖w‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using hwS
    exact ⟨⟨w,hw,rfl⟩, by simpa only [mem_sphere,dist_zero_right] using
      (kleinAction_norm_one_iff _ hwN.le).mpr hwN⟩

private theorem axialUnion_image_self (G : Subgroup PSL2) {g : PSL2} (hg : g ∈ G) :
    (fun z : ℍ => g • z) '' axialUnion G = axialUnion G := by
  rw [← actual_axialUnion_map_conj G g]
  congr 1
  ext a
  constructor
  · rintro ⟨b,hb,rfl⟩
    exact G.mul_mem (G.mul_mem hg hb) (G.inv_mem hg)
  · intro ha
    refine Subgroup.mem_map.mpr ⟨g⁻¹ * a * g, G.mul_mem (G.mul_mem (G.inv_mem hg) ha) hg, ?_⟩
    change g * (g⁻¹ * a * g) * g⁻¹ = a
    group

private theorem original_ideal_axial_orbit_mem
    (Γ : Subgroup PSL2) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (l : SL2Lift Γ)
    (D : Set (OrbitSurface l.group)) (x : ℍ) (a : componentGroup l.group D x)
    {w : ℂ} (hw : w ∈ kleinIdealEndpoints (originalAxialLines l.group D x 1)) :
    kleinAction (slGL a.val) w ∈ kleinIdealEndpoints (originalAxialLines l.group D x 1) := by
  let G := originalDomainPSLGroup Γ l D x
  let L := originalDomainCoherentLift Γ l D x
  have hi : (fun z : ℍ => a.val • z) '' originalAxialLines l.group D x 1 =
      originalAxialLines l.group D x 1 := by
    rw [originalAxialLines_one_eq_axialUnion Γ l]
    have hEq (z : ℍ) : a.val • z = (L.equivalence a : PSL2) • z := by
      rw [← L.projects a]
      rfl
    simp only [hEq]
    exact axialUnion_image_self G (L.equivalence a).property
  rw [← hi, kleinIdealEndpoints_frame_eq_image]
  exact mem_image_of_mem _ hw

private theorem klein_ideal_hull_of_two_has_empty_interior (W : Set ℍ) {a b : ℂ}
    (hab : a ≠ b) (hSub : kleinIdealEndpoints W ⊆ {a,b}) : interior (closedIdealHull W) = ∅ := by
  have hSeg : IsClosed (segment ℝ a b) := by
    rw [segment_eq_image_lineMap]
    exact (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed
  have hHull : closedIdealHull W ⊆ segment ℝ a b :=
    closure_minimal (by simpa only [convexHull_pair] using convexHull_mono (𝕜 := ℝ) hSub) hSeg
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro z hz
  have hOrd : ∀ q ∈ segment ℝ a b, orient a b q = 0 := by
    intro q hq
    rw [segment_eq_image_lineMap] at hq
    obtain ⟨t,_,rfl⟩ := hq
    have ht : (1 : ℝ) - t + t = 1 := by ring
    rw [AffineMap.lineMap_apply_module, orient_combo a b a b (1 - t) t ht,
      orient_self_left,orient_self_right,mul_zero,mul_zero,add_zero]
  have hzSeg := interior_mono hHull hz
  have hp : z ∈ interior {q | 0 ≤ orient a b q} :=
    interior_mono (fun q hq => (hOrd q hq).symm.le) hzSeg
  exact (interior_orient_pos a b z hab hp).ne' (hOrd z (interior_subset hzSeg))

/-- A genuine full-dimensional original monodromy core has at least four
ideal points, even if its ideal set is shared with another core. -/
theorem originalAxialLines_four_ideal_points
    (Γ : Subgroup PSL2) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (l : SL2Lift Γ)
    (D : Set (OrbitSurface l.group)) (x : ℍ) {c : ℂ}
    (hc : c ∈ interior (closedIdealHull (originalAxialLines l.group D x 1))) :
    let E := kleinIdealEndpoints (originalAxialLines l.group D x 1)
    ∃ a ∈ E, ∃ b ∈ E, ∃ u ∈ E, ∃ v ∈ E,
      a ≠ b ∧ a ≠ u ∧ a ≠ v ∧ b ≠ u ∧ b ≠ v ∧ u ≠ v := by
  intro E
  have hLines : (originalAxialLines l.group D x 1).Nonempty := by
    by_contra h
    have he := Set.not_nonempty_iff_eq_empty.mp h
    simp [he, closedIdealHull, kleinIdealEndpoints] at hc
  obtain ⟨z, hz⟩ := hLines
  obtain ⟨i, hi⟩ := mem_iUnion.mp hz
  let P := conjugator i.val i.property
  let a := kleinAction (slGL P) (-Complex.I)
  let b := kleinAction (slGL P) Complex.I
  have hAn : ‖a‖ = 1 := (kleinAction_norm_one_iff _ (by norm_num)).mpr (by simp)
  have hBn : ‖b‖ = 1 := (kleinAction_norm_one_iff _ (by norm_num)).mpr (by simp)
  have hab : a ≠ b := fun he => by
    have h := kleinAction_injOn_closedDisk (slGL P) (by simp) (by simp) he
    have hi := congrArg Complex.im h
    norm_num at hi
  have hSub : kleinIdealEndpoints (range (conjugateAxis P)) ⊆ E := by
    apply Set.inter_subset_inter_left
    apply closure_mono
    apply image_mono
    have hh := subset_iUnion (fun j : {q : componentGroup l.group D x //
        2 < |Matrix.trace (q : SL(2, ℝ)).val|} => range (conjugateAxis (1 * conjugator j.val j.property))) i
    simpa only [one_mul, P, originalAxialLines] using hh
  have ha : a ∈ E := hSub (by rw [kleinIdealEndpoints_conjugateAxis]; exact mem_insert _ _)
  have hb : b ∈ E := hSub (by rw [kleinIdealEndpoints_conjugateAxis]; exact mem_insert_of_mem _ (mem_singleton _))
  obtain ⟨u, hu, hua, hub⟩ : ∃ u ∈ E, u ≠ a ∧ u ≠ b := by
    by_contra! h
    have hE : E ⊆ {a,b} := fun w hw => by
      by_cases hwa : w = a
      · exact Or.inl hwa
      · exact Or.inr (h w hw hwa)
    have he := klein_ideal_hull_of_two_has_empty_interior _ hab hE
    rw [he] at hc
    contradiction
  have huN : ‖u‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using hu.2
  let v := kleinAction (slGL i.val.val) u
  have hv : v ∈ E := original_ideal_axial_orbit_mem Γ l D x i.val hu
  have huv : u ≠ v := fun he => (kleinAction_axial_fixes_only_ends i.val.val i.property huN he.symm).elim hua hub
  have haFixed : kleinAction (slGL i.val.val) a = a := by
    have hB : (-Complex.I) ∈ closedBall (0 : ℂ) 1 := by simp
    have he : kleinAction (slGL (i.val.val * P)) (-Complex.I) = a := by
      rcases conjugator_spec i.val.val i.property with h | h
      · rw [h, mul_assoc, inv_mul_cancel, mul_one, slKleinAction_mul_closed _ _ hB]
        congr 1
        apply Complex.ext <;> simp [slKlein_neg_I_eq_idealColumn, Axial.diagonal, Matrix.SpecialLinearGroup.diag2,
          Matrix.SpecialLinearGroup.diag2n, idealColumn]
      · rw [h, neg_mul, kleinAction_negSL, mul_assoc, inv_mul_cancel, mul_one,
          slKleinAction_mul_closed _ _ hB]
        congr 1
        apply Complex.ext <;> simp [slKlein_neg_I_eq_idealColumn, Axial.diagonal, Matrix.SpecialLinearGroup.diag2,
          Matrix.SpecialLinearGroup.diag2n, idealColumn]
    rwa [slKleinAction_mul_closed _ _ hB] at he
  have hbFixed : kleinAction (slGL i.val.val) b = b := by
    have hB : Complex.I ∈ closedBall (0 : ℂ) 1 := by simp
    have he : kleinAction (slGL (i.val.val * P)) Complex.I = b := by
      rcases conjugator_spec i.val.val i.property with h | h
      · rw [h, mul_assoc, inv_mul_cancel, mul_one, slKleinAction_mul_closed _ _ hB]
        congr 1
        apply Complex.ext <;> simp [slKlein_I_eq_idealColumn, Axial.diagonal, Matrix.SpecialLinearGroup.diag2,
          Matrix.SpecialLinearGroup.diag2n, idealColumn]
      · rw [h, neg_mul, kleinAction_negSL, mul_assoc, inv_mul_cancel, mul_one,
          slKleinAction_mul_closed _ _ hB]
        congr 1
        apply Complex.ext <;> simp [slKlein_I_eq_idealColumn, Axial.diagonal, Matrix.SpecialLinearGroup.diag2,
          Matrix.SpecialLinearGroup.diag2n, idealColumn]
    rwa [slKleinAction_mul_closed _ _ hB] at he
  have hN : u ∈ closedBall (0 : ℂ) 1 := by simpa only [mem_closedBall,dist_zero_right] using huN.le
  have hA : a ∈ closedBall (0 : ℂ) 1 := by simpa only [mem_closedBall,dist_zero_right] using hAn.le
  have hB : b ∈ closedBall (0 : ℂ) 1 := by simpa only [mem_closedBall,dist_zero_right] using hBn.le
  refine ⟨a,ha,b,hb,u,hu,v,hv,hab,hua.symm,?_,hub.symm,?_,huv⟩
  · intro he
    exact hua (kleinAction_injOn_closedDisk (slGL i.val.val) hN hA (he.symm.trans haFixed.symm))
  · intro he
    exact hub (kleinAction_injOn_closedDisk (slGL i.val.val) hN hB (he.symm.trans hbFixed.symm))

end WP.V5.Spectral.Classical
