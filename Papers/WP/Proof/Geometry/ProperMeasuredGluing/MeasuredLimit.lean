import Papers.WP.Proof.Geometry.ProperMeasuredGluing.BallMeasure
import Papers.WP.Proof.Geometry.ProperMeasuredZero.Cofinal
import Papers.WP.Proof.Geometry.ProperMeasuredZero.Relations

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory
open scoped NNReal Topology Classical
namespace WP.V5.MeasuredGeometry.ProperGluing

/-- Global measure transport, constructed from the actual cofinal ball
isometries. Local finiteness is retained; global finite mass is not required. -/
theorem growing_measured_balls_glue (X Y : ProperPointedMeasured)
    (r : ℕ → ℝ≥0) (hr : ∀ n : ℕ, (n : ℝ) ≤ (r n : ℝ))
    (e : ∀ n, closedBall X.root (r n : ℝ) ≃ᵢ closedBall Y.root (r n : ℝ))
    (he : ∀ n, e n ⟨X.root,mem_closedBall_self (r n).property⟩ =
      ⟨Y.root,mem_closedBall_self (r n).property⟩)
    (hm : ∀ n, (X.measure.comap (Subtype.val : closedBall X.root (r n : ℝ) → X)).map (e n) =
      Y.measure.comap (Subtype.val : closedBall Y.root (r n : ℝ) → Y)) :
    RootedMeasuredIsometry X.toPointedMeasured Y.toPointedMeasured := by
  obtain ⟨E,hE,hf,hg⟩ := growing_pointed_ball_isometries_glue X.root Y.root r hr e he
  have hm' (n) : (Y.measure.comap (Subtype.val : closedBall Y.root (r n : ℝ) → Y)).map (e n).symm =
      X.measure.comap (Subtype.val : closedBall X.root (r n : ℝ) → X) := by
    rw [← hm n, Measure.map_map (e n).symm.continuous.measurable (e n).continuous.measurable]
    have hi : ((e n).symm ∘ (e n)) = id := by funext x; exact (e n).symm_apply_apply x
    rw [hi, Measure.map_id]
  have hforward (K : Set X) (hK : IsCompact K) : X.measure K ≤ Y.measure (E '' K) :=
    compact_measure_le_limit_image X.measure Y.measure X.root Y.root r hr e hm
      (Ultrafilter.of (atTop : Filter ℕ)).toFilter (Ultrafilter.of_le atTop) E hf K hK
  have hbackward (K : Set Y) (hK : IsCompact K) : Y.measure K ≤ X.measure (E.symm '' K) :=
    compact_measure_le_limit_image Y.measure X.measure Y.root X.root r hr (fun n => (e n).symm) hm'
      (Ultrafilter.of (atTop : Filter ℕ)).toFilter (Ultrafilter.of_le atTop) E.symm hg K hK
  refine ⟨E,hE,?_⟩
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply E.continuous.measurable hA]
  apply le_antisymm
  · exact measure_preimage_le_of_compact_images X.measure Y.measure E E.continuous hforward A hA
  · have hb := measure_preimage_le_of_compact_images Y.measure X.measure E.symm E.symm.continuous
      hbackward (E ⁻¹' A) (hA.preimage E.continuous.measurable)
    have hset : E.symm ⁻¹' (E ⁻¹' A) = A := by
      ext y
      simp only [mem_preimage, E.apply_symm_apply]
    rwa [hset] at hb

 theorem measured_isometry_of_cofinal_balls (X Y : ProperPointedMeasured)
    (h : ∀ n : ℕ, ∃ r : ℝ≥0, (n : ℝ) ≤ (r : ℝ) ∧
      RootedMeasuredIsometry (closedBallSpace X.toPointedMeasured r)
        (closedBallSpace Y.toPointedMeasured r)) :
    RootedMeasuredIsometry X.toPointedMeasured Y.toPointedMeasured := by
  choose r hr hiso using h
  choose e he hm using hiso
  exact growing_measured_balls_glue X Y r hr e he hm

/-- The GHP conjunct of the ORIGINAL almost-everywhere reconstruction head,
proved on the whole proper, possibly nonlength, measured carriers. -/
theorem measured_isometry_of_ae_balls (X Y : ProperPointedMeasured)
    (h : ∀ᵐ r : ℝ ∂volume.restrict (Ioi 0), RootedMeasuredIsometry
      (closedBallSpace X.toPointedMeasured r.toNNReal)
      (closedBallSpace Y.toPointedMeasured r.toNNReal)) :
    RootedMeasuredIsometry X.toPointedMeasured Y.toPointedMeasured := by
  have hz := (ProperZero.localGHP_zero_iff_ae_ball_isometry X Y).mpr h
  apply measured_isometry_of_cofinal_balls X Y
  intro n
  obtain ⟨r,hr,hi⟩ := ProperZero.measured_balls_cofinal_of_localGHP_zero X Y hz n
  exact ⟨r,(by exact_mod_cast hr.le),hi⟩

end WP.V5.MeasuredGeometry.ProperGluing
