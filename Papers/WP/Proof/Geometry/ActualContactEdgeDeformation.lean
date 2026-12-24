import Papers.WP.Proof.Geometry.ActualContactFrontierDeformation

/-! Physical edge paths with common moving vertices give a deformation of all
the actual recorded frontier loops at once. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped ENNReal NNReal

namespace WP.Critical.ShortConfiguration

open WP.External.HyperbolicPacking WP.External.ShortRegularNeighborhoodGeometry
open WP.External.ShortLoopStraighteningGeometry

universe u v w

variable {X : Type u} [MetricSpace X] (N : EmbeddedNetwork.{u, w} X)

private def deformedDartPaths (p : N.Edge → C(ℝ × unitInterval, X)) :
    C((NetworkDart N × unitInterval) × unitInterval, X) := by
  let H : NetworkDart N × (unitInterval × unitInterval) → X :=
    fun x => p x.1.1 (dartParameter N x.1 x.2.1, x.2.2)
  have hc : Continuous H := by
    apply continuous_prod_of_discrete_left.mpr
    intro d
    apply (p d.1).continuous.comp
    apply Continuous.prodMk _ continuous_snd
    have hd : Continuous (dartParameter N d) := by
      change Continuous (fun t : unitInterval =>
        if d.2 then (1-(t : ℝ))*N.finish d.1 + (t : ℝ)*N.start d.1
        else (1-(t : ℝ))*N.start d.1 + (t : ℝ)*N.finish d.1)
      split_ifs <;> fun_prop
    exact hd.comp continuous_fst
  exact ⟨H ∘ Homeomorph.prodAssoc _ _ _, hc.comp (Homeomorph.prodAssoc _ _ _).continuous⟩

/-- Original edge deformations may be glued at the original endpoints. Their
final Lipschitz constants give the total length bound for the same tight
frontier, including weight zero on a collapsed contact. -/
theorem essentialGeodesics_length_le_deformed_edges
    (B : BorderedGeometry.{u, v}) (N : EmbeddedNetwork.{u, w} B.surface.Point)
    (D : NeighborhoodData N) (CY : WP.External.FiniteCyclicIntervalGeometry.Classics)
    (hc : B.surface.domain = univ) (L : LoopStraighteningClassics B hc)
    (p : N.Edge → C(ℝ × unitInterval, B.surface.Point))
    (hStart : ∀ e t, p e (t, 0) = N.curve e t)
    (hJoint : ∀ d e : NetworkDart N, dartFinish N d = dartStart N e → ∀ s,
      p d.1 (dartParameter N d 1, s) = p e.1 (dartParameter N e 0, s))
    (k : N.Edge → ℝ≥0) (hLip : ∀ e, LipschitzWith (k e) (fun t => p e (t, 1))) :
    (∑ b ∈ essentialGeodesics B N D CY hc L, B.curves.length b) ≤
      2 * ∑ e, (k e : ℝ) * (N.finish e - N.start e) := by
  let g := deformedDartPaths N p
  let w (e : N.Edge) := (k e : ℝ) * (N.finish e - N.start e)
  refine essentialGeodesics_length_le_deformed_darts B N D CY hc L g ?_ ?_ w ?_ ?_
  · rintro ⟨d, t⟩
    exact hStart d.1 (dartParameter N d t)
  · rintro ⟨d, t⟩ q ⟨ht, hq⟩ s
    dsimp at ht hq
    subst t
    subst q
    change p d.1 (dartParameter N d 1, s) =
      p (D.rotation.face N d).1 (dartParameter N (D.rotation.face N d) 0, s)
    exact hJoint _ _ (D.rotation.face_adjacent N d).symm s
  · exact fun e => mul_nonneg (k e).property (sub_pos.mpr (N.interval_pos e)).le
  · intro d
    have h := (hLip d.1).lipschitzOnWith.comp_eVariationOn_le
      (g := dartParameter N d) (s := univ) (fun _ _ => mem_univ _)
    have hN := ENNReal.ofReal_mul (p := (k d.1 : ℝ))
      (q := N.finish d.1 - N.start d.1) (k d.1).property
    rw [dartParameter_variation] at h
    change eVariationOn (fun t => p d.1 (dartParameter N d t, 1)) univ ≤
      ENNReal.ofReal (w d.1)
    rw [show ENNReal.ofReal (w d.1) = _ from hN, ENNReal.ofReal_coe_nnreal]
    exact h

end WP.Critical.ShortConfiguration
