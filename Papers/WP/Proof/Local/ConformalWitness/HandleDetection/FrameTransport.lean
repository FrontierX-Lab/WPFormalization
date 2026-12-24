import Papers.WP.Proof.Local.ConformalWitness.OpenRootScreens.OpenMovingRoots

noncomputable section
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.HandleDetection

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.ConformalWitness.BasedLoops WP.V5.Local.ConformalWitness.ShortNetwork
open WP.V5.Local.ConformalWitness.RootedGeodesics WP.V5.Local.ConformalWitness.OpenRootScreens

/-- Complete moving-root self fibers exclude a constant original chord. -/
theorem moving_self_fibers_mover (Gamma : SurfaceGroup) (a : PSL2) (x : ℍ)
    (hf : ∀ s t : unitInterval,
      projection Gamma (movingChord a x s) = projection Gamma (movingChord a x t) →
      s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) : x ≠ a • x := by
  intro hx
  have hc (t : unitInterval) : movingChord a x t = x := by
    unfold movingChord
    rw [← hx, WP.Geometry.HyperbolicDirichlet.kleinSegment_same]
  let mid : unitInterval := ⟨1 / 2, by norm_num⟩
  have he : projection Gamma (movingChord a x 0) = projection Gamma (movingChord a x mid) := by
    rw [hc, hc]
  rcases hf 0 mid he with h | h | h
  · have hh := congrArg (fun t : unitInterval => (t : ℝ)) h
    norm_num [mid] at hh
  · have hh := congrArg (fun t : unitInterval => (t : ℝ)) h.2
    norm_num [mid] at hh
  · have hh := congrArg (fun t : unitInterval => (t : ℝ)) h.1
    norm_num at hh

/-- Exact original endpoint relation through an actual endpoint-fixed
homeomorphism of the WHOLE original parameter interval. -/
theorem reparam_selfAllowed (e : unitInterval ≃ₜ unitInterval) (he0 : e 0 = 0) (he1 : e 1 = 1)
    (r t : unitInterval)
    (h : e.symm r = e.symm t ∨ (e.symm r = 0 ∧ e.symm t = 1) ∨
      (e.symm r = 1 ∧ e.symm t = 0)) : (r, t) ∈ selfAllowed := by
  rcases h with h | h | h
  · exact Or.inl (e.symm.injective h)
  · have hr : r = 0 := by simpa only [e.apply_symm_apply, he0] using congrArg e h.1
    have ht : t = 1 := by simpa only [e.apply_symm_apply, he1] using congrArg e h.2
    exact Or.inr (Or.inl (Prod.ext hr ht))
  · have hr : r = 1 := by simpa only [e.apply_symm_apply, he1] using congrArg e h.1
    have ht : t = 0 := by simpa only [e.apply_symm_apply, he0] using congrArg e h.2
    exact Or.inr (Or.inr (Prod.ext hr ht))

theorem reparam_endpoints (e : unitInterval ≃ₜ unitInterval) (he0 : e 0 = 0) (he1 : e 1 = 1)
    (r : unitInterval) (h : e.symm r = 0 ∨ e.symm r = 1) : r = 0 ∨ r = 1 := by
  rcases h with h | h
  · left; simpa only [e.apply_symm_apply, he0] using congrArg e h
  · right; simpa only [e.apply_symm_apply, he1] using congrArg e h

/-- ALL original based-chord parameters on the literal reframed group are
transported from the SAME moving-root chords by true parameter homeomorphisms
and the actual nativeReframe projection square. -/
theorem movingGood_reframe_fibers (Gamma : SurfaceGroup) (a b k : PSL2)
    (hgood : movingGood Gamma a b (k • UpperHalfPlane.I)) :
    parameterFibers (reframedSurface Gamma k) selfAllowed (k⁻¹ * a * k) (k⁻¹ * a * k) ∧
    parameterFibers (reframedSurface Gamma k) selfAllowed (k⁻¹ * b * k) (k⁻¹ * b * k) ∧
    parameterFibers (reframedSurface Gamma k) crossAllowed (k⁻¹ * a * k) (k⁻¹ * b * k) := by
  let := nativeMetric Gamma
  let := nativeMetric (reframedSurface Gamma k)
  let x := k • UpperHalfPlane.I
  have hax := moving_self_fibers_mover Gamma a x hgood.1
  have hbx := moving_self_fibers_mover Gamma b x hgood.2.1
  obtain ⟨e, he0, he1, heg, _⟩ := exists_chord_smul_homeomorph k⁻¹ x (a • x) hax
  obtain ⟨f, hf0, hf1, hfg, _⟩ := exists_chord_smul_homeomorph k⁻¹ x (b • x) hbx
  have heG (r : unitInterval) : segment (k⁻¹ * a * k) (e r) = k⁻¹ • movingChord a x r := by
    simpa only [x, BasedLoops.segment, movingChord, inv_smul_smul, mul_smul] using heg r
  have hfG (r : unitInterval) : segment (k⁻¹ * b * k) (f r) = k⁻¹ • movingChord b x r := by
    simpa only [x, BasedLoops.segment, movingChord, inv_smul_smul, mul_smul] using hfg r
  have heP (r : unitInterval) :
      projectedSegment (reframedSurface Gamma k) (k⁻¹ * a * k) (e r) =
        nativeReframe Gamma k (projection Gamma (movingChord a x r)) := by
    change projection (reframedSurface Gamma k) (segment (k⁻¹ * a * k) (e r)) = _
    rw [heG]
    exact (nativeReframe_projection Gamma k _).symm
  have hfP (r : unitInterval) :
      projectedSegment (reframedSurface Gamma k) (k⁻¹ * b * k) (f r) =
        nativeReframe Gamma k (projection Gamma (movingChord b x r)) := by
    change projection (reframedSurface Gamma k) (segment (k⁻¹ * b * k) (f r)) = _
    rw [hfG]
    exact (nativeReframe_projection Gamma k _).symm
  refine ⟨?_, ?_, ?_⟩
  · intro r t h
    have h' : projection Gamma (movingChord a x (e.symm r)) =
        projection Gamma (movingChord a x (e.symm t)) := by
      apply (nativeReframe Gamma k).injective
      rw [← heP, ← heP]
      simpa only [e.apply_symm_apply] using h
    exact reparam_selfAllowed e he0 he1 r t (hgood.1 _ _ h')
  · intro r t h
    have h' : projection Gamma (movingChord b x (f.symm r)) =
        projection Gamma (movingChord b x (f.symm t)) := by
      apply (nativeReframe Gamma k).injective
      rw [← hfP, ← hfP]
      simpa only [f.apply_symm_apply] using h
    exact reparam_selfAllowed f hf0 hf1 r t (hgood.2.1 _ _ h')
  · intro r t h
    have h' : projection Gamma (movingChord a x (e.symm r)) =
        projection Gamma (movingChord b x (f.symm t)) := by
      apply (nativeReframe Gamma k).injective
      rw [← heP, ← hfP]
      simpa only [e.apply_symm_apply, f.apply_symm_apply] using h
    obtain ⟨hr, ht⟩ := hgood.2.2 _ _ h'
    exact ⟨reparam_endpoints e he0 he1 r hr, reparam_endpoints f hf0 hf1 t ht⟩

end WP.V5.Local.ConformalWitness.HandleDetection
