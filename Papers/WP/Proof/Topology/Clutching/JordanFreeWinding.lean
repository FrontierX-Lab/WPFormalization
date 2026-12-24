import Papers.WP.Proof.Topology.Clutching.FreePuncturedWinding
import Papers.WP.Proof.Topology.Annulus.JordanLoopNormalization

/-! A zero winding test is invariant under any change of puncture
coordinates, allowing a single genuine Jordan chart for all marks. -/
noncomputable section
set_option autoImplicit false
open Set Metric
open scoped unitInterval

namespace WP.Topology.FreePuncturedWinding

open WP.External.ShortLoopStraighteningGeometry
open WP.Topology.SimpleLoopPrimitive (mapLoop mapLoop_eq_of_pointwise)
open WP.ComplexPhaseHomotopy WP.CircleLift
open WP.Topology.PlanarJordanBridge

private def constantLoop (p : PuncturedComplex) : ClosedLoop PuncturedComplex :=
  ⟨ContinuousMap.const _ p,rfl⟩

private theorem closedWinding_constant (p : PuncturedComplex) : closedWinding (constantLoop p) = 0 :=
  closedWinding_eq_zero_of_convex _ {p.val} (convex_singleton _) (by simpa only [mem_singleton_iff] using p.property.symm)
    (fun _ => rfl)

private theorem freelyHomotopic_trans {f g h : ClosedLoop PuncturedComplex}
    (hf : f.FreelyHomotopic g) (hg : g.FreelyHomotopic h) : f.FreelyHomotopic h := by
  obtain ⟨H⟩ := hf
  obtain ⟨G⟩ := hg
  exact ⟨H.trans G⟩

/-- The genuine winding vanishes exactly for a freely contractible loop. -/
theorem closedWinding_eq_zero_iff_free_null (f : ClosedLoop PuncturedComplex) :
    closedWinding f = 0 ↔ ∃ p : PuncturedComplex, f.FreelyHomotopic (constantLoop p) := by
  constructor
  · intro hf
    let u := radialProjection (f.map 0)
    let A := circleInclusion.comp radialProjection
    let g := mapLoop A f
    have hRadial : f.FreelyHomotopic g := by
      exact ⟨{
        toFun := fun p => radialDeformation p.1 (f.map p.2)
        continuous_toFun := radialDeformation_continuous.comp (continuous_fst.prodMk (f.map.continuous.comp continuous_snd))
        map_zero_left := fun t => radialDeformation_zero (f.map t)
        map_one_left := fun t => radialDeformation_one (f.map t)
        prop' := fun t => congrArg (radialDeformation t) f.closed }⟩
    have hW := (winding_eq_iff_homotopic (phaseAtOne f) (Path.refl 1)).mp (by simpa only [closedWinding,winding_refl] using hf)
    obtain ⟨H⟩ := hW
    have hContract : g.FreelyHomotopic (constantLoop (circleInclusion u)) := by
      refine ⟨{
        toFun := fun p => circleInclusion (H p * u)
        continuous_toFun := circleInclusion.continuous.comp (H.continuous.mul continuous_const)
        map_zero_left := ?_
        map_one_left := ?_
        prop' := ?_ }⟩
      · intro t
        rw [H.apply_zero]
        change circleInclusion ((radialProjection (f.map t) / u) * u) = circleInclusion (radialProjection (f.map t))
        rw [div_mul_cancel]
      · intro t
        rw [H.apply_one]
        change circleInclusion (1 * u) = circleInclusion u
        rw [one_mul]
      · intro s
        have h₀ : H (s,0) = (phaseAtOne f) 0 := H.prop s 0 (Or.inl rfl)
        have h₁ : H (s,1) = (phaseAtOne f) 1 := H.prop s 1 (Or.inr rfl)
        change circleInclusion (H (s,0) * u) = circleInclusion (H (s,1) * u)
        rw [h₀,h₁,(phaseAtOne f).source,(phaseAtOne f).target]
    exact ⟨_,freelyHomotopic_trans hRadial hContract⟩
  · rintro ⟨p,hp⟩
    exact (closedWinding_eq_of_freelyHomotopic hp).trans (closedWinding_constant p)

private theorem closedWinding_zero_of_map_zero {f : ClosedLoop PuncturedComplex}
    (E : PuncturedComplex ≃ₜ PuncturedComplex)
    (hf : closedWinding (mapLoop ⟨E,E.continuous⟩ f) = 0) : closedWinding f = 0 := by
  obtain ⟨p,hp⟩ := (closedWinding_eq_zero_iff_free_null _).mp hf
  let Ainv : C(PuncturedComplex,PuncturedComplex) := ⟨E.symm,E.symm.continuous⟩
  have h := mapLoop_freelyHomotopic Ainv hp
  have h₁ : mapLoop Ainv (mapLoop ⟨E,E.continuous⟩ f) = f := by
    apply mapLoop_eq_of_pointwise
    intro t
    exact E.symm_apply_apply (f.map t)
  have h₂ : mapLoop Ainv (constantLoop p) = constantLoop (E.symm p) := by
    apply mapLoop_eq_of_pointwise
    intro t
    rfl
  rw [h₁,h₂] at h
  exact (closedWinding_eq_zero_iff_free_null _).mpr ⟨_,h⟩

/-- One common Jordan extension separates all finite marks. For each
mark, the actual winding vanishes exactly in its exterior. -/
theorem closedWinding_zero_iff_jordan_outside (f : ClosedLoop PuncturedComplex)
    (E : ℂ ≃ₜ ℂ) (hE : ∀ t : unitInterval, E (circleParam (t:ℝ)).val = (f.map t).val)
    (hBoundary : ‖E.symm 0‖ ≠ 1) :
    closedWinding f = 0 ↔ 1 < ‖E.symm 0‖ := by
  let a := E.symm 0
  let D : ℂ ≃ₜ ℂ := E.symm.trans (Homeomorph.subRight a)
  have hD : D 0 = 0 := sub_self _
  let B : PuncturedComplex ≃ₜ PuncturedComplex := D.subtype (fun x =>
    not_congr ⟨fun h => (congrArg D h).trans hD,fun h => D.injective (h.trans hD.symm)⟩)
  let g := mapLoop (⟨B,B.continuous⟩ : C(PuncturedComplex,PuncturedComplex)) f
  have hg (t : unitInterval) : (g.map t).val = (circleParam (t:ℝ)).val-a := by
    change E.symm (f.map t).val - a = _
    rw [←hE,E.symm_apply_apply]
  have hZero : closedWinding f = 0 ↔ closedWinding g = 0 := by
    constructor
    · intro h
      obtain ⟨p,hp⟩ := (closedWinding_eq_zero_iff_free_null _).mp h
      have he := mapLoop_freelyHomotopic (⟨B,B.continuous⟩ : C(PuncturedComplex,PuncturedComplex)) hp
      exact (closedWinding_eq_zero_iff_free_null _).mpr ⟨B p,he⟩
    · exact closedWinding_zero_of_map_zero B
  rw [hZero]
  constructor
  · intro hg0
    by_contra hn
    have ha : ‖a‖ < 1 := lt_of_le_of_ne (not_lt.mp hn) hBoundary
    have h1 := closedWinding_eq_one_of_circle_fraction g a 0 1 ha (by simp)
      (fun t => by simpa only [zero_mul,zero_add,div_one] using hg t)
    exact (by decide : (0:ℤ) ≠ 1) (hg0.symm.trans h1)
  · intro ha
    apply closedWinding_eq_zero_of_convex _ (closedBall (-a) 1) (convex_closedBall _ _) ?_ ?_
    · simpa only [mem_closedBall,dist_eq_norm,sub_neg_eq_add,zero_add,not_le] using ha
    · intro t
      rw [hg,mem_closedBall,dist_eq_norm,sub_neg_eq_add,sub_add_cancel]
      have hNorm : ‖(circleParam (t:ℝ)).val‖ = 1 := by
        simpa only [mem_sphere,dist_zero_right] using (circleParam (t:ℝ)).property
      exact hNorm.le

end WP.Topology.FreePuncturedWinding
