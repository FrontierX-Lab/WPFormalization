import Papers.WP.Proof.Local.BorderedSource.ReferenceLoopEssential
import Papers.WP.Proof.Topology.Clutching.JordanFreeWinding

/-! The actual simple geodesic on the reference has the original labels
on its two Jordan shores. All labels are read through the same chart. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.External.ShortLoopStraighteningGeometry
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph)
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Spectral.PlanarCutoffs
open WP.V5.Spectral.ActualCuspCountProof
open WP.Topology.PlanarJordanBridge
open WP.Topology.SimpleLoopPrimitive (mapLoop exists_jordan_extension extension_on_loop)
open WP.Topology.FreePuncturedWinding

variable {R : CofiniteSurfaceGroup} {k : ℕ}
  (P : PeripheralSystem R.val (k+1)) (l : SL2Lift (Deck R.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "Old" => WP.Geometry.HyperbolicModel.OrbitSurface l.group
local notation "Q" => FilledPoint l.group
local notation "e" => peripheralCuspClassEquiv R.val l P
local notation "T" => {p : Q // p ≠ newPoint l.group (e (Fin.last k))}

/-- A common Jordan chart recovers all original finite cusp labels from
the genuine winding test, for any actual simple loop in the reference. -/
theorem reference_Jordan_shores_of_label_winding
    (E : T ≃ₜ ℂ) (g : ClosedLoop Old) (hg' : g.Simple)
    (i₁ : Fin k) (S : Finset (Fin k))
    (hIn : ∀ i ∈ S, closedWinding (mapLoop (shiftMap P l E i) g) = 1)
    (hOut : ∀ i ∉ S, closedWinding (mapLoop (shiftMap P l E i) g) = 0) :
    ∃ D : T ≃ₜ ℂ,
      (∀ t, D (oldInPlane P l (g.map t)) = (circleParam (t:ℝ)).val) ∧
      (∀ i ∈ S, ‖D (labelInPlane P l i)‖ < 1) ∧
      (∀ i ∉ S, 1 < ‖D (labelInPlane P l i)‖) := by
  let m (i : Fin k) := E (labelInPlane P l i)
  let g₀ := mapLoop (shiftMap P l E i₁) g
  have hg₀ : g₀.Simple := by
    intro s hs t ht he
    apply hg' hs ht
    apply (oldPoint_isOpenEmbedding l.group).injective
    have he' := congrArg Subtype.val he
    change E (oldInPlane P l (g.map s))-m i₁ = E (oldInPlane P l (g.map t))-m i₁ at he'
    have he'' : E (oldInPlane P l (g.map s)) = E (oldInPlane P l (g.map t)) := by
      simpa only [sub_add_cancel] using congrArg (fun z : ℂ => z + m i₁) he'
    exact congrArg Subtype.val (E.injective he'')
  obtain ⟨B,hB⟩ := exists_jordan_extension g₀ hg₀
  let J : ℂ ≃ₜ ℂ := B.trans (Homeomorph.subRight (m i₁)).symm
  have hJ (t : unitInterval) : J (circleParam (t:ℝ)).val = E (oldInPlane P l (g.map t)) := by
    have h := extension_on_loop g₀ B hB t
    change B (circleParam (t:ℝ)).val = E (oldInPlane P l (g.map t))-m i₁ at h
    change B (circleParam (t:ℝ)).val+m i₁ = _
    rw [h,sub_add_cancel]
  let D : T ≃ₜ ℂ := E.trans J.symm
  have hBoundary (i : Fin k) : ‖J.symm (m i)‖ ≠ 1 := by
    intro h
    let u : sphere (0:ℂ) 1 := ⟨J.symm (m i),by simpa only [mem_sphere,dist_zero_right] using h⟩
    obtain ⟨s,hs,hS⟩ := circleParam_surjOn (mem_univ u)
    have he := congrArg (fun q : sphere (0:ℂ) 1 => J q.val) hS
    change J (circleParam s).val = J (J.symm (m i)) at he
    rw [J.apply_symm_apply,hJ (⟨s,hs⟩ : unitInterval)] at he
    have hh := congrArg Subtype.val (E.injective he)
    change Sum.inl _ = Sum.inr _ at hh
    cases hh
  have hOutside (i : Fin k) :
      closedWinding (mapLoop (shiftMap P l E i) g) = 0 ↔ 1 < ‖D (labelInPlane P l i)‖ := by
    let E' := J.trans (Homeomorph.subRight (m i))
    have hE' : E'.symm 0 = J.symm (m i) := by change J.symm (0+m i) = _; rw [zero_add]
    have hCircle (t : unitInterval) : E' (circleParam (t:ℝ)).val =
        ((mapLoop (shiftMap P l E i) g).map t).val := by
      change J (circleParam (t:ℝ)).val-m i = E (oldInPlane P l (g.map t))-m i
      rw [hJ]
    exact closedWinding_zero_iff_jordan_outside _ E' hCircle (hE'.symm ▸ hBoundary i) |>.trans
      (by change 1 < ‖E'.symm 0‖ ↔ 1 < ‖J.symm (m i)‖; rw [hE'])
  refine ⟨D,?_,?_,fun i hi => (hOutside i).mp (hOut i hi)⟩
  · intro t
    change J.symm (E (oldInPlane P l (g.map t))) = _
    rw [←hJ,J.symm_apply_apply]
  · intro i hi
    have hn : ¬ 1 < ‖D (labelInPlane P l i)‖ := by
      intro hh
      have he := (hOutside i).mpr hh
      rw [hIn i hi] at he
      exact (by decide : (1:ℤ) ≠ 0) he
    exact lt_of_le_of_ne (not_lt.mp hn) (hBoundary i)

/-- Every feasible original subset is realized by the actual two shores
of one primitive simple reference geodesic, with the inherited label on
the root shore. The same filled Jordan chart reads the full trace and
every cusp, and its word is the original loop's physical deck endpoint. -/
theorem actual_reference_geodesic_shores_for_label_subset
    (hCap : ClosedPlanarBoundaryCapping)
    (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ ≠ ⊤)
    (hg : geometricGenus l.group hf = 0) (S : Finset (Fin k))
    (i₁ i₂ j : Fin k) (hi : i₁ ≠ i₂) (h₁ : i₁ ∈ S) (h₂ : i₂ ∈ S) (hj : j ∉ S) :
    ∃ (D : T ≃ₜ ℂ) (f : ClosedLoop Old) (A : PSLAxis R.val),
      f.Simple ∧ InjOn (projection R.val ∘ A.axis) (Ico 0 A.period) ∧
      (∀ t : unitInterval, D (oldInPlane P l
        ((liftHomeomorph R.val l).symm (projection R.val (A.axis ((t:ℝ)*A.period))))) =
          (circleParam (t:ℝ)).val) ∧
      (∃ F : C(unitInterval,ℍ),
        WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ∘ F = f.map ∧
        F 1 = (A.deck : PSL2) • F 0) ∧
      (∀ i ∈ S, ‖D (labelInPlane P l i)‖ < 1) ∧
      (∀ i ∉ S, 1 < ‖D (labelInPlane P l i)‖) := by
  obtain ⟨E,f,g,A,hf',hg',_,hSimple,hAxis,hWord,hIn,hOut⟩ :=
    actual_reference_geodesic_for_label_subset P l hCap hf hg S i₁ i₂ j hi h₁ h₂ hj
  obtain ⟨D,hTrace,hIn',hOut'⟩ := reference_Jordan_shores_of_label_winding P l E g hg' i₁ S hIn hOut
  refine ⟨D,f,A,hf',hSimple,?_,hWord,hIn',hOut'⟩
  intro t
  rw [←hAxis,Homeomorph.symm_apply_apply]
  exact hTrace t

end WP.V5.Local.BorderedSource
