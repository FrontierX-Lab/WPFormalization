import Papers.WP.Proof.Local.BorderedSource.ReferencePlanarLoop
import Papers.WP.Proof.Spectral.Funnel.CuspClasses.PeripheralCuspClassEquivalence
import Papers.WP.Proof.Spectral.Joint.LiftCompatibility

/-! The planar loop and its actual word on the same labelled PSL reference. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.External.ShortLoopStraighteningGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph lift_action)
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.PlanarCutoffs WP.V5.Spectral.ActualCuspCountProof
open WP.Topology.PlanarJordanBridge (circleParam)

variable {R : CofiniteSurfaceGroup} {k : ℕ}
  (P : PeripheralSystem R.val (k+1)) (l : SL2Lift (Deck R.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

local notation "K" => ParabolicCuspClass l.group
local notation "e" => peripheralCuspClassEquiv R.val l P
local notation "root" => e (Fin.last k)

private theorem old_reference_avoids_root (x : OrbitSurface R.val) :
    oldPoint l.group ((liftHomeomorph R.val l).symm x) ≠ newPoint l.group root := by
  intro h
  change Sum.inl _ = Sum.inr _ at h
  cases h

private theorem label_avoids_root (j : Fin k) :
    newPoint l.group (e j.castSucc) ≠ newPoint l.group root := by
  intro h
  change Sum.inr (e j.castSucc) = Sum.inr root at h
  exact Fin.castSucc_ne_last j ((peripheralCuspClassEquiv R.val l P).injective (Sum.inr.inj h))

/-- For each specified subset of the original labels, an actual simple
closed loop in the same reference quotient encloses precisely their cusp
centers in the punctured sphere chart. Its endpoint is a word of the
original reference deck group, with the root cusp omitted from the chart. -/
theorem actual_reference_marked_loop_for_label_subset
    (hCap : ClosedPlanarBoundaryCapping)
    (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ ≠ ⊤)
    (hg : geometricGenus l.group hf = 0) (S : Finset (Fin k)) :
    ∃ (E : {p : FilledPoint l.group // p ≠ newPoint l.group root} ≃ₜ ℂ)
      (f : ClosedLoop (OrbitSurface R.val)), f.Simple ∧
      (∀ t, E ⟨oldPoint l.group ((liftHomeomorph R.val l).symm (f.map t)),
        old_reference_avoids_root P l _⟩ = (circleParam (t : ℝ)).val) ∧
      (∀ j ∈ S, ‖E ⟨newPoint l.group (e j.castSucc),label_avoids_root P l j⟩‖ < 1) ∧
      (∀ j ∉ S, 1 < ‖E ⟨newPoint l.group (e j.castSucc),label_avoids_root P l j⟩‖) ∧
      ∃ (F : C(unitInterval,ℍ)) (b : Deck R.val),
        projection R.val ∘ F = f.map ∧ F 1 = (b : PSL2) • F 0 := by
  classical
  let J : Fin k ↪ {c : K // c ≠ root} :=
    { toFun := fun j => ⟨e j.castSucc,fun h => Fin.castSucc_ne_last j ((peripheralCuspClassEquiv R.val l P).injective h)⟩
      inj' := fun a b h => Fin.castSucc_injective k ((peripheralCuspClassEquiv R.val l P).injective (congrArg Subtype.val h)) }
  obtain ⟨E,f,hs,hCircle,_,hin,hout,F,γ,hF,hEnd⟩ :=
    actual_planar_reference_loop_for_cusp_subset l.group hCap hf hg root (S.map J)
  let h := liftHomeomorph R.val l
  let q : ClosedLoop (OrbitSurface R.val) := {
    map := ⟨fun t => h (f.map t), h.continuous.comp f.map.continuous⟩
    closed := congrArg h f.closed }
  refine ⟨E,q,?_,?_,?_,?_,F,l.equivalence γ,?_,?_⟩
  · intro a ha b hb hab
    exact hs ha hb (h.injective hab)
  · intro t
    change E ⟨oldPoint l.group (h.symm (h (f.map t))),_⟩ = _
    have hPair : (⟨oldPoint l.group (h.symm (h (f.map t))),old_reference_avoids_root P l (q.map t)⟩ :
        {p : FilledPoint l.group // p ≠ newPoint l.group root}) =
      ⟨oldPoint l.group (f.map t),by
        intro he
        change Sum.inl _ = Sum.inr _ at he
        cases he⟩ := Subtype.ext (congrArg (oldPoint l.group) (h.symm_apply_apply (f.map t)))
    rw [hPair]
    exact hCircle t
  · intro j hj
    exact hin (J j) (Finset.mem_map.mpr ⟨j,hj,rfl⟩)
  · intro j hj
    exact hout (J j) (fun hm => by
      obtain ⟨i,hi,he⟩ := Finset.mem_map.mp hm
      exact hj (J.injective he ▸ hi))
  · funext t
    exact congrArg h (congrFun hF t)
  · rw [lift_action R.val l]
    exact hEnd

end WP.V5.Local.BorderedSource
