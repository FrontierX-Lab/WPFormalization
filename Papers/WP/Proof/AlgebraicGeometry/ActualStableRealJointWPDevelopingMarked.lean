import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingReference
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingMatch

/-! A reference marking biholomorphic throughout neighbourhoods of all centres. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Metric IsManifold
open scoped Topology Manifold ContDiff UpperHalfPlane MatrixGroups
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Physical.Holonomy.Goldman.Periods.Filling
namespace Developing
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.Geometry.HyperbolicModel WP.V5.Spectral.ActualCuspCountProof

variable {n : ℕ} {R : CofiniteSurfaceGroup} (P : PeripheralSystem R.val n)
local notation "L₀" => classicalLift (Deck R.val) (And.right (Subtype.property R.val))
local notation "Δ₀" => linearGroup R.val

open _root_.AlgebraicGeometry CategoryTheory WP.Geometry.Prestable
open WP.V5.Local.BorderedSource WP.V5.Local.MarkedReference
local notation "G₀" => Spec (CommRingCat.of ℂ)

theorem reference_plane (D : ReferencePants R P 0) (i : Fin n) :
    Nonempty (punctured (referenceCentre P i) ≃ₜ ℂ) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    let : DiscreteTopology (L₀).group := discreteLinear R.val
    let : IsCancelSMul (L₀).group ℍ := freeLinear R.val
    exact actual_reference_punctured_filling_plane P L₀ D i

theorem reference_compact (R : CofiniteSurfaceGroup) : CompactSpace (CompleteSurface R.val) := by
  let l := classicalLift (Deck R.val) R.val.property.2
  let : DiscreteTopology l.group := discreteLinear R.val
  let : IsCancelSMul l.group ℍ := freeLinear R.val
  exact actual_cofinite_filling_compact l.group (actual_reference_native_finite_area R l)

variable {P}

theorem matched (hr : 2 < 2 * 0 + n) (C : StableMarkedCurveFamily G₀ 0 n)
    [Smooth C.prestable.projection] (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val n)
    (D : ReferencePants R P 0) :
    ∃ E : CompleteSurface R.val ≃ₜ Surface hr C, ∀ i,
      E (referenceCentre P i) = Surface.marked hr i ∧
      (∀ᶠ x in 𝓝 (referenceCentre P i), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ E x) ∧
      (∀ᶠ x in 𝓝 (Surface.marked hr i), ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ E.symm x) := by
  let _ := reference_compact R
  let i : Fin n := ⟨0, by omega⟩
  let x := referenceCentre P i
  obtain ⟨e⟩ := punctured_uniformization x (reference_plane P D i)
  obtain ⟨T, _, _⟩ := puncture_extension x (Surface.Sphere.loc hr C true 0)
    (e.trans (Surface.Sphere.plane hr C).symm)
  let _ : ConnectedSpace (Surface hr C) :=
    T.toHomeomorph.connectedSpace_iff.mp inferInstance
  let _ : Infinite (Surface hr C) :=
    Infinite.of_injective _ (Surface.Sphere.loc_injective hr C false)
  have hm : Function.Injective (Surface.marked hr (C := C)) := by
    intro a b h
    by_contra hn
    have he : C.prestable.marks a = C.prestable.marks b := congrArg Surface.point h
    have hd := C.prestable.disjoint hn
    change Disjoint (Set.range (C.prestable.marks a)) (Set.range (C.prestable.marks b)) at hd
    rw [he] at hd
    obtain ⟨p, hp⟩ := Set.range_nonempty (C.prestable.marks b)
    exact Set.disjoint_left.mp hd hp hp
  obtain ⟨f, hf⟩ := match_germs (T ∘ referenceCentre P) (Surface.marked hr (C := C))
    (T.injective.comp (referenceCentre_injective P)) hm
  refine ⟨T.toHomeomorph.trans f, fun j => ?_⟩
  obtain ⟨⟨ha, hb⟩, he⟩ := hf j
  refine ⟨he, ?_, ?_⟩
  · filter_upwards [T.continuous.continuousAt.eventually ha] with y hy
    exact hy.comp y ((T.contMDiff _).of_le (by simp))
  · rw [← he]
    filter_upwards [hb] with y hy
    exact ((T.symm.contMDiff _).of_le (by simp)).comp y hy

end Developing
end Physical.Holonomy.Goldman.Periods.Filling
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
