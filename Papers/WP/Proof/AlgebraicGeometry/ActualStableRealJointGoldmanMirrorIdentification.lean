import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanMirrorStabilizer

/-! Reflection of a physical orbit identification preserves the entire stabilizer. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise


namespace Reflection

open Filling.Developing.Mirror WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open scoped UpperHalfPlane

variable {n : ℕ} {G : CofiniteSurfaceGroup} (P : PeripheralSystem G.val n)
  {M : WPSource.GeometricMarkingGroup P} (C : BorderedWP.InversePrecompositionAction P 0 M)
local notation "Raw" => BorderedWP.MarkedRepresentation P 0
local notation "Word" => Deck G.val
local notation "X₀" => BorderedWP.MarkedClass P 0

variable (e : MulAut (Deck G.val)) (L : ℍ ≃ₜ ℍ)
  (hL : ∀ (a : Deck G.val) z, L ((a : PSL2) • z) = (e a : PSL2) • L z)
  (he : ∀ i, IsConj (P.generator i)⁻¹ (e (P.generator i)))
variable (κ τ : BorderedWP.MarkedRepresentation P 0 → BorderedWP.MarkedRepresentation P 0)
  (hk : ∀ (u : BorderedWP.MarkedRepresentation P 0) (a : Deck G.val), (κ u).val.hom a =
    reflectingPSL (u.val.hom (e a)))
  (ht : ∀ (u : BorderedWP.MarkedRepresentation P 0) (a : Deck G.val), (τ u).val.hom a =
    reflectingPSL (u.val.hom (e.symm a)))


include hL he hk ht in
theorem mirror_identification {g : ℕ} (J : Identification g C) :
    ∃ J' : Identification g C, ∀ (Y : Physical.Object g n) (hy : Smooth Y.prestable.projection)
      (u : Raw), J.proj Y hy = toModuli u → J'.proj Y hy = toModuli (κ u) := by
  let m : BorderedWP.Moduli P 0 → BorderedWP.Moduli P 0 :=
    Quot.lift (fun u => toModuli (κ u))
      (fun u v h => descends P e κ (fun j => Or.inr (he j)) hk u v (Quot.sound h))
  have hm : Function.Injective m := by
    intro x y
    induction x using Quot.inductionOn with
    | h u =>
      induction y using Quot.inductionOn with
      | h v =>
        intro h
        have h' := descends P e.symm τ (fun j => Or.inr (inverse_labels P e he j)) ht
          (κ u) (κ v) h
        rw [undo P e hk ht u,undo P e hk ht v] at h'
        exact h'
  refine ⟨⟨fun Y hy => m (J.proj Y hy),?_,?_⟩,fun Y hy u h => congrArg m h⟩
  · intro Y Z h k
    exact hm.eq_iff.trans (J.classify Y Z h k)
  intro x
  induction x using Quot.inductionOn with
  | h u =>
    obtain ⟨Y,hY,hy,⟨E⟩⟩ := J.realize (BorderedWP.toMarkedClass (τ u))
    have hu := undo P e.symm ht hk u
    obtain ⟨K⟩ := mirror_stabilizer P C e L hL he κ τ hk ht (τ u)
    rw [hu] at K
    refine ⟨Y,hY,?_,⟨K.symm.trans E⟩⟩
    rw [hy]
    exact congrArg (fun r : Raw => toModuli r) hu

end Reflection

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
