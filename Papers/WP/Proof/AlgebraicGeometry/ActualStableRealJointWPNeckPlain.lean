import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNRecognition
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyPlot

/-! The smooth unmarked part of a stable fibre, tested on holomorphic disks. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable

open ComplexEtale

variable {g n : ℕ}

abbrev Plain (C : Physical.Object g n) :=
  {p : Point C.prestable.curve // p ≫ C.prestable.projection = 𝟙 _ ∧
    p (IsLocalRing.closedPoint ℂ) ∈ C.prestable.projection.smoothLocus ∧
    ∀ i, p ≠ C.prestable.marks i}

def MapsPlots {C D : Physical.Object g n} (e : Plain C → Plain D) : Prop :=
  ∀ a : ℂ → Plain C, ∀ z, Brody.Plot (fun w => (a w).val) z →
    Brody.Plot (fun w => (e (a w)).val) z

def SamePlain (C D : Physical.Object g n) : Prop :=
  ∃ e : Plain C ≃ Plain D, MapsPlots e ∧ MapsPlots e.symm

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Realizable
