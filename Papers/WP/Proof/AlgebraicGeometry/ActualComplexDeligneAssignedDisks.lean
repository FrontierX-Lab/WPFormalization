import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneRootRecord

/-! A labelled family with pairwise distinct charts gives all shifted disks at once. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

local notation "ground" => Spec (CommRingCat.of ℂ)

namespace FibreIntegral.Plane

variable {ι : Type} [Fintype ι] {C : Cover ι}
    {g n k l a b : ℕ} {F : StableMarkedCurveFamily ground g n}
    {x : Triple F} {p q : Data x k l} {D : Cut F a b}
    {m f h : ι → ℂ → ℝ} {positive : Bool}

structure Assigned (positive : Bool) (C : Cover ι) (m f h : ι → ℂ → ℝ)
    (p q : Data x k l) (D : Cut F a b) where
  label : Fin b ↪ ι
  root : Fin b → ℂ
  records : ∀ j, Recorded positive (C.weight (label j) (label j)) (m (label j)) (f (label j))
    (h (label j)) (root j) (relative p q D j)

variable {B : Disks p q D (ι × ℂ)} (J : Sliding C B)

theorem Sliding.density_outside {i : ι} (hi : i ∉ Set.range J.label) (z : ℂ) :
    J.density i z = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro j _
  exact ite_eq_right (fun he => hi ⟨j,he.symm⟩)

theorem Sliding.density_at (hi : Function.Injective J.label) (j : Fin b) (z : ℂ) :
    J.density (J.label j) z =
      Radial.zeroForm (B.piece j).radius (z - J.root j) ![1, Complex.I] := by
  classical
  rw [density,Finset.sum_eq_single j]
  · exact ite_eq_left rfl
  · intro i _ hn
    exact ite_eq_right (fun he => hn (hi he).symm)
  · simp

theorem Assigned.disks (U : Assigned positive C m f h p q D) :
    ∃ B : Disks p q D (ι × ℂ), ∃ J : Sliding C B, J.label = U.label ∧
      B.Reads (fun z => h z.1 z.2) ∧ ∀ j, ∃ P S : ℝ,
        (B.piece j).radius ≤ P ∧ Branch positive (C.weight (J.label j) (J.label j))
          (m (J.label j)) (f (J.label j)) (J.root j) P S ∧
        ∀ z ∈ closedBall (J.root j) P, HarmonicAt (h (J.label j)) z := by
  choose B hB hd using fun j => (U.records j).choose
  let L : Disks p q D (ι × ℂ) := ⟨B,fun j z => (U.label j,U.root j + z)⟩
  let J : Sliding C L := ⟨U.label,U.root,fun _ _ => rfl,fun i z hz => (hB i z hz).1⟩
  exact ⟨L,J,rfl,fun i z hz => (hB i z hz).2,hd⟩

end FibreIntegral.Plane

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
