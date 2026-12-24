import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneEnergyOverlap

/-! The logarithmic Chern curvature is the normalized complex Hessian
of smooth fibre energies that agree by disk localization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

variable {g n d u v : ℕ} {ι : Type} {Y : ι → Family g n}
    {P : Pieces Y d} {R : P.Pairs} {k : DetFrames P}
    {i j : Index Y} {x y : Model d}

structure Potentials (C : Charts k u v) where
  value : Index Y → Model d → ℝ
  smooth : ∀ i, ContDiffOn ℝ ∞ (value i) (P i).coordinates.domain
  compare : ∀ i j x y hx hy (a : P.curve i x ⟶ P.curve j y),
    Overlap (C.data i x hx) (C.data j y hy) (asFamilyIso a) (value i x) (value j y)

namespace Potentials

variable {C : Charts k u v} (T : Potentials C) (R : P.Pairs)

def weights : Weights C where
  norm i x := Real.exp (T.value i x)
  pos _ _ _ := Real.exp_pos _
  smooth i := (T.smooth i).exp
  change i j x y hx hy a := (T.compare i j x y hx hy a).change

def connection := detChern R k (T.weights.metric R)

/-- Every matrix entry is the Hessian on the original complex atlas, pulled back by
the differential of the oriented real coordinates. -/
theorem curvature {z} (hz : z ∈ (realDiagram R).chart i) :
    (T.connection R).curvature.val i z =
      (extDeriv (dc (Hermitian.J d) (T.value ((changeMap R).onIndex i)))
        ((changeMap R).onChart i z)).compContinuousLinearMap
          (fderiv ℝ ((changeMap R).onChart i) z) := by
  have hx := (changeMap R).mapsChart i hz
  have hs := (T.smooth _).contDiffAt (((diagram R).chartOpen _).mem_nhds hx)
  rw [connection, T.weights.curvature R hz, ← exp_curvature hs]
  rfl

theorem coefficient {z} (hz : z ∈ (realDiagram R).chart i)
    (w : Fin 2 → _) :
    let h := T.value ((changeMap R).onIndex i)
    let p := (changeMap R).onChart i z
    let U := fderiv ℝ ((changeMap R).onChart i) z (w 0)
    let V := fderiv ℝ ((changeMap R).onChart i) z (w 1)
    (T.connection R).curvature.val i z w = (4 * Real.pi)⁻¹ *
      (fderiv ℝ (fun y => fderiv ℝ h y (Hermitian.J d V)) p U -
        fderiv ℝ (fun y => fderiv ℝ h y (Hermitian.J d U)) p V) := by
  have hx := (changeMap R).mapsChart i hz
  have hs := (T.smooth _).contDiffAt (((diagram R).chartOpen _).mem_nhds hx)
  dsimp only
  rw [T.curvature R hz, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ← dc_two _ hs]
  congr 1
  ext j
  fin_cases j <;> rfl

end Potentials

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
