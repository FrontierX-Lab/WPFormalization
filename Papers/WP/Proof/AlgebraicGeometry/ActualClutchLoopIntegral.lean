import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopMetric
import Papers.WP.Proof.AlgebraicGeometry.ActualClutchSeparatingPairing

/-! Normalize the self-node pairing by ordered comparisons and descend through Stokes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

open ComplexEtale ComplexEtale.Pieces
open WP.Geometry.IntrinsicConormalMatching.Coherence
local notation "pt" => Spec (CommRingCat.of ℂ)
variable {g n d : ℕ} {ι : Type}
    {Y : ι → Family g (n + 2)}
    {P : Pieces Y d} (u : Cutoff P)
    {i j : Index Y} {x y : Model d}

open MeasureTheory WP.Geometry.Cohomology

variable {N : ℕ} (U : FiniteCover P N) (R : P.Pairs)

def total (i : Index Y) (x : Model d) : ℝ := ∑ a, weight (U.piece a) i x

theorem total_eq (hx : x ∈ (P i).coordinates.domain) : total U i x = U.total R i x := by
  simp only [total,FiniteCover.total,weight_eq _ R hx]

def normalized (a : Fin N) (x : RealModel d) : ℝ :=
  (U.piece a).realWeight x / total U (U.piece a).target (complexify d x)

theorem normalized_eq (a : Fin N) (x : RealModel d) :
    normalized U a x = (U.normalized R a).realWeight x := by
  let u := U.piece a
  let z := complexify d x
  change u.weight z / total U u.target z = u.weight z / U.total R u.target z
  by_cases h : u.weight z = 0
  · rw [h,zero_div,zero_div]
  rw [total_eq U R (u.inside (u.supported _ h))]

variable (α : (realDiagram R).closedForms (2 * d))

def integral : ℝ :=
  ∑ a, ∫ z, normalized U a z *
    α.val.val (U.piece a).target z (Pi.basisFun ℝ (Fin (2 * d)))

theorem integrate_forms :
    integral U R α = U.pair R (((realDiagram R).exactForms (2 * d)).mkQ α) := by
  rw [U.pair_mk R α,integral]
  simp only [normalized_eq U R]
  rfl

theorem stokes (h : α ∈ (realDiagram R).exactForms (2 * d)) :
    integral U R α = 0 := by
  have he : ((realDiagram R).exactForms (2 * d)).mkQ α = 0 := by
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
    exact h
  rw [integrate_forms,he,map_zero]

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
