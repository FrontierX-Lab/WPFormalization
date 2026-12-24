import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPAlgebraizeParts

/-! Comparison of regular sections with analytic functions on a smooth compact curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Comparison

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre

local notation "k₀" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ
variable {g n : ℕ} {hr : 2 < 2 * g + n}
    {C : StableMarkedCurveFamily k₀ g n} [Smooth C.prestable.projection]

local notation "X" => C.prestable.curve
local notation "q" => C.prestable.projection
local notation "M" => Surface hr C
local notation "ev" => actualMarkedOpenEvaluation


open IsManifold
variable {x : Surface hr C} {U : C.prestable.curve.Opens} {f g₁ : Surface hr C → ℂ}

variable {ι : Type}

theorem Extends.add (hf : Extends f x) (hg : Extends g₁ x) : Extends (f + g₁) x := by
  obtain ⟨a,ha,he⟩ := hf
  obtain ⟨b,hb,hb'⟩ := hg
  exact ⟨a + b,ha.add hb,he.add hb'⟩

theorem Extends.smul (c : ℂ) (hf : Extends f x) : Extends (c • f) x := by
  obtain ⟨a,ha,he⟩ := hf
  exact ⟨c • a,contMDiffAt_const.mul ha,he.const_smul c⟩

theorem Extends.sum (s : Finset ι) (F : ι → M → ℂ)
    (hf : ∀ i ∈ s, Extends (F i) x) : Extends (∑ i ∈ s, F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨0,contMDiffAt_const,.rfl⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

omit [Smooth C.prestable.projection] in
theorem combination [Fintype ι] (c : ι → ℂ) (d : ι → Γ(X, U)) :
    letI := actualOpenGroundAlgebra q U
    readSection (hr := hr) (∑ i, c i • d i) =
      ∑ i, c i • (readSection (hr := hr) (d i)) := by
  let _ := actualOpenGroundAlgebra q U
  funext y
  rw [Finset.sum_apply]
  by_cases hy : ⊤ ≤ y.point ⁻¹ᵁ U
  · let a := actualMarkedOpenEvaluationAlgHom q y.point y.ground U hy
    simp only [Pi.smul_apply,readSection,dite_eq_left hy]
    change a (∑ i, c i • d i) = ∑ i, c i • a (d i)
    simp
  · simp [readSection,hy]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Comparison
