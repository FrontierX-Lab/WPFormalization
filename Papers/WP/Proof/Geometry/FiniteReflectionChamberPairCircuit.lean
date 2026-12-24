import Papers.WP.Proof.Geometry.FiniteReflectionChamberFold

/-! An actual chamber arc lifts to a double circuit representing the literal
ordered product of its endpoint reflections. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups Topology unitInterval
open Set

namespace WP.Geometry.HyperbolicModel.ConvexDomain

open Axial

/-- The circuit from the two fixed chamber copies has exactly the original
matrix product at its upstairs endpoint. Its folded image is the given
physical chamber path in both halves. -/
theorem finiteReflectionChamberPairCircuit {ι : Type*} [Finite ι]
    (P : ι → SL(2, ℝ)) (o : ℍ) (ho : ∀ i, 0 < ((P i)⁻¹ • o).re)
    (i j : ι) (A : finiteReflectionChamberEvenGroup P o ho)
    (hA : Matrix.SpecialLinearGroup.mapGL ℝ A.val = reflectionLift (P j) * reflectionLift (P i))
    (x y : finiteReflectionChamber P) (p : Path x y)
    (hx : x.val ∈ range (conjugateAxis (P i))) (hy : y.val ∈ range (conjugateAxis (P j)))
    (F : OrbitSurface (finiteReflectionChamberEvenGroup P o ho) → finiteReflectionChamber P)
    (hL : ∀ z : finiteReflectionChamber P, F (OrbitSurface.projection _ z.val) = z)
    (hR : ∀ z : finiteReflectionChamber P,
      F (OrbitSurface.projection _ (reflectionLift (P j) • z.val)) = z) :
    ∃ q : Path x.val (A • x.val), ∀ t, F (OrbitSurface.projection _ (q t)) ∈ range p := by
  have hx' : reflectionLift (P i) • x.val = x.val := by
    rw [reflectionLift_action]
    exact (frameReflection_fixed_iff _ _).mpr hx
  have hy' : reflectionLift (P j) • y.val = y.val := by
    rw [reflectionLift_action]
    exact (frameReflection_fixed_iff _ _).mpr hy
  have hEnd : A • x.val = reflectionLift (P j) • x.val := by
    change Matrix.SpecialLinearGroup.mapGL ℝ A.val • x.val = _
    rw [hA, mul_smul, hx']
  let L : Path x.val y.val := p.map continuous_subtype_val
  let R : Path y.val (A • x.val) :=
    (L.symm.map (continuous_const_smul (reflectionLift (P j)))).cast hy'.symm hEnd
  refine ⟨L.trans R, fun t => ?_⟩
  rw [Path.trans_apply]
  split_ifs
  · change F (OrbitSurface.projection _ (p _).val) ∈ range p
    rw [hL]
    exact mem_range_self _
  · change F (OrbitSurface.projection _ (reflectionLift (P j) • (p _).val)) ∈ range p
    rw [hR]
    exact mem_range_self _

end WP.Geometry.HyperbolicModel.ConvexDomain
