import Papers.WP.Proof.AlgebraicGeometry.ActualBranchedTargetStableFamily
import Papers.WP.Proof.AlgebraicGeometry.ActualGlobalFourMarkedSmoothParameter

/-! Three labels normalize the ordered points of any irreducible stable rational curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

namespace WP.AlgebraicGeometry.MarkedCurves.StableBranchCover

open TopologicalSpace WP.Geometry.ComponentStability
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.ProjectiveLineSpecialPoints WP.Geometry.Prestable
open WP.AlgebraicGeometry.CurveGenus

variable {K : Type} [Field K]

local notation "L" => projectiveLine K
local notation "π" => lineStructureMorphism K
local notation "k" => Spec (CommRingCat.of K)


variable [IsAlgClosed K] {n : ℕ}

theorem boundary_of_marks (t : Fin n → (k ⟶ L)) (ht : ∀ i, t i ≫ π = 𝟙 _)
    (ha : ∀ i, ∃ j, t j = specialPoint K i) :
    ∃ (U : (projectiveLine K).Opens), (U : Set L).Nonempty ∧
      (U : Set L)ᶜ = Set.range (fun i => t i (closedPoint K)) ∧
      ∀ i, specialPoint K i (closedPoint K) ∉ U := by
  let _ := WP.Geometry.ProjectiveLineGeometry.projectiveLine_integral K
  let _ := WP.Geometry.ProjectiveLineRigidity.lineStructure_proper K
  let _ : IsLocallyNoetherian L := LocallyOfFiniteType.isLocallyNoetherian π
  let _ : CompactSpace L := QuasiCompact.compactSpace_of_compactSpace π
  let _ : IsNoetherian L := ⟨⟩
  let S := Set.range (fun i => t i (closedPoint K))
  have hS : S.Finite := Set.finite_range _
  have hC : ∀ x ∈ S, IsClosed ({x} : Set L) := by
    rintro _ ⟨i,rfl⟩
    let _ : IsClosedImmersion (t i) := isClosedImmersion_of_comp_eq_id π _ (ht i)
    have he : Set.range (t i) = {t i (closedPoint K)} := by
      ext x
      constructor
      · rintro ⟨y,rfl⟩
        exact congrArg (t i) (Subsingleton.elim y (closedPoint K))
      · rintro rfl
        exact Set.mem_range_self _
    rw [← he]
    exact (t i).isClosedEmbedding.isClosed_range
  have hc : IsClosed S := by
    rw [← S.biUnion_of_singleton]
    exact hS.isClosed_biUnion hC
  obtain ⟨p,_,hp⟩ :=
    exists_actualIntegralCurve_rationalPoint_outside_finite_closed π (line_dimension K) hS hC
  refine ⟨⟨Sᶜ,hc.isOpen_compl⟩, ⟨_,hp⟩, compl_compl _, fun i h => ?_⟩
  obtain ⟨j,hj⟩ := ha i
  exact h ⟨j, congrArg (fun f : k ⟶ L => f (closedPoint K)) hj⟩

end WP.AlgebraicGeometry.MarkedCurves.StableBranchCover
