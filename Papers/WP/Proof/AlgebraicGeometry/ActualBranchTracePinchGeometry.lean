import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceOpenTransfer
/-! Detecting the original node by separating one pair of branches. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function AlgebraicGeometry CategoryTheory WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

variable {K B C : Type} [Field K] [CommRing B] [CommRing C] [Algebra K B] [Algebra K C]

variable (i : B →ₐ[K] C) (v : B →ₐ[K] K) (f g : C →ₐ[K] K)

theorem sub_finite [IsNoetherianRing B] (hf : i.toRingHom.Finite)
    (A : Subalgebra K C) (ha : ∀ b, i b ∈ A) :
    (i.codRestrict A ha).toRingHom.Finite := by
  let _ : Algebra B C := i.toRingHom.toAlgebra
  let _ : Module.Finite B C := hf
  let _ : Algebra B A := (i.codRestrict A ha).toRingHom.toAlgebra
  let j : A →ₗ[B] C := { A.val.toLinearMap.toAddHom with
    map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_injective j Subtype.val_injective

set_option maxHeartbeats 900000 in
-- A single jump equation at the chosen origin suffices after localizing there.
theorem pinch_geometry [IsNoetherianRing B] [Algebra.FiniteType K C]
    [SmoothOfRelativeDimension 1 (Spec.algebraMap K C)]
    (hi : Injective i) (hf : i.toRingHom.Finite)
    (hv : ∀ b, f (i b) = v b) (hu : ∀ b, g (i b) = v b) (hne : f ≠ g)
    (h : ∀ c : C, f c = g c → ∃ a b : B, v a ≠ 0 ∧ i a * c = i b) :
    Nonempty (NodeNeighbourhood (Spec.algebraMap K B) (rational v)) := by
  let D := f.equalizer g
  have hd (b) : i b ∈ D := (hv b).trans (hu b).symm
  let j := i.codRestrict D hd
  obtain ⟨t⟩ := actualTwoRationalPointsPinch_nodeNeighbourhood f g hne
  apply node_open j v (actualPinchOriginResidue f g)
    (fun _ _ e => hi (congrArg Subtype.val e)) (sub_finite i hf D hd) hv _ t
  intro c
  obtain ⟨a,b,ha,hb⟩ := h c.val c.property
  exact ⟨a,b,ha,Subtype.ext hb⟩

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
