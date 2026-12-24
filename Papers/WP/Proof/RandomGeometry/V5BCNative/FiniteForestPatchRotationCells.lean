import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestPatchRotationLaw
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestCutEndpointAngles
import Papers.WP.Proof.RandomGeometry.V5BCNative.RootPrefixGeometry.FiniteSupport

/-! Away from the null original right-angle equalities, every cyclic patch
slot satisfies the same original strict forest angular domain. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open Common VertexRoot CyclicReroot RootPrefixGeometry
open WP.V5.Brownian.BC.Geometry

private theorem noRightCubicAngles_of_vertexOpposite (s : Shape) (x : Coordinates s)
    (h : ∀ v j, vertexOpposite s x v j ≠ Real.pi / 2) : noRightCubicAngles ⟨s,x⟩ := by
  intro i
  let z := vertexPartitionEquiv s (.inl i)
  let ab := cubicAngles s x i
  have hA (j : Fin 3) : triangleOpposite ab j ≠ Real.pi / 2 := by
    have hEq := vertexOpposite_actual (⟨s,x⟩ : FiniteTree) z j
    rw [actual_vertexAngles_cubic] at hEq
    change vertexOpposite s x z j = triangleOpposite ab j at hEq
    rw [← hEq]
    exact h z j
  refine ⟨hA 1,hA 2,?_⟩
  have h₀ : Real.pi - ab.1 - ab.2 ≠ Real.pi / 2 := hA 0
  exact fun he => h₀ (by linarith)

theorem successor_noRightCubicAngles (s : Shape) (x : Coordinates s)
    (h : noRightCubicAngles ⟨s,x⟩) :
    noRightCubicAngles ⟨successorShape s,successorCoordinates s x⟩ := by
  apply noRightCubicAngles_of_vertexOpposite
  intro v j
  obtain ⟨a,rfl⟩ := (successorVertexIndexEquiv s).surjective v
  obtain ⟨k,rfl⟩ := (successorPortEquiv s a).surjective j
  rw [successorVertex_indexedOpposite]
  exact vertexOpposite_ne_half s x h a k

private theorem rootOpposite_ne_half (s : Shape) (x : Coordinates s)
    (h : noRightCubicAngles ⟨s,x⟩) : rootOpposite s x ≠ Real.pi / 2 := by
  have h₀ := vertexOpposite_ne_half s x h (.inr (nodeRootIndex s)) 0
  cases s with
  | nil => exact h₀
  | node u l r => cases u; exact h₀

private theorem successorForestChildren_half_iff (p : PatchShape) (a : FiniteChildren p) :
    (∀ j : BlackPort (successorPatch p),
      StrictAdmissible (Real.pi / 2) (successorForestChildren p a j).1
        (successorForestChildren p a j).2) ↔
      ∀ j : BlackPort p, StrictAdmissible (Real.pi / 2) (a j).1 (a j).2 := by
  let C (t : FiniteTree) := StrictAdmissible (Real.pi / 2) t.1 t.2
  let E := successorBlackPortEquiv p
  change (∀ j, C (successorForestChildren p a j)) ↔ ∀ j, C (a j)
  constructor
  · intro h j
    have hJ := h (successorBlackPortEquiv p j)
    rwa [successorForestChildren_apply] at hJ
  · intro h j
    have hj : successorBlackPortEquiv p (E.symm j) = j := E.apply_symm_apply j
    rw [← hj,successorForestChildren_apply]
    exact h (E.symm j)

theorem successorFiniteForest_cells_iff (d : FiniteForestSeed)
    (h : noRightCubicAngles ⟨d.1.shape,d.2.1.1⟩) :
    ForestCellSupport (successorFiniteForest d) ↔ ForestCellSupport d := by
  have hNext := successor_noRightCubicAngles d.1.shape d.2.1.1 h
  have hPatch : BlobPatchCell (successorFiniteForest d).1 (successorFiniteForest d).2.1.1 ↔
      BlobPatchCell d.1 d.2.1.1 :=
    successor_blobPatchCell_iff d.1 d.2.1.1 (rootOpposite_ne_half _ _ h)
      (rootOpposite_ne_half _ _ hNext)
  exact and_congr hPatch (successorForestChildren_half_iff d.1 d.2.2)

end WP.V5.Brownian.BC.FiniteForestCoding
