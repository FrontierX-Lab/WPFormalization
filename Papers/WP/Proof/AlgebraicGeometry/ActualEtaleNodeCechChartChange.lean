import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleNodeAdjunctionCechDescent

/-! Actual pair transitions commute with an étale refinement and with a
change of the original relative node chart on the same cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open Algebra.TensorProduct TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry.UniversalSmoothing

variable {R A C D B T : Type} [CommRing R] [CommRing A] [CommRing C] [CommRing D]
  [CommRing B] [CommRing T] [Algebra R A] [Algebra A B] [Algebra A T] [Algebra R B] [Algebra R T]
  [IsScalarTower R A B] [IsScalarTower R A T] [Algebra.Etale A B] [Algebra.Etale A T]

private def onChart {E F : Type} [CommRing E] [CommRing F] [Algebra A E] [Algebra A F]
    [Algebra R E] [Algebra R F] [IsScalarTower R A E] [IsScalarTower R A F]
    [Algebra.Etale A E] [Algebra.Etale A F]
    (c : ActualAffineRelativeNodeChartMaps R C E) (f : E →ₐ[A] F) :
    ActualAffineRelativeNodeChartMaps R C F :=
  c.refine (f.restrictScalars R) (actualEtaleAlgHom_of_etale f)

local instance {E : Type} [CommRing E] [Algebra A E] [Algebra.Etale A E] :
    Algebra.Etale A (E ⊗[A] E) := actualEtaleAffineCechPair_etale A E

private abbrev left (E : Type) [CommRing E] [Algebra A E] : E →ₐ[A] E ⊗[A] E :=
  Algebra.TensorProduct.includeLeft (R := A) (S := A)

private abbrev right (E : Type) [CommRing E] [Algebra A E] : E →ₐ[A] E ⊗[A] E :=
  Algebra.TensorProduct.includeRight (R := A)

private theorem onChart_comp {E F : Type} [CommRing E] [CommRing F] [Algebra A E] [Algebra A F]
    [Algebra R E] [Algebra R F] [IsScalarTower R A E] [IsScalarTower R A F]
    [Algebra.Etale A E] [Algebra.Etale A F]
    (l : ActualAffineRelativeNodeChartMaps R C B) (f : B →ₐ[A] E) (g : E →ₐ[A] F) :
    onChart (onChart l f) g = onChart l (g.comp f) :=
  l.refine_comp (f.restrictScalars R) (g.restrictScalars R) _ _ _

/-- A change between two actual native charts is a multiplication satisfying
the descent equation with their actual pair transitions. -/
theorem actualEtaleNodeAdjunctionCechUnit_chartChange
    (l : ActualAffineRelativeNodeChartMaps R C B) (r : ActualAffineRelativeNodeChartMaps R D B) :
    left (A := A) B (l.frameUnit r : B) * (actualEtaleNodeAdjunctionCechUnit (A := A) r : B ⊗[A] B) =
      (actualEtaleNodeAdjunctionCechUnit (A := A) l : B ⊗[A] B) * right (A := A) B (l.frameUnit r : B) := by
  let α : B →ₐ[A] B ⊗[A] B := left (A := A) B
  let β : B →ₐ[A] B ⊗[A] B := right (A := A) B
  let l₁ := onChart l α
  let l₂ := onChart l β
  let r₁ := onChart r α
  let r₂ := onChart r β
  have hα : α (l.frameUnit r : B) = (l₁.frameUnit r₁ : B ⊗[A] B) :=
    congrArg Units.val (l.frameUnit_refine r (α.restrictScalars R) (actualEtaleAlgHom_of_etale α))
  have hβ : β (l.frameUnit r : B) = (l₂.frameUnit r₂ : B ⊗[A] B) :=
    congrArg Units.val (l.frameUnit_refine r (β.restrictScalars R) (actualEtaleAlgHom_of_etale β))
  change α (l.frameUnit r : B) * (r₁.frameUnit r₂ : B ⊗[A] B) =
    (l₁.frameUnit l₂ : B ⊗[A] B) * β (l.frameUnit r : B)
  rw [hα, hβ]
  exact congrArg (fun v : (B ⊗[A] B)ˣ => (v : B ⊗[A] B))
    ((l₁.frameUnit_cocycle r₁ r₂).symm.trans (l₁.frameUnit_cocycle l₂ r₂))

/-- The actual pair transition pulls back along a map of two affine étale covers. -/
theorem actualEtaleNodeAdjunctionCechUnit_refinement
    (c : ActualAffineRelativeNodeChartMaps R C B) (f : B →ₐ[A] T) :
    Units.map (Algebra.TensorProduct.map f f).toMonoidHom
        (actualEtaleNodeAdjunctionCechUnit (A := A) c) =
      actualEtaleNodeAdjunctionCechUnit (A := A) (onChart c f) := by
  let g : B ⊗[A] B →ₐ[A] T ⊗[A] T := Algebra.TensorProduct.map f f
  let α : B →ₐ[A] B ⊗[A] B := left (A := A) B
  let β : B →ₐ[A] B ⊗[A] B := right (A := A) B
  let α' : T →ₐ[A] T ⊗[A] T := left (A := A) T
  let β' : T →ₐ[A] T ⊗[A] T := right (A := A) T
  let l := onChart c α
  let r := onChart c β
  have h := l.frameUnit_refine r (g.restrictScalars R) (actualEtaleAlgHom_of_etale g)
  change Units.map g.toMonoidHom (l.frameUnit r) =
    (onChart l g).frameUnit (onChart r g) at h
  have hα : g.comp α = α'.comp f := Algebra.TensorProduct.map_comp_includeLeft f f
  have hβ : g.comp β = β'.comp f := Algebra.TensorProduct.map_comp_includeRight f f
  change Units.map g.toMonoidHom (l.frameUnit r) =
    (onChart (onChart c f) α').frameUnit (onChart (onChart c f) β')
  rw [onChart_comp, onChart_comp, ← hα, ← hβ, ← onChart_comp, ← onChart_comp]
  exact h

end WP.AlgebraicGeometry.UniversalSmoothing
