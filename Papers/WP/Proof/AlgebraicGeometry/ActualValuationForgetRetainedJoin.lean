import Papers.WP.Proof.AlgebraicGeometry.ActualValuationForgetRestrictedIso

/-! Attaching an elliptic tail preserves stability after dropping the first marking. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract

open TopologicalSpace WP.Geometry WP.Geometry.ComponentStability
open SepTree.Cutting

local notation:max "pt " R:max => Spec (CommRingCat.of R)


variable {S : Scheme.{0}} {g n : ℕ} {K : Type} [Field K] [IsAlgClosed K] (y : pt K ⟶ S)
    (A : StableMarkedCurveFamily S g (n + 1 + 1)) (E : StableMarkedCurveFamily S 1 1)
    (D : StableMarkedCurveFamily S (g + 1) (n + 1))
    (i : A.prestable.curve ⟶ D.prestable.curve)
    (j : E.prestable.curve ⟶ D.prestable.curve)
    [IsClosedImmersion i] [IsClosedImmersion j]
    (hi : i ≫ D.prestable.projection = A.prestable.projection)
    (hj : j ≫ D.prestable.projection = E.prestable.projection)
    (hs : IsPullback (A.prestable.marks (Fin.last (n + 1))) (E.prestable.marks 0) i j)
    (hc : Set.range i ∪ Set.range j = Set.univ)
    (hm : ∀ t : Fin (n + 1), D.prestable.marks t = A.prestable.marks t.castSucc ≫ i)

include hi hj hs hc hm in
theorem retained_join (h : Retained y A.prestable) : Retained y D.prestable := by
  obtain ⟨_,_,h₁,h₂⟩ := fibre_cover A.prestable E.prestable i j hi hj hs hc y
  let _ := actualPointedPrestableGeometricFibre_isReduced A.prestable y
  let _ := actualPointedPrestableGeometricFibre_isReduced E.prestable y
  let _ := actualPointedPrestableGeometricFibre_isReduced D.prestable y
  let _ := (D.prestable.geometricFibres K y).proper
  let _ := E.stable K y
  let a := fun t : Fin (n + 1) => fibreMarks A.prestable y t.succ
  let p := pullback.snd A.prestable.projection y
  let _ : Finite (MarkedFamilyIso p p a a) := h
  refine finite_with_labels (a := a) (b := fibreMarks E.prestable y) (l := 0)
    (c := fun t : Fin n => fibreMarks D.prestable y t.succ)
    (A.prestable.geometricFibres K y) (E.prestable.geometricFibres K y)
    (fibreMap_snd y i hi) (fibreMap_snd y j hj) h₁ h₂
    (fun t => second_projection A.prestable y t.succ) (second_projection E.prestable y) ?_
    (fun t => Fin.elim0 t)
  intro t
  refine ⟨t,?_⟩
  unfold a
  apply pullback.hom_ext
  · rw [first_projection,Category.assoc,fibreMap_fst,first_projection_assoc,hm]
    rfl
  rw [second_projection,Category.assoc,fibreMap_snd,second_projection]

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract
