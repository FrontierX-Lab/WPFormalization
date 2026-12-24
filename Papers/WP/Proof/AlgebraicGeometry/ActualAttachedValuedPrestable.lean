import Papers.WP.Proof.AlgebraicGeometry.ActualAttachedReducedFibres
import Papers.WP.Proof.AlgebraicGeometry.ActualAttachedCriterion

/-! Clutch two pointed prestable families over any valuation ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree.Attach

open WP.Geometry.Prestable

open Cutting

variable {V : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    {g d m l : ℕ}
local notation "S" => Spec (CommRingCat.of V)

theorem join (A : PointedPrestableFamily S g (m + 1))
    (B : PointedPrestableFamily S d (l + 1)) :
    ∃ (D : PointedPrestableFamily S (g + d) (m + l)) (i : A.curve ⟶ D.curve)
      (j : B.curve ⟶ D.curve),
      IsClosedImmersion i ∧ IsClosedImmersion j ∧ i ≫ D.projection = A.projection ∧
      j ≫ D.projection = B.projection ∧
      IsPullback (A.marks (Fin.last m)) (B.marks (Fin.last l)) i j ∧
      Set.range i ∪ Set.range j = Set.univ ∧
      D.marks = Fin.addCases (fun t => A.marks t.castSucc ≫ i)
        (fun t => B.marks t.castSucc ≫ j) := by
  let _ := A.proper
  let _ := B.proper
  let _ := A.lfp
  let _ := B.lfp
  let _ := A.flat
  let _ := B.flat
  let _ := A.reduced
  let _ := B.reduced
  obtain ⟨Z,r,i,j,⟨D⟩⟩ := exists_gluing (A.section_eq (Fin.last m)) (B.section_eq (Fin.last l))
  let _ := D.proper
  let _ := D.isFlat
  let _ := D.lfp
  let _ := D.first
  let _ := D.second
  let _ := reduced_total r (reduced_change D)
  have hf : ∀ (K : Type) [Field K] (y : Spec (CommRingCat.of K) ⟶ S),
      Clutch.FibreAttachment A B r y := by
    intro K _ y
    obtain ⟨h₁,h₂,h₃,h₄⟩ := fibre_cover A B i j D.over_i D.over_j D.cartesian D.covers y
    exact ⟨_,_,h₁,h₂,fibreMap_snd y i D.over_i,fibreMap_snd y j D.over_j,h₃,h₄⟩
  exact ⟨Clutch.family A B r i j D.over_i D.over_j D.cartesian D.covers (reduced_change D) hf,
    i, j, D.first, D.second, D.over_i, D.over_j, D.cartesian, D.covers, rfl⟩

theorem attached (V K : Type) [CommRing V] [IsDomain V] [ValuationRing V]
    [Field K] [Algebra V K] : Attached V K := by
  apply Attached.of_cover
  intro m l A B
  exact join A.prestable B.prestable

end WP.AlgebraicGeometry.MarkedCurves.SepTree.Attach
