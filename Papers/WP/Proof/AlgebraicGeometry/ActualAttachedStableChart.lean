import Papers.WP.Proof.AlgebraicGeometry.ActualAttachedFlatAffine

/-! Ordered clutching of stable families on arbitrary reduced affine charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree.Attach

variable {S X Y Z : Scheme.{0}} {p : X ⟶ S} {q : Y ⟶ S}
    {a : S ⟶ X} {b : S ⟶ Y} {i : X ⟶ Z} {j : Y ⟶ Z} {r : Z ⟶ S}

open WP.Geometry.Prestable Cutting TopologicalSpace

theorem Gluing.flat_on_chart [IsAffine S] [Flat p] [Flat q] (D : Gluing p q a b r i j) :
    Flat r := by
  let t := S.isoSpec.inv
  let _ : Flat (pullback.snd r t) := (D.change t).affine_flat
  have eq : r = inv (pullback.fst r t) ≫ pullback.snd r t ≫ t := by
    rw [← pullback.condition, IsIso.inv_hom_id_assoc]
  rw [eq]
  infer_instance

variable [IsAffine S] [IsReduced S] [Finite (irreducibleComponents S)] {g d m l : ℕ}

theorem chart_join (A : PointedPrestableFamily S g (m + 1))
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
  let _ := D.flat_on_chart
  let _ := D.lfp
  let _ := D.first
  let _ := D.second
  let _ : GeometricallyReduced r := Clutch.family_reduced r (reduced_change D)
  let _ := GeometricallyReduced.isReduced_of_flat_of_finite_irreducibleComponents r
  have hf : ∀ (K : Type) [Field K] (y : Spec (CommRingCat.of K) ⟶ S),
      Clutch.FibreAttachment A B r y := by
    intro K _ y
    obtain ⟨h₁,h₂,h₃,h₄⟩ := fibre_cover A B i j D.over_i D.over_j D.cartesian D.covers_base y
    exact ⟨_,_,h₁,h₂,fibreMap_snd y i D.over_i,fibreMap_snd y j D.over_j,h₃,h₄⟩
  exact ⟨Clutch.family A B r i j D.over_i D.over_j D.cartesian D.covers_base (reduced_change D) hf,
    i, j, D.first, D.second, D.over_i, D.over_j, D.cartesian, D.covers_base, rfl⟩

theorem stable_chart_join (A : StableMarkedCurveFamily S g (m + 1))
    (B : StableMarkedCurveFamily S d (l + 1)) :
    ∃ (D : StableMarkedCurveFamily S (g + d) (m + l))
      (i : A.prestable.curve ⟶ D.prestable.curve) (j : B.prestable.curve ⟶ D.prestable.curve)
      (hi : i ≫ D.prestable.projection = A.prestable.projection)
      (hj : j ≫ D.prestable.projection = B.prestable.projection),
      D.prestable.marks = Fin.addCases (fun t => A.prestable.marks t.castSucc ≫ i)
        (fun t => B.prestable.marks t.castSucc ≫ j) ∧
      IsClosedImmersion i ∧ IsClosedImmersion j ∧
      IsPullback (A.prestable.marks (Fin.last m)) (B.prestable.marks (Fin.last l)) i j ∧
      Set.range i ∪ Set.range j = Set.univ ∧
      ∀ (K : Type) [Field K] (y : Spec (CommRingCat.of K) ⟶ S),
        IsPushout (fibreMarks A.prestable y (Fin.last m)) (fibreMarks B.prestable y (Fin.last l))
          (fibreMap y i hi) (fibreMap y j hj) := by
  obtain ⟨D,i,j,hi',hj',hi,hj,hp,hc,hm⟩ := chart_join A.prestable B.prestable
  let _ := D.reduced
  exact ⟨⟨D, stable_glue_general A B D i j hi hj hm hp hc⟩,i,j,hi,hj,hm,hi',hj',hp,hc,
    fun _ _ y => fibre_pushout A.prestable B.prestable i j hi hj hp hc y⟩

end WP.AlgebraicGeometry.MarkedCurves.SepTree.Attach
