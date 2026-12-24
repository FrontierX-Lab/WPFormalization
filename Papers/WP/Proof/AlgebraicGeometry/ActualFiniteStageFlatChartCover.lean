import Papers.WP.Proof.AlgebraicGeometry.ActualBaseChangedAffineTransitionLimit
import Papers.WP.Proof.AlgebraicGeometry.ActualFlatPointwiseChartDescent
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-! An actual covering by flat étale charts on a finite model gives
flatness of the same model after a finite scalar refinement. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {I J : Type} [Category.{0} I] [IsCofiltered I]

/-- If actual open chart images cover the inverse-limit source, then
their pullbacks already cover a finite refinement. -/
theorem exists_actualFiniteStageJointlySurjectiveOpenCharts
    (D : I ⥤ Scheme.{0}) (c : Cone D) (hc : IsLimit c)
    [∀ {i j : I} (u : i ⟶ j), IsAffineHom (D.map u)]
    [∀ i, CompactSpace ↥(D.obj i)]
    (i : I) (Z : J → Scheme.{0}) (g : ∀ l, Z l ⟶ D.obj i)
    (hOpen : ∀ l, IsOpenMap (g l))
    (hCover : ∀ x : c.pt, ∃ l, c.π.app i x ∈ Set.range (g l)) :
    ∃ (k : I) (v : k ⟶ i), ∀ x : D.obj k,
      ∃ l, x ∈ Set.range (pullback.fst (D.map v) (g l)) := by
  let U : (D.obj i).Opens :=
    ⟨⋃ l, Set.range (g l), isOpen_iUnion (fun l ↦ (hOpen l).isOpen_range)⟩
  have hTop : c.π.app i ⁻¹ᵁ U = ⊤ := by
    apply top_unique
    intro x _
    exact Set.mem_iUnion.mpr (hCover x)
  obtain ⟨k, v, hv⟩ := exists_map_eq_top D c hc U hTop
  refine ⟨k, v, fun x ↦ ?_⟩
  have hx : D.map v x ∈ U := by
    change x ∈ D.map v ⁻¹ᵁ U
    rw [hv]
    exact Set.mem_univ x
  obtain ⟨l, y, hy⟩ := Set.mem_iUnion.mp hx
  obtain ⟨z, hz, _⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := D.map v) (g := g l) x y hy.symm
  exact ⟨l, z, hz⟩

set_option maxHeartbeats 1000000 in
-- The chart morphisms and the original projection both retain their literal pullback maps.
/-- Once maps from the finite étale charts to the chosen curve model
are present, a later scalar extension of that very model is flat.
It suffices that their actual pullbacks cover on the original limit. -/
theorem exists_actualFiniteStageFlat_of_etaleChartCover
    {S X : Scheme.{0}} (p : X ⟶ S)
    (D : I ⥤ Scheme.{0}) (t : D ⟶ (Functor.const I).obj S)
    (c : Cone D) (q : c.pt ⟶ S) (hq : ∀ i, c.π.app i ≫ t.app i = q) (hc : IsLimit c)
    [∀ {i j : I} (u : i ⟶ j), IsAffineHom (D.map u)]
    [∀ i, CompactSpace ↥(pullback (t.app i) p)]
    (i : I) (Z : J → Scheme.{0}) (g : ∀ l, Z l ⟶ pullback (t.app i) p)
    (hEtale : ∀ l, Etale (g l)) (hChart : ∀ l, Flat (g l ≫ pullback.fst (t.app i) p))
    (hCover : ∀ x : ↥(pullback q p), ∃ l,
      (actualBaseChangedAffineTransitionCone D t p c q hq).π.app i x ∈ Set.range (g l)) :
    ∃ k : I, Flat (pullback.fst (t.app k) p) := by
  let F := actualBaseChangedAffineTransitionDiagram D t p
  let c' := actualBaseChangedAffineTransitionCone D t p c q hq
  let hc' := actualBaseChangedAffineTransitionCone_isLimit D t p c q hq hc
  have _ {i j : I} (u : i ⟶ j) : IsAffineHom (F.map u) := inferInstanceAs
    (IsAffineHom ((actualBaseChangedAffineTransitionDiagram D t p).map u))
  have _ (i : I) : CompactSpace ↥(F.obj i) := inferInstanceAs (CompactSpace ↥(pullback (t.app i) p))
  have hOpen (l : J) : IsOpenMap (g l) := by
    let _ : Etale (g l) := hEtale l
    exact (g l).isOpenMap
  obtain ⟨k, v, hv⟩ :=
    exists_actualFiniteStageJointlySurjectiveOpenCharts F c' hc' i Z g hOpen hCover
  refine ⟨k, WP.AlgebraicGeometry.actualFlat_of_pointwiseFlatCharts _ (fun x ↦ ?_)⟩
  obtain ⟨l, z, hz⟩ := hv x
  let G := F.map v
  let j := pullback.fst G (g l)
  let _ : Etale (g l) := hEtale l
  have hFlat : Flat j := MorphismProperty.pullback_fst _ _ (inferInstance : Flat (g l))
  let H := IsPullback.of_hasPullback G (g l)
  let A := actualBaseChangedAffineTransitionDiagram_map_isPullback D t p v
  have hComp : Flat (j ≫ pullback.fst (t.app k) p) :=
    MorphismProperty.of_isPullback (P := @Flat) (H.flip.paste_vert A) (hChart l)
  exact ⟨_, j, z, hz, hFlat, hComp⟩

end WP.AlgebraicGeometry.MarkedCurves
