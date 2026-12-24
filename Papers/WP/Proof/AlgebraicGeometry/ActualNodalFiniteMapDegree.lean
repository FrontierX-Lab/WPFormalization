import Papers.WP.Proof.AlgebraicGeometry.ActualNodalFiniteMapFlat

/-! The actual finite flat projection of an original nodal curve has the
same positive degree at every point and after arbitrary base change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}}

/-- The scheme-theoretic rank of an actual nonempty finite flat source of
the projective line is a single positive degree, preserved by all base changes. -/
theorem exists_actualFiniteFlatProjectiveLine_positiveDegree
    (f : X ⟶ projectiveLine K) [IsFinite f] [Flat f] [Nonempty X] :
    ∃ d : ℕ, 0 < d ∧ (∀ x : projectiveLine K, f.finrank x = d) ∧
      ∀ (Y : Scheme.{0}) (b : Y ⟶ projectiveLine K) (y : Y),
        (pullback.snd f b).finrank y = d := by
  let : IsProper (lineStructureMorphism K) :=
    WP.Geometry.ProjectiveLineRigidity.lineStructure_proper K
  let : IsLocallyNoetherian (projectiveLine K) :=
    LocallyOfFiniteType.isLocallyNoetherian (lineStructureMorphism K)
  let : IsIntegral (projectiveLine K) :=
    WP.Geometry.ProjectiveLineGeometry.projectiveLine_integral K
  have hLoc : IsLocallyConstant f.finrank := f.isLocallyConstant_finrank
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  let d := f.finrank (f x)
  have hd : 0 < d := f.one_le_finrank_map x
  have hconst (y : projectiveLine K) : f.finrank y = d :=
    hLoc.apply_eq_of_preconnectedSpace y (f x)
  refine ⟨d, hd, hconst, fun Y b y => ?_⟩
  exact (f.finrank_pullback_snd b y).trans (hconst (b y))

/-- The finite flat projection of the original entire reduced nodal
prestable fibre carries its actual positive common degree. -/
theorem exists_actualNodalCurve_finiteFlatProjectiveLineMap_positiveDegree
    [IsAlgClosed K] [IsReduced X] {genus : ℕ}
    (q : X ⟶ Spec (CommRingCat.of K)) (F : PrestableFieldFibre q genus) :
    ∃ f : X ⟶ projectiveLine K, f ≫ lineStructureMorphism K = q ∧ IsFinite f ∧ Flat f ∧
      ∃ d : ℕ, 0 < d ∧ (∀ y : projectiveLine K, f.finrank y = d) ∧
        ∀ (Y : Scheme.{0}) (b : Y ⟶ projectiveLine K) (y : Y),
          (pullback.snd f b).finrank y = d := by
  have hN : Nonempty X := by
    by_contra h
    let : IsEmpty X := not_nonempty_iff.mp h
    have hzero := topologicalKrullDim_zero_of_discreteTopology ↥X
    rw [F.dimension] at hzero
    norm_num at hzero
  obtain ⟨f, hf, hFinite, hFlat⟩ := exists_actualNodalCurve_finiteFlatProjectiveLineMap q F
  let : IsFinite f := hFinite
  let : Flat f := hFlat
  exact ⟨f, hf, hFinite, hFlat, exists_actualFiniteFlatProjectiveLine_positiveDegree f⟩

end WP.AlgebraicGeometry.MarkedCurves
