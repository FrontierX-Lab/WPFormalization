import Papers.WP.Proof.AlgebraicGeometry.ActualClutchResidualField

/-! Surviving marks ensure a nontrivial residual fibre even in genus zero. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Detach

open TopologicalSpace WP.Geometry WP.Geometry.ComponentStability
open WP.Geometry.NodeIntersection WP.Geometry.NodeBranchFinite

local notation:max "pt " R:max => Spec (CommRingCat.of R)


open SepTree.Cutting

variable {S X : Scheme.{0}} {g n : ℕ}
    (s : S ⟶ pt ℂ) (E : StableMarkedCurveFamily S 1 1)
    (D : StableMarkedCurveFamily S (g + 1) n)
    {p : X ⟶ S} {a : S ⟶ X} {i : X ⟶ D.prestable.curve}
    {j : E.prestable.curve ⟶ D.prestable.curve}
    [IsClosedImmersion i] [IsClosedImmersion j]

theorem proper_tail (hg : 2 < 2 * g + (n + 1))
    (ha : a ≫ p = 𝟙 _) (hi : i ≫ D.prestable.projection = p)
    (hj : j ≫ D.prestable.projection = E.prestable.projection)
    (h : IsPullback a (E.prestable.marks 0) i j)
    (hc : Set.range i ∪ Set.range j = Set.univ)
    (b : Fin n → (S ⟶ X)) (hb : ∀ t, b t ≫ i = D.prestable.marks t)
    (K : Type) [Field K] (y : pt K ⟶ S) :
    ¬ Surjective (fibreMap y j hj) := by
  intro hu
  let _ : IsReduced (pullback D.prestable.projection y) :=
    actualPointedPrestableGeometricFibre_isReduced D.prestable y
  obtain ⟨_,_,hs,_⟩ := cover ha (E.prestable.section_eq 0) hi hj h hc y
  let _ : IsIso (fibreMap y j hj) := isIso_of_isClosedImmersion_of_surjective _
  have e := (prestableFieldFibre_of_iso (D.prestable.geometricFibres K y)
    (asIso (fibreMap y j hj)) (fibreMap_snd y j hj)).genus.symm.trans
      (E.prestable.geometricFibres K y).genus
  let _ : IsIso (sec y ha) := hs.isIso_fst_of_isIso inferInstance
  have hsub : Subsingleton ↥(pullback p y) :=
    (sec y ha).homeomorph.symm.injective.subsingleton
  let o := IsLocalRing.closedPoint K
  have hmem (t : Fin n) : fibreMarks D.prestable y t o ∈ Set.range (fibreMap y i hi) := by
    apply fibreMap_mem_range
    rw [← Scheme.Hom.comp_apply,first_projection,← hb,Scheme.Hom.comp_apply,
      Scheme.Hom.comp_apply]
    exact Set.mem_range_self _
  let u : Fin n := ⟨0,by omega⟩
  let v : Fin n := ⟨1,by omega⟩
  obtain ⟨x,hx⟩ := hmem u
  obtain ⟨z,hz⟩ := hmem v
  have he : fibreMarks D.prestable y u o = fibreMarks D.prestable y v o :=
    hx.symm.trans ((congrArg _ (Subsingleton.elim x z)).trans hz)
  exact Set.disjoint_left.mp ((cartesianStableFamily D y).prestable.disjoint
    (show u ≠ v from fun h' => Nat.zero_ne_one (congrArg Fin.val h')))
    (Set.mem_range_self o) ⟨o,he.symm⟩

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Detach
