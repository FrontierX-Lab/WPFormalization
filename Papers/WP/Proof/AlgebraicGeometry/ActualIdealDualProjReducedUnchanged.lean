import Papers.WP.Proof.AlgebraicGeometry.ActualIdealRankOneNeighbourhood
import Papers.WP.Proof.AlgebraicGeometry.ActualGeometricallyReducedComposition
import Papers.WP.Proof.AlgebraicGeometry.ActualIdealDualProjRegularFlatAt

/-! Geometrically reduced charts where the actual expansion has unchanged affine geometry. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y : Scheme.{0}} [IsLocallyNoetherian X] [IsAffineHom (pullback.diagonal (terminal.from X))]
  (I : X.IdealSheafData)

private abbrev c := actualIdealDualRelativeProj_toBase I

/-- The contraction restricted to an actual affine marking line is an
isomorphism of its actual Cartesian chart. -/
theorem actualIdealDualRelativeProj_rankOneChart_isIso (U : X.affineOpens)
    (e : I.ideal U ≃ₗ[Γ(X, U.val)] Γ(X, U.val)) :
    IsIso (pullback.snd (c I) U.property.fromSpec) := by
  let R := Γ(X, U.val)
  let d : Module.Dual R (I.ideal U) ≃ₗ[R] R :=
    (LinearEquiv.congrLeft R R e).trans (LinearMap.ringLmapEquivSelf R R R)
  have hProj : IsIso (actualAffineIdealDualProj_toBase I U) :=
    intrinsicSymmetricProj_toBase_isIso_of_rankOne d
  have hCart := actualIdealDualRelativeProj_chart_isPullback I U
  have hComp : IsIso (hCart.isoPullback.hom ≫ pullback.snd (c I) U.property.fromSpec) := by
    rw [hCart.isoPullback_hom_snd]
    exact hProj
  exact IsIso.of_isIso_comp_left hCart.isoPullback.hom _

variable (f : X ⟶ Y) [LocallyOfFiniteType f] [GeometricallyReduced f]

/-- Over an actual unchanged affine chart, geometric reducedness of the
original family carries to the actual flat expanded source chart. -/
theorem actualIdealDualRelativeProj_unchangedReducedChartAt
    (U : X.affineOpens) (x : actualIdealDualRelativeProj I) (hx : c I x ∈ U.val)
    (hIso : IsIso (pullback.snd (c I) U.property.fromSpec)) :
    ∃ (Q : Scheme.{0}) (j : Q ⟶ actualIdealDualRelativeProj I) (q : Q),
      j q = x ∧ Flat j ∧ GeometricallyReduced (j ≫ c I ≫ f) := by
  let a := U.property.fromSpec
  let k := pullback.snd (c I) a
  let j := pullback.fst (c I) a
  let z := U.property.isoSpec.hom ⟨c I x, hx⟩
  let : IsIso k := hIso
  have hz : a z = c I x := by
    change U.property.fromSpec (U.property.isoSpec.hom ⟨c I x, hx⟩) = _
    rw [← Scheme.Hom.comp_apply, U.property.isoSpec_hom_fromSpec]
    rfl
  obtain ⟨q, hq, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := c I) (g := a) x z hz.symm
  let : IsOpenImmersion (k ≫ a) := inferInstance
  let : GeometricallyReduced (k ≫ a) := actualEtale_geometricallyReduced (k ≫ a)
  have hReduced : GeometricallyReduced ((k ≫ a) ≫ f) := actualGeometricallyReduced_comp_of_flat_left _ _
  refine ⟨pullback (c I) a, j, q, hq, inferInstance, ?_⟩
  change GeometricallyReduced (pullback.fst (c I) a ≫ c I ≫ f)
  rw [← Category.assoc, pullback.condition]
  exact hReduced

/-- The same original expanded family is geometrically reduced locally
away from the original marking support. -/
theorem actualIdealDualRelativeProj_offSupportReducedChartAt
    (x : actualIdealDualRelativeProj I) (h : c I x ∉ (I.support : Set X)) :
    ∃ (Q : Scheme.{0}) (j : Q ⟶ actualIdealDualRelativeProj I) (q : Q),
      j q = x ∧ Flat j ∧ GeometricallyReduced (j ≫ c I ≫ f) := by
  let O : X.Opens := ⟨(I.support : Set X)ᶜ, I.support.isClosed.isOpen_compl⟩
  obtain ⟨V, hV, hx, hSub⟩ := exists_isAffineOpen_mem_and_subset (U := O) h
  let U : X.affineOpens := ⟨V, hV⟩
  have hDisj : Disjoint (I.support : Set X) (U.val : Set X) :=
    Set.disjoint_left.mpr fun _ hLeft hRight => hSub hRight hLeft
  exact actualIdealDualRelativeProj_unchangedReducedChartAt I f U x hx
    (actualIdealDualRelativeProj_offSupportChart_isIso I U hDisj)

end WP.AlgebraicGeometry.MarkedCurves
