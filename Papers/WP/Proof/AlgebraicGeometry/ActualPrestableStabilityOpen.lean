import Papers.WP.Proof.AlgebraicGeometry.ActualPrestableAffineStabilityOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualPointedPrestableRepresentedStabilityOpen

/-! The geometric stability locus commutes with arbitrary changes of base
and is open on locally Noetherian complex schemes in the stable range. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry.MarkedCurves.PrestableLog

variable {S T : Scheme.{0}} {g n : ℕ} (F : PointedPrestableFamily S g n)

local notation "St" => actualPointedPrestableGeometricStabilitySet

theorem stable_iff (b : T ⟶ S) :
    HasFiniteGeometricAutomorphisms (cartesianPrestableFamily F b) ↔ Set.range b ⊆ St F := by
  refine ⟨?_, actualPointedPrestable_stableBaseChange_of_range_subset F b⟩
  intro h t ht K _ _ y hy
  exact finite_image F b h y (hy.symm ▸ ht)

theorem stability_change (b : T ⟶ S) :
    St (cartesianPrestableFamily F b) = b ⁻¹' St F := by
  ext t
  constructor
  · intro ht
    let L := AlgebraicClosure (T.residueField t)
    let j := Spec.algebraMap (T.residueField t) L ≫ T.fromSpecResidueField t
    have hj (x) : j x = t := T.fromSpecResidueField_apply t _
    have h : HasFiniteGeometricAutomorphisms (cartesianPrestableFamily F (j ≫ b)) := by
      intro K _ _ y
      apply (actualFibreFinite_cartesian_iff F (j ≫ b) y).mpr
      rw [← Category.assoc]
      exact (actualFibreFinite_cartesian_iff F b (y ≫ j)).mp (ht K (y ≫ j) (hj _))
    exact (stable_iff F _).mp h ⟨IsLocalRing.closedPoint L, congrArg b (hj _)⟩
  · intro ht K _ _ y hy
    exact (actualFibreFinite_cartesian_iff F b y).mpr (ht K (y ≫ b) (congrArg b hy))

theorem stability_open [IsLocallyNoetherian S] (q : S ⟶ Spec (CommRingCat.of ℂ))
    (hr : 2 < 2 * g + n) : IsOpen (St F) := by
  refine isOpen_iff_forall_mem_open.mpr ?_
  intro s hs
  obtain ⟨i, x, rfl⟩ := S.affineOpenCover.openCover.exists_eq s
  let R := S.affineOpenCover.X i
  let u := S.affineOpenCover.f i
  let _ : IsNoetherianRing R :=
    isLocallyNoetherian_Spec.mp (isLocallyNoetherian_of_isOpenImmersion u)
  let _ : Algebra ℂ R := (Spec.preimage (u ≫ q)).hom.toAlgebra
  have ho : IsOpen (u ⁻¹' St F) := by
    rw [← stability_change]
    exact affine_open (R := R) (cartesianPrestableFamily F u) hr
  exact ⟨_, Set.image_preimage_subset u _, u.isOpenEmbedding.isOpenMap _ ho, x, hs, rfl⟩

end WP.AlgebraicGeometry.MarkedCurves.PrestableLog
