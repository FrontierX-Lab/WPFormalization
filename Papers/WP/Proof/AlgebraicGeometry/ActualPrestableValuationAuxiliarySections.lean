import Papers.WP.Proof.AlgebraicGeometry.ActualStablePoleTupleLift
import Papers.WP.Proof.AlgebraicGeometry.ActualIntegralCoverResidue
import Papers.WP.Proof.AlgebraicGeometry.ActualPrestableValuationSmoothPoint
import Papers.WP.Proof.AlgebraicGeometry.ActualPrestableThreeAuxiliaryMarks

/-! Choose the auxiliary sections on the original curve over the valuation ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.PrestableLog.Auxiliary

open IsLocalRing
local notation:max "pt " R:max => Spec (CommRingCat.of R)
variable {V : Type} [CommRing V] [IsDomain V] [ValuationRing V]
variable (K : Type) [Field K] [Algebra V K] [IsFractionRing V K] [IsAlgClosed K]
local notation "k" => ResidueField V
local notation "b" => Spec.algebraMap V (ResidueField V)

open TopologicalSpace
variable {g n : ℕ} (F : PointedPrestableFamily (pt V) g n)

local notation "Y" => pullback F.projection (b)
local notation "j" => pullback.fst F.projection (b)
local notation "r" => pullback.snd F.projection (b)

theorem finite_bad :
    let _ := F.lfp
    ((j ⁻¹ᵁ F.projection.smoothLocus : Set ↥(Y))ᶜ).Finite := by
  let S := pt V
  let y := b (closedPoint k)
  let f := S.descResidueField (Scheme.stalkClosedPointTo (b))
  let _ : Algebra (S.residueField y) (k) := f.hom.toAlgebra
  have he : Spec.map (CommRingCat.ofHom (algebraMap (S.residueField y) (k))) ≫
      S.fromSpecResidueField y = b := (Scheme.SpecToEquivOfField (k) S).left_inv (b)
  have hh := actualPrestableGeometricFibre_outsideRelativeSmooth_finite F y (k)
  dsimp only at hh
  rwa [he] at hh

include K in
theorem lift_point (z : pt (ResidueField V) ⟶ (Y)) (hz : z ≫ r = 𝟙 _)
    (hs : let _ := F.lfp
          j (z (closedPoint k)) ∈ F.projection.smoothLocus) :
    ∃ s : pt V ⟶ F.curve, s ≫ F.projection = 𝟙 _ ∧
      s (closedPoint V) = j (z (closedPoint k)) := by
  let _ := F.lfp
  let U := F.projection.smoothLocus
  let _ : Smooth (U.ι ≫ F.projection) := smoothLocus_openRestriction_smooth _
  let t := z ≫ j
  have ht : Set.range t ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x,rfl⟩
    rw [Subsingleton.elim x (closedPoint k)]
    exact hs
  let w := IsOpenImmersion.lift U.ι t ht
  have hw : w ≫ U.ι = t := IsOpenImmersion.lift_fac _ _ _
  have hq : w ≫ U.ι ≫ F.projection = b := by
    rw [← Category.assoc,hw,show t = z ≫ j from rfl,Category.assoc,pullback.condition,
      ← Category.assoc,hz,Category.id_comp]
  obtain ⟨s, h, h'⟩ := smooth_lift K _ _ hq
  exact ⟨s ≫ U.ι, by rw [Category.assoc,h],
    by rw [Scheme.Hom.comp_apply,h',← Scheme.Hom.comp_apply,hw]; rfl⟩

variable [Algebra ℂ V]
include K in
theorem choose :
    let _ := F.lfp
    ∃ (m : ℕ) (z : Fin m → (pt (ResidueField V) ⟶ (Y))) (s : Fin m → (pt V ⟶ F.curve)),
      (∀ i, s i ≫ F.projection = 𝟙 _) ∧
      (∀ i, s i (closedPoint V) = j (z i (closedPoint k))) ∧
      (∀ i, s i (closedPoint V) ∈ F.projection.smoothLocus) ∧
      Function.Injective (fun i => s i (closedPoint V)) ∧
      ∀ C ∈ irreducibleComponents ↥(Y), ∃ a : Fin 3 ↪ Fin m,
        ∀ i, z (a i) (closedPoint k) ∈ C := by
  let _ := F.lfp
  let _ : IsClosedImmersion (b) := IsClosedImmersion.spec_of_surjective _ residue_surjective
  let _ : IsAlgClosed (k) := IntegralCover.closed_image K (residue V) residue_surjective
  let _ : IsReduced (Y) := actualPointedPrestableGeometricFibre_isReduced F (b)
  let _ : CharZero (k) := actualPointedPrestableGeometricFibre_charZero (b)
    (Spec.algebraMap ℂ V ≫ Spec.algebraMap ℚ ℂ)
  obtain ⟨m,z,hz,hi,hs,hC⟩ := three_marks (r) (F.geometricFibres _ (b)) _ (finite_bad F)
  choose s h h' using fun i => lift_point K F (z i) (hz i) (not_not.mp (hs i))
  refine ⟨m,z,s,h,h',fun i => ?_,?_,hC⟩
  · rw [h']
    exact not_not.mp (hs i)
  · intro x y hxy
    apply hi
    apply (j).isClosedEmbedding.injective
    rw [← h',← h']
    exact hxy

end WP.AlgebraicGeometry.MarkedCurves.PrestableLog.Auxiliary
