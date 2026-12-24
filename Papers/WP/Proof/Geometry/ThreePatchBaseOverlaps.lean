import Papers.WP.Proof.Geometry.ThreePatchBaseTriangles

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped WP.Geometry.NonzeroProjectiveLine WP.Geometry.ThreePatchBase
namespace WP.Geometry.ThreePatchBase
open ProjectiveNodeComponents ProjectiveLineSpecialPoints
variable (K : Type) [Field K]

/-- Inversion extends to the literal common localization, since both T and T−1 are units. -/
def inversionRing : SmoothBaseP1.BaseRing K →+* SmoothBaseP1.BaseRing K :=
  IsLocalization.Away.lift (X * (X - 1) : Polynomial K)
    (g := SmoothParameterChanges.specialization K 1) (by
      rw [map_mul, map_sub, map_one, SmoothParameterChanges.specialization_X]
      exact (SmoothParameterChanges.parameterValue_isUnit K 1).mul
        (SmoothParameterChanges.parameterValue_sub_one_isUnit K 1))

theorem inversionRing_comp : (inversionRing K).comp (SmoothBaseP1.parameterMap K) =
    SmoothParameterChanges.specialization K 1 := IsLocalization.Away.lift_comp _ _

theorem inversionRing_parameter : inversionRing K (SmoothBaseP1.parameter K) =
    ↑(SmoothBaseP1.parameterUnit K)⁻¹ :=
  (RingHom.congr_fun (inversionRing_comp K) X).trans
    (SmoothParameterChanges.specialization_X K 1)

theorem inversionRing_inverse : inversionRing K (↑(SmoothBaseP1.parameterUnit K)⁻¹) =
    SmoothBaseP1.parameter K := by
  have hu : Units.map (inversionRing K).toMonoidHom (SmoothBaseP1.parameterUnit K) =
      (SmoothBaseP1.parameterUnit K)⁻¹ := by
    apply Units.ext
    change inversionRing K (↑(SmoothBaseP1.parameterUnit K)) = _
    rw [SmoothBaseP1.parameterUnit_val]
    exact inversionRing_parameter K
  have hi := congrArg (fun u : (SmoothBaseP1.BaseRing K)ˣ => (u⁻¹).val) hu
  have hv : (↑(SmoothBaseP1.parameterUnit K) : SmoothBaseP1.BaseRing K) =
      SmoothBaseP1.parameter K := SmoothBaseP1.parameterUnit_val K
  change inversionRing K (↑(SmoothBaseP1.parameterUnit K)⁻¹) =
    ↑((SmoothBaseP1.parameterUnit K)⁻¹)⁻¹ at hi
  rw [inv_inv] at hi
  exact hi.trans hv

/-- The base inversion is an actual involution of the common coordinate ring. -/
theorem inversionRing_twice (b : SmoothBaseP1.BaseRing K) :
    inversionRing K (inversionRing K b) = b := by
  have h : (inversionRing K).comp (inversionRing K) = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (X * (X - 1) : Polynomial K))
    apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro c
      change inversionRing K (inversionRing K (SmoothBaseP1.parameterMap K (C c))) =
        SmoothBaseP1.parameterMap K (C c)
      have hc : inversionRing K (SmoothBaseP1.parameterMap K (C c)) =
          SmoothBaseP1.parameterMap K (C c) := by
        exact (RingHom.congr_fun (inversionRing_comp K) (C c)).trans
          (SmoothParameterChanges.specialization_C K 1 c)
      rw [hc, hc]
    · change inversionRing K (inversionRing K (SmoothBaseP1.parameter K)) =
        SmoothBaseP1.parameter K
      rw [inversionRing_parameter, inversionRing_inverse]
  exact RingHom.congr_fun h b

def inversionSpecIso : Common K ≅ Common K where
  hom := Spec.map (CommRingCat.ofHom (inversionRing K))
  inv := Spec.map (CommRingCat.ofHom (inversionRing K))
  hom_inv_id := by
    rw [← Spec.map_comp]
    have h : (inversionRing K).comp (inversionRing K) = RingHom.id _ :=
      RingHom.ext (inversionRing_twice K)
    change Spec.map (CommRingCat.ofHom ((inversionRing K).comp (inversionRing K))) = _
    rw [h]
    exact Spec.map_id _
  inv_hom_id := by
    rw [← Spec.map_comp]
    have h : (inversionRing K).comp (inversionRing K) = RingHom.id _ :=
      RingHom.ext (inversionRing_twice K)
    change Spec.map (CommRingCat.ofHom ((inversionRing K).comp (inversionRing K))) = _
    rw [h]
    exact Spec.map_id _

theorem specialization_one_factor :
    Spec.map (CommRingCat.ofHom (SmoothParameterChanges.specialization K 1)) =
      (inversionSpecIso K).hom ≫
        Spec.map (CommRingCat.ofHom (SmoothBaseP1.parameterMap K)) := by
  change Spec.map (CommRingCat.ofHom (SmoothParameterChanges.specialization K 1)) =
    Spec.map (CommRingCat.ofHom (inversionRing K)) ≫
      Spec.map (CommRingCat.ofHom (SmoothBaseP1.parameterMap K))
  rw [← Spec.map_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (inversionRing_comp K).symm

scoped instance specialization_one_open : IsOpenImmersion
    (Spec.map (CommRingCat.ofHom (SmoothParameterChanges.specialization K 1))) := by
  rw [specialization_one_factor]
  infer_instance
open scoped WP.Geometry.ThreePatchBase

theorem specialization_one_range :
    (Spec.map (CommRingCat.ofHom (SmoothParameterChanges.specialization K 1))).opensRange =
      SmoothBaseP1.smoothOpen K := by
  simp only [specialization_one_factor, Scheme.Hom.opensRange_comp_of_isIso, commonToAffine_range]

/-- Image of an intersection with a preimage, for actual scheme open immersions. -/
theorem image_inf_preimage {X Y : Scheme} (f : X ⟶ Y) [IsOpenImmersion f]
    (U : X.Opens) (V : Y.Opens) :
    f ''ᵁ (U ⊓ f ⁻¹ᵁ V) = (f ''ᵁ U) ⊓ V := by
  apply TopologicalSpace.Opens.ext
  exact Set.image_inter_preimage f U V

theorem openPatch_zero_range : (openPatch K 0).opensRange =
    NonzeroProjectiveLine.linePolynomialChart K false ''ᵁ
      ProjectiveMarkedSmoothing.baseOpen K := by
  change (ProjectiveMarkedSmoothing.baseEmbedding K ≫
    NonzeroProjectiveLine.linePolynomialChart K false).opensRange = _
  rw [Scheme.Hom.opensRange_comp]
  change _ ''ᵁ (ProjectiveMarkedSmoothing.baseOpen K).ι.opensRange = _
  rw [Scheme.Opens.opensRange_ι]

theorem openPatch_one_range : (openPatch K 1).opensRange =
    NonzeroProjectiveLine.linePolynomialChart K true ''ᵁ
      ProjectiveMarkedSmoothing.baseOpen K := by
  change (ProjectiveMarkedSmoothing.baseEmbedding K ≫
    NonzeroProjectiveLine.linePolynomialChart K true).opensRange = _
  rw [Scheme.Hom.opensRange_comp]
  change _ ''ᵁ (ProjectiveMarkedSmoothing.baseOpen K).ι.opensRange = _
  rw [Scheme.Opens.opensRange_ι]

theorem zero_le_primary : (openPatch K 0).opensRange ≤ lineZChart K := by
  rw [openPatch_zero_range, ← primary_range]
  exact Scheme.Hom.image_le_opensRange _ _

theorem one_le_infinity : (openPatch K 1).opensRange ≤ infinityOpen K := by
  rw [openPatch_one_range, ← NonzeroProjectiveLine.linePolynomialChart_infinity_range]
  exact Scheme.Hom.image_le_opensRange _ _

/-- The common scheme is precisely the first patch intersected with the infinity chart. -/
theorem common_range_primary : (commonToLine K).opensRange =
    (openPatch K 0).opensRange ⊓ infinityOpen K := by
  change (Spec.map (CommRingCat.ofHom (SmoothBaseP1.parameterMap K)) ≫
    NonzeroProjectiveLine.linePolynomialChart K false).opensRange = _
  rw [Scheme.Hom.opensRange_comp, commonToAffine_range, openPatch_zero_range]
  change NonzeroProjectiveLine.linePolynomialChart K false ''ᵁ
    PrimeSpectrum.basicOpen (X * (X - 1) : Polynomial K) = _
  rw [PrimeSpectrum.basicOpen_mul, inf_comm]
  have hp : NonzeroProjectiveLine.linePolynomialChart K false ⁻¹ᵁ infinityOpen K =
      PrimeSpectrum.basicOpen (X : Polynomial K) := lineChart_preimage_infinityOpen K
  rw [← hp]
  exact image_inf_preimage _ _ _

/-- The SAME common scheme is the second patch intersected with the primary chart. -/
theorem common_range_infinity : (commonToLine K).opensRange =
    (openPatch K 1).opensRange ⊓ lineZChart K := by
  simp only [← inversion_triangle, Scheme.Hom.opensRange_comp, specialization_one_range]
  rw [openPatch_one_range]
  change NonzeroProjectiveLine.linePolynomialChart K true ''ᵁ
    PrimeSpectrum.basicOpen (X * (X - 1) : Polynomial K) = _
  rw [PrimeSpectrum.basicOpen_mul, inf_comm]
  have hp : NonzeroProjectiveLine.linePolynomialChart K true ⁻¹ᵁ lineZChart K =
      PrimeSpectrum.basicOpen (X : Polynomial K) := infinityChart_preimage_z K
  rw [← hp]
  exact image_inf_preimage _ _ _

theorem common_le_patch (i : Fin 3) :
    (commonToLine K).opensRange ≤ (openPatch K i).opensRange := by
  have h : (commonToLine K).opensRange = (openPatch K i) ''ᵁ
      (SmoothParameterChanges.toMarkedBase K i).opensRange := by
    simp only [← Scheme.Hom.opensRange_comp, common_triangle]
  rw [h]
  exact Scheme.Hom.image_le_opensRange _ _

theorem common_range_pair02 : (commonToLine K).opensRange =
    (openPatch K 0).opensRange ⊓ (openPatch K 2).opensRange := by
  rw [common_range_primary, third_range, ← inf_assoc,
    inf_eq_left.mpr (zero_le_primary K)]

theorem common_range_pair12 : (commonToLine K).opensRange =
    (openPatch K 1).opensRange ⊓ (openPatch K 2).opensRange := by
  rw [common_range_infinity, third_range, inf_comm (lineZChart K), ← inf_assoc,
    inf_eq_left.mpr (one_le_infinity K)]

theorem common_range_pair01 : (commonToLine K).opensRange =
    (openPatch K 0).opensRange ⊓ (openPatch K 1).opensRange := by
  apply le_antisymm (le_inf (common_le_patch K 0) (common_le_patch K 1))
  intro x hx
  rw [common_range_pair02]
  refine ⟨hx.1, ?_⟩
  rw [third_range]
  exact ⟨zero_le_primary K hx.1, one_le_infinity K hx.2⟩

/-- Every distinct pairwise intersection is exactly the SAME actual common open scheme. -/
theorem common_range_pair (i j : Fin 3) (hij : i ≠ j) :
    (commonToLine K).opensRange = (openPatch K i).opensRange ⊓ (openPatch K j).opensRange := by
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact common_range_pair01 K
  · exact common_range_pair02 K
  · rw [inf_comm]; exact common_range_pair01 K
  · exact (hij rfl).elim
  · exact common_range_pair12 K
  · rw [inf_comm]; exact common_range_pair02 K
  · rw [inf_comm]; exact common_range_pair12 K
  · exact (hij rfl).elim

/-- Categorical pairwise pullbacks, with precisely the original three localization maps ρᵢ. -/
theorem overlap_isPullback (i j : Fin 3) (hij : i ≠ j) :
    IsPullback (SmoothParameterChanges.toMarkedBase K i)
      (SmoothParameterChanges.toMarkedBase K j) (openPatch K i) (openPatch K j) := by
  apply IsOpenImmersion.isPullback
  · rw [common_triangle, common_triangle]
  · apply (openPatch K j).image_injective
    change openPatch K j ''ᵁ (openPatch K j ⁻¹ᵁ (openPatch K i).opensRange) =
      openPatch K j ''ᵁ (SmoothParameterChanges.toMarkedBase K j).opensRange
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf]
    have hr : openPatch K j ''ᵁ (SmoothParameterChanges.toMarkedBase K j).opensRange =
        (commonToLine K).opensRange := by
      simp only [← Scheme.Hom.opensRange_comp, common_triangle]
    rw [hr]
    exact (common_range_pair K j i hij.symm).symm

/-- Canonical categorical identification, retaining the literal original two ρ maps. -/
def overlapIso (i j : Fin 3) (hij : i ≠ j) :
    Common K ≅ pullback (openPatch K i) (openPatch K j) :=
  (overlap_isPullback K i j hij).isoPullback

@[reassoc] theorem overlapIso_fst (i j : Fin 3) (hij : i ≠ j) :
    (overlapIso K i j hij).hom ≫ pullback.fst _ _ =
      SmoothParameterChanges.toMarkedBase K i :=
  (overlap_isPullback K i j hij).isoPullback_hom_fst

@[reassoc] theorem overlapIso_snd (i j : Fin 3) (hij : i ≠ j) :
    (overlapIso K i j hij).hom ≫ pullback.snd _ _ =
      SmoothParameterChanges.toMarkedBase K j :=
  (overlap_isPullback K i j hij).isoPullback_hom_snd

/-- The entire pairwise categorical intersection maps to the same original base P¹. -/
theorem overlapIso_triangle (i j : Fin 3) (hij : i ≠ j) :
    (overlapIso K i j hij).hom ≫ pullback.fst _ _ ≫ openPatch K i =
      commonToLine K := by
  rw [overlapIso_fst_assoc, common_triangle]

theorem common_range_triple : (commonToLine K).opensRange =
    (openPatch K 0).opensRange ⊓ (openPatch K 1).opensRange ⊓
      (openPatch K 2).opensRange := by
  rw [← common_range_pair01]
  exact (inf_eq_left.mpr (common_le_patch K 2)).symm

/-- A genuine iterated categorical triple intersection. The map into the pairwise
pullback is its canonical identification, and the other map is the original ρₖ. -/
theorem triple_isPullback (i j : Fin 3) (hij : i ≠ j) (k : Fin 3) :
    IsPullback (overlapIso K i j hij).hom (SmoothParameterChanges.toMarkedBase K k)
      (pullback.fst (openPatch K i) (openPatch K j) ≫ openPatch K i)
      (openPatch K k) := by
  apply IsPullback.of_horiz_isIso_mono
  exact ⟨by rw [overlapIso_triangle, common_triangle]⟩

/-- The SAME common localization is isomorphic to the actual iterated pullback. -/
def tripleIso (i j : Fin 3) (hij : i ≠ j) (k : Fin 3) :
    Common K ≅ pullback
      (pullback.fst (openPatch K i) (openPatch K j) ≫ openPatch K i)
      (openPatch K k) :=
  (triple_isPullback K i j hij k).isoPullback

@[reassoc] theorem tripleIso_fst (i j : Fin 3) (hij : i ≠ j) (k : Fin 3) :
    (tripleIso K i j hij k).hom ≫ pullback.fst _ _ =
      (overlapIso K i j hij).hom :=
  (triple_isPullback K i j hij k).isoPullback_hom_fst

@[reassoc] theorem tripleIso_snd (i j : Fin 3) (hij : i ≠ j) (k : Fin 3) :
    (tripleIso K i j hij k).hom ≫ pullback.snd _ _ =
      SmoothParameterChanges.toMarkedBase K k :=
  (triple_isPullback K i j hij k).isoPullback_hom_snd

/-- Whole-scheme triangle from the iterated categorical pullback to the fixed P¹. -/
theorem tripleIso_triangle (i j : Fin 3) (hij : i ≠ j) (k : Fin 3) :
    (tripleIso K i j hij k).hom ≫ pullback.fst _ _ ≫
      pullback.fst (openPatch K i) (openPatch K j) ≫ openPatch K i =
        commonToLine K := by
  rw [tripleIso_fst_assoc, overlapIso_triangle]

/-- The pairwise Cartesian result in the literal Spec K[T,(T−1)⁻¹] presentation. -/
theorem affine_overlap_isPullback (i j : Fin 3) (hij : i ≠ j) :
    IsPullback (Spec.map (CommRingCat.ofHom (SmoothParameterChanges.markedRingMap K i)))
      (Spec.map (CommRingCat.ofHom (SmoothParameterChanges.markedRingMap K j)))
      (patch K i) (patch K j) := by
  apply (overlap_isPullback K i j hij).of_iso (Iso.refl _)
    (OriginalMarkedCartier.markedBaseIso K) (OriginalMarkedCartier.markedBaseIso K)
    (Iso.refl _)
  · simp only [SmoothParameterChanges.toMarkedBase, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, Iso.refl_hom, Category.id_comp]
  · simp only [SmoothParameterChanges.toMarkedBase, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, Iso.refl_hom, Category.id_comp]
  · simp only [patch, Iso.refl_hom, Category.comp_id, Iso.hom_inv_id_assoc]
  · simp only [patch, Iso.refl_hom, Category.comp_id, Iso.hom_inv_id_assoc]

def affine_overlapIso (i j : Fin 3) (hij : i ≠ j) :
    Common K ≅ pullback (patch K i) (patch K j) :=
  (affine_overlap_isPullback K i j hij).isoPullback

@[reassoc] theorem affine_overlapIso_fst (i j : Fin 3) (hij : i ≠ j) :
    (affine_overlapIso K i j hij).hom ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (SmoothParameterChanges.markedRingMap K i)) :=
  (affine_overlap_isPullback K i j hij).isoPullback_hom_fst

@[reassoc] theorem affine_overlapIso_snd (i j : Fin 3) (hij : i ≠ j) :
    (affine_overlapIso K i j hij).hom ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (SmoothParameterChanges.markedRingMap K j)) :=
  (affine_overlap_isPullback K i j hij).isoPullback_hom_snd

theorem affine_overlapIso_triangle (i j : Fin 3) (hij : i ≠ j) :
    (affine_overlapIso K i j hij).hom ≫ pullback.fst _ _ ≫ patch K i =
      commonToLine K := by
  rw [affine_overlapIso_fst_assoc, affine_common_triangle]

/-- Iterated categorical triple intersection in the literal affine presentation. -/
theorem affine_triple_isPullback (i j : Fin 3) (hij : i ≠ j) (k : Fin 3) :
    IsPullback (affine_overlapIso K i j hij).hom
      (Spec.map (CommRingCat.ofHom (SmoothParameterChanges.markedRingMap K k)))
      (pullback.fst (patch K i) (patch K j) ≫ patch K i) (patch K k) := by
  apply IsPullback.of_horiz_isIso_mono
  exact ⟨by rw [affine_overlapIso_triangle, affine_common_triangle]⟩

def affine_tripleIso (i j : Fin 3) (hij : i ≠ j) (k : Fin 3) :
    Common K ≅ pullback (pullback.fst (patch K i) (patch K j) ≫ patch K i)
      (patch K k) :=
  (affine_triple_isPullback K i j hij k).isoPullback

@[reassoc] theorem affine_tripleIso_fst (i j : Fin 3) (hij : i ≠ j) (k : Fin 3) :
    (affine_tripleIso K i j hij k).hom ≫ pullback.fst _ _ =
      (affine_overlapIso K i j hij).hom :=
  (affine_triple_isPullback K i j hij k).isoPullback_hom_fst

@[reassoc] theorem affine_tripleIso_snd (i j : Fin 3) (hij : i ≠ j) (k : Fin 3) :
    (affine_tripleIso K i j hij k).hom ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (SmoothParameterChanges.markedRingMap K k)) :=
  (affine_triple_isPullback K i j hij k).isoPullback_hom_snd

theorem affine_tripleIso_triangle (i j : Fin 3) (hij : i ≠ j) (k : Fin 3) :
    (affine_tripleIso K i j hij k).hom ≫ pullback.fst _ _ ≫
      pullback.fst (patch K i) (patch K j) ≫ patch K i = commonToLine K := by
  rw [affine_tripleIso_fst_assoc, affine_overlapIso_triangle]

end WP.Geometry.ThreePatchBase
