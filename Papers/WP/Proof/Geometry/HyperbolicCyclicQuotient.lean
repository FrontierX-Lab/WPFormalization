import Papers.WP.Proof.Geometry.HyperbolicCyclicCoordinates

noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Set

namespace WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates

variable (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|)

/-- The actual cyclic subgroup quotient is detected by logarithmic-height
coordinates modulo the actual hyperbolic translation length. -/
def cylinderMap (z : ℍ) : ℝ × AddCircle (translationLength A) :=
  ((coordinates A hA z).1, ((coordinates A hA z).2 : AddCircle (translationLength A)))

theorem cylinderMap_isOpenQuotientMap : IsOpenQuotientMap (cylinderMap A hA) :=
  (IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk).comp
    (coordinates A hA).isOpenQuotientMap

theorem cylinderMap_eq_iff (z w : ℍ) :
    cylinderMap A hA z = cylinderMap A hA w ↔ ∃ n : ℤ, A ^ n • z = w := by
  constructor
  · intro h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    change (((coordinates A hA z).2 : ℝ) : AddCircle (translationLength A)) =
      ((coordinates A hA w).2 : ℝ) at hy
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp
      (QuotientAddGroup.eq_iff_sub_mem.mp hy.symm)
    refine ⟨n, (coordinates A hA).injective ?_⟩
    rw [coordinates_zpow]
    apply Prod.ext
    · exact hx
    · change (coordinates A hA z).2 + n * translationLength A = (coordinates A hA w).2
      simp only [zsmul_eq_mul] at hn
      linarith
  · rintro ⟨n, rfl⟩
    unfold cylinderMap
    rw [coordinates_zpow]
    apply Prod.ext
    · rfl
    · apply Eq.symm
      apply QuotientAddGroup.eq_iff_sub_mem.mpr
      have he : (coordinates A hA z).2 + n * translationLength A -
          (coordinates A hA z).2 = n • translationLength A := by
        rw [zsmul_eq_mul]
        ring
      rw [he]
      exact AddSubgroup.zsmul_mem _ (AddSubgroup.mem_zmultiples _) n

theorem cylinderMap_eq_iff_projection (z w : ℍ) :
    cylinderMap A hA z = cylinderMap A hA w ↔
      OrbitSurface.projection (Subgroup.zpowers A) z =
        OrbitSurface.projection (Subgroup.zpowers A) w := by
  rw [cylinderMap_eq_iff, OrbitSurface.projection_eq_iff]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨⟨A ^ n, Subgroup.zpow_mem_zpowers A n⟩, hn⟩
  · rintro ⟨g, hg⟩
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp g.property
    change (g : SL(2, ℝ)) • z = w at hg
    exact ⟨n, by rw [hn]; exact hg⟩

/-- The map on the genuine orbit quotient, rather than a replacement carrier. -/
def quotientCoordinates : OrbitSurface (Subgroup.zpowers A) →
    ℝ × AddCircle (translationLength A) :=
  Quotient.lift (cylinderMap A hA) fun z w h =>
    (cylinderMap_eq_iff_projection A hA z w).mpr (Quotient.sound h)

@[simp]
theorem quotientCoordinates_projection (z : ℍ) :
    quotientCoordinates A hA (OrbitSurface.projection (Subgroup.zpowers A) z) =
      cylinderMap A hA z := rfl

theorem quotientCoordinates_injective : Function.Injective (quotientCoordinates A hA) := by
  intro x y h
  obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective (Subgroup.zpowers A) x
  obtain ⟨w, rfl⟩ := OrbitSurface.projection_surjective (Subgroup.zpowers A) y
  exact (cylinderMap_eq_iff_projection A hA z w).mp h

/-- The cyclic cover of every actual hyperbolic element is genuinely an open
cylinder, with no compactness or finite-area assumption on a larger surface. -/
def quotientHomeomorph : OrbitSurface (Subgroup.zpowers A) ≃ₜ
    ℝ × AddCircle (translationLength A) :=
  (isHomeomorph_iff_isQuotientMap_injective.mpr
    ⟨(OrbitSurface.isOpenQuotientMap_projection (Subgroup.zpowers A)).isQuotientMap.of_comp_isQuotientMap
      (g := quotientCoordinates A hA) (cylinderMap_isOpenQuotientMap A hA).isQuotientMap,
      quotientCoordinates_injective A hA⟩).homeomorph (quotientCoordinates A hA)

@[simp]
theorem quotientHomeomorph_projection (z : ℍ) :
    quotientHomeomorph A hA (OrbitSurface.projection (Subgroup.zpowers A) z) =
      ((coordinates A hA z).1, ((coordinates A hA z).2 : AddCircle (translationLength A))) := rfl

end WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
