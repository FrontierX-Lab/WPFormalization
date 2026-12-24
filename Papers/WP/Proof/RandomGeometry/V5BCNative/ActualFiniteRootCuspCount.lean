import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteRootLeafLabels
import Papers.WP.Proof.RandomGeometry.V5BCNative.InfiniteAreaClassLaw.FilledTopology
import Papers.WP.Proof.Geometry.ActualCompleteGeometricPrimitiveCount
import Papers.WP.Proof.Geometry.NativeQuotientGeometry.Area
import Papers.WP.Proof.Spectral.Funnel.CuspClasses.SLParabolicCompatibility

/-! The finite developed code has its actual area and genus zero. Its leaf
folds specify distinct primitive cusp classes, leaving one origin class. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot OpeningHead InfiniteAreaClassLaw
open WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.NativeQuotient
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.V5.Spectral.ActualCuspCountProof WP.V5.Local.ConformalWitness.CuspDiskFamily

theorem actual_finite_developing_area {t : FiniteTree} (D : DevelopingRealization (.inl t)) :
    area (actualGroup D.atlas D.holonomy) univ =
      ENNReal.ofReal (2 * Real.pi * (t.1.numLeaves : ℝ)) := by
  have h := D.area_preserving.measure_preimage MeasurableSet.univ.nullMeasurableSet
  rw [preimage_univ] at h
  exact h.symm.trans (finite_area_of_vertex_card t D.regular (actualFiniteVertex_card t))

def actualFiniteCofiniteGroup {t : FiniteTree} (D : DevelopingRealization (.inl t)) :
    CofiniteSurfaceGroup := by
  refine ⟨actualGroup D.atlas D.holonomy,?_⟩
  change area (actualGroup D.atlas D.holonomy) univ ≠ 0 ∧
    area (actualGroup D.atlas D.holonomy) univ ≠ ⊤
  rw [actual_finite_developing_area D]
  have hn : 0 < (t.1.numLeaves : ℝ) := by exact_mod_cast BinaryTree.numLeaves_pos t.1
  exact ⟨(ENNReal.ofReal_pos.mpr (by positivity)).ne',ENNReal.ofReal_ne_top⟩

theorem actual_finite_leaf_parabolic {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    (H : HolonomyRegularity D) (v : OpeningFoldIndex t) :
    IsParabolicPSL (actualFiniteLeafDeck D H v : PSL2) :=
  (isParabolicPSL_conjugate_iff (D.chart v.val) leafTranslation).mpr leafTranslation_parabolic

private def actualFiniteFoldWords {t : FiniteTree}
    (D : DevelopingAtlas (.inl t)) (H : HolonomyRegularity D) :
    FreeGroup (OpeningFoldIndex t) ≃* Deck (actualGroup D H) :=
  (MonoidHom.ofInjective (openingFoldHom_injective D (le_rfl : (0 : ℝ) ≤ 0))).trans
    (MulEquiv.subgroupCongr (openingFoldGroup_zero_eq_old_holonomy D))

private theorem actualFiniteFoldWords_generator {t : FiniteTree}
    (D : DevelopingAtlas (.inl t)) (H : HolonomyRegularity D) (v : OpeningFoldIndex t) :
    actualFiniteFoldWords D H (FreeGroup.of v) = actualFiniteLeafDeck D H v := by
  apply Subtype.ext
  change openingFoldHom D 0 (FreeGroup.of v) = foldGenerator D v.val
  rw [openingFoldHom,FreeGroup.lift_apply_of,openingFoldGenerator_zero]

theorem actual_finite_leaf_decks_distinct {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    (H : HolonomyRegularity D) {u v : OpeningFoldIndex t} (hne : u ≠ v) :
    ¬∃ a : Deck (actualGroup D H),
      actualFiniteLeafDeck D H v = a * actualFiniteLeafDeck D H u * a⁻¹ ∨
      actualFiniteLeafDeck D H v = a * (actualFiniteLeafDeck D H u)⁻¹ * a⁻¹ := by
  classical
  let E := actualFiniteFoldWords D H
  let ε : FreeGroup (OpeningFoldIndex t) →* Multiplicative ℤ :=
    FreeGroup.lift fun j => Multiplicative.ofAdd (if j = v then 1 else 0)
  let χ := ε.comp E.symm.toMonoidHom
  have he (i : OpeningFoldIndex t) : χ (actualFiniteLeafDeck D H i) =
      Multiplicative.ofAdd (if i = v then 1 else 0) := by
    rw [←actualFiniteFoldWords_generator]
    simp [χ,E,ε]
  have hu : χ (actualFiniteLeafDeck D H u) = 1 := by
    rw [he,ite_eq_right hne]
    rfl
  have hv : χ (actualFiniteLeafDeck D H v) = Multiplicative.ofAdd 1 := by simpa using he v
  rintro ⟨a,h | h⟩
  · have hχ := congrArg χ h
    simp only [map_mul,map_inv,hv,hu,mul_one,mul_inv_cancel] at hχ
    exact (one_ne_zero : (1 : ℤ) ≠ 0) (congrArg Multiplicative.toAdd hχ)
  · have hχ := congrArg χ h
    simp only [map_mul,map_inv,hv,hu,inv_one,mul_one,mul_inv_cancel] at hχ
    exact (one_ne_zero : (1 : ℤ) ≠ 0) (congrArg Multiplicative.toAdd hχ)

section Cusp
variable {t : FiniteTree} (D : DevelopingRealization (.inl t))
local notation "Γ" => actualGroup D.atlas D.holonomy
local notation "l" => finiteAtlasLift D.atlas D.holonomy
local instance : DiscreteTopology (l).group := lift_discrete (Deck Γ) l
local instance : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) (Γ).property.2
local instance : IsCancelSMul (l).group ℍ := lift_free (Deck Γ) l

private theorem actual_finite_lifted_area :
    WP.Geometry.HyperbolicModel.OrbitSurface.area (l).group univ =
      ENNReal.ofReal (2 * Real.pi * (t.1.numLeaves : ℝ)) := by
  have h := (liftForward_measurePreserving Γ l).measure_preimage
    MeasurableSet.univ.nullMeasurableSet
  rw [preimage_univ] at h
  exact h.trans (actual_finite_developing_area D)

theorem actual_finite_lifted_finite_area :
    WP.Geometry.HyperbolicModel.OrbitSurface.area (l).group univ ≠ ⊤ :=
  (actual_finite_lifted_area D).trans_ne ENNReal.ofReal_ne_top

def actualFiniteLeafPrimitive (v : OpeningFoldIndex t) : primitiveParabolics (l).group := by
  let a := (l).equivalence.symm (actualFiniteLeafDeck D.atlas D.holonomy v)
  have h := actualFiniteLeafDeck_primitive D.atlas D.holonomy v
  have ha : a ≠ 1 := by
    intro he
    apply h.1
    simpa only [a,MulEquiv.apply_symm_apply,map_one] using congrArg (l).equivalence he
  refine ⟨a,ha,(lift_parabolic_iff_trace Γ l a ha).mp ?_,?_⟩
  · simpa only [a,MulEquiv.apply_symm_apply] using
      actual_finite_leaf_parabolic D.atlas D.holonomy v
  · intro b k hk he
    apply h.2 ((l).equivalence b) k hk
    simpa only [a,map_pow,MulEquiv.apply_symm_apply] using congrArg (l).equivalence he

def actualFiniteLeafCusp (v : OpeningFoldIndex t) : ParabolicCuspClass (l).group :=
  Quotient.mk _ (actualFiniteLeafPrimitive D v)

theorem actual_finite_leaf_cusp_injective : Function.Injective (actualFiniteLeafCusp D) := by
  intro u v he
  by_contra hne
  apply actual_finite_leaf_decks_distinct D.atlas D.holonomy hne
  obtain ⟨a,ha | ha⟩ := (parabolicCuspClass_eq_iff (l).group
    (actualFiniteLeafPrimitive D u) (actualFiniteLeafPrimitive D v)).mp he
  · refine ⟨(l).equivalence a,Or.inl ?_⟩
    simpa [actualFiniteLeafPrimitive] using congrArg (l).equivalence ha
  · refine ⟨(l).equivalence a,Or.inr ?_⟩
    simpa [actualFiniteLeafPrimitive] using congrArg (l).equivalence ha

/-- The finite BC quotient has genus zero and exactly one more cusp than
its number of original folded leaves. -/
theorem actual_finite_BC_genus_and_cusp_number :
    geometricGenus (l).group (actual_finite_lifted_finite_area D) = 0 ∧
      cuspNumber (l).group = t.1.numLeaves + 2 := by
  let h := actual_finite_lifted_finite_area D
  let : Finite (ParabolicCuspClass (l).group) := finite_parabolicCuspClass (l).group h
  have hLower : t.1.numLeaves + 1 ≤ cuspNumber (l).group := by
    rw [←Nat.card_fin (t.1.numLeaves + 1)]
    exact Nat.card_le_card_of_injective (actualFiniteLeafCusp D ∘ actualFiniteRootLeafLabels t)
      ((actual_finite_leaf_cusp_injective D).comp (actualFiniteRootLeafLabels t).injective)
  have hEuler : negativeEuler (l).group h = t.1.numLeaves := by
    have ha := geometric_gauss_bonnet (l).group h
    rw [actual_finite_lifted_area D] at ha
    have he := congrArg ENNReal.toReal ha
    rw [ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity)] at he
    have hr : (t.1.numLeaves : ℝ) = (negativeEuler (l).group h : ℝ) :=
      mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) he
    exact_mod_cast hr.symm
  have hTop := negativeEuler_eq (l).group h
  change negativeEuler (l).group h + 2 =
    2 * geometricGenus (l).group h + cuspNumber (l).group at hTop
  rw [hEuler] at hTop
  omega

end Cusp

end WP.V5.Brownian.BC.FiniteForestGeometry
