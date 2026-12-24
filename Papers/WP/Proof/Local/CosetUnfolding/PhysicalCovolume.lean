import Papers.WP.Proof.Local.CosetUnfolding.Integral
import Papers.WP.Proof.Local.CosetUnfolding.SubgroupSurface
import Papers.WP.Proof.Geometry.NativeQuotientGeometry.Dirichlet
import Mathlib.GroupTheory.Index
import Papers.WP.Proof.Spectral.Funnel.QuotientConjugacy.ConjugateCoreArea

/-! Covolume of an actual deck subgroup in the same physical area measure. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Pointwise ENNReal

namespace WP.V5.Local.CosetUnfolding

open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1

private theorem point_fundamental (G : SurfaceGroup) :
    IsFundamentalDomain (Deck G) (dirichletDomain G) (volume : Measure ℍ) := by
  let := CoherentLift.native_free_of_torsionFree (Deck G) G.property.2
  refine IsFundamentalDomain.mk' (measurable_dirichletDomain G).nullMeasurableSet ?_
  intro x
  obtain ⟨y, hy, hProjection⟩ := NativeQuotient.exists_mem_nativeDirichletDomain G x
  obtain ⟨a, ha⟩ := (projection_eq_iff G x y).mp hProjection.symm
  have haMem : a • x ∈ dirichletDomain G := by rwa [ha]
  refine ⟨a, haMem, ?_⟩
  intro b hb
  apply IsCancelSMul.right_cancel b a x
  exact NativeQuotient.dirichletDomain_injOn G hb haMem
    ((projection_smul G b x).trans (projection_smul G a x).symm)

local instance deckSMulInvariant (G : SurfaceGroup) :
    SMulInvariantMeasure (Deck G) ℍ volume :=
  ⟨fun a _ hs => SMulInvariantMeasure.measure_preimage_smul (a : PSL2) hs⟩

/-- The physical Dirichlet area of every actual surface group is positive. -/
theorem actual_area_ne_zero (G : SurfaceGroup) : area G univ ≠ 0 := by
  have hVolume : (volume : Measure ℍ) ≠ 0 :=
    Measure.measure_univ_pos.mp (isOpen_univ.measure_pos volume univ_nonempty)
  rw [area_univ]
  exact (point_fundamental G).measure_ne_zero hVolume

variable (G : SurfaceGroup) (H : Subgroup (Deck G))

private theorem subgroup_point_fundamental :
    IsFundamentalDomain H (dirichletDomain (subgroupSurface G H)) (volume : Measure ℍ) := by
  have hSemiconj (g : Deck (subgroupSurface G H)) :
      Function.Semiconj (id : ℍ → ℍ) ((subgroupDeckEquiv G H).symm g • ·) (g • ·) := by
    intro x
    have h := congrArg (fun a : Deck (subgroupSurface G H) => (a : PSL2))
      ((subgroupDeckEquiv G H).apply_symm_apply g)
    rw [subgroupDeckEquiv_val] at h
    change ((((subgroupDeckEquiv G H).symm g : H) : Deck G) : PSL2) • x =
      (g : PSL2) • x
    rw [h]
  simpa only [preimage_id] using (point_fundamental (subgroupSurface G H)).preimage_of_equiv
    (MeasurePreserving.id volume).quasiMeasurePreserving
    (subgroupDeckEquiv G H).symm.bijective hSemiconj

/-- Every left coset contributes exactly the actual physical area of the
ambient surface. The formula also applies to infinite degree. -/
theorem actual_subgroup_area_tsum :
    area (subgroupSurface G H) univ = ∑' _ : Deck G ⧸ H, area G univ := by
  have h := lintegral_coset_unfolding H (point_fundamental G) (subgroup_point_fundamental G H)
    (fun _ : ℍ => (1 : ℝ≥0∞)) (fun _ _ => rfl)
  simpa only [lintegral_const, one_mul, Measure.restrict_apply_univ, area_univ] using h

/-- The covolume of a subgroup of finite degree is its actual covering
degree times the physical area of the original surface. -/
theorem actual_subgroup_area_index [H.FiniteIndex] :
    area (subgroupSurface G H) univ = (H.index : ℝ≥0∞) * area G univ := by
  classical
  let : Fintype (Deck G ⧸ H) := Fintype.ofFinite _
  rw [actual_subgroup_area_tsum, tsum_fintype, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]

/-- A finite-area subgroup of a positive-area surface group has finite
covering degree. There is no boundedness assumption on that degree. -/
theorem finiteIndex_of_finite_area
    (hH : area (subgroupSurface G H) univ ≠ ⊤) : H.FiniteIndex := by
  have h : Finite (Deck G ⧸ H) := by
    by_contra h
    let : Infinite (Deck G ⧸ H) := not_finite_iff_infinite.mp h
    apply hH
    rw [actual_subgroup_area_tsum, ENNReal.tsum_const_eq_top_of_ne_zero (actual_area_ne_zero G)]
  exact ⟨Nat.card_pos.ne'⟩

/-- A positive physical invariant region of finite subgroup area forces finite
covering degree. Its volume and both fundamental domains use the original
hyperbolic measure, even when the complete quotient has infinite area. -/
theorem finiteIndex_of_finite_invariant_region (S : Set ℍ) (hS : MeasurableSet S)
    (hPos : (volume : Measure ℍ) S ≠ 0)
    (hInv : ∀ (g : Deck G) (x : ℍ), g • x ∈ S ↔ x ∈ S)
    (hFinite : volume (S ∩ dirichletDomain (subgroupSurface G H)) ≠ ⊤) :
    H.FiniteIndex := by
  let ν : Measure ℍ := volume.restrict S
  have hPre (g : Deck G) : (g • ·) ⁻¹' S = S := Set.ext (hInv g)
  let : SMulInvariantMeasure (Deck G) ℍ ν := ⟨fun g T hT => by
    change (volume : Measure ℍ).restrict S ((g • ·) ⁻¹' T) = volume.restrict S T
    rw [Measure.restrict_apply (hT.preimage (measurable_const_smul g)),
      Measure.restrict_apply hT]
    calc
      volume ((g • ·) ⁻¹' T ∩ S) = volume ((g • ·) ⁻¹' (T ∩ S)) := by
        rw [preimage_inter,hPre g]
      _ = volume (T ∩ S) := SMulInvariantMeasure.measure_preimage_smul g (hT.inter hS)⟩
  have hPositive : ν ≠ 0 := by
    intro he
    apply hPos
    have hu := congrArg (fun μ : Measure ℍ => μ univ) he
    simpa [ν] using hu
  have hSource := (point_fundamental G).mono (Measure.absolutelyContinuous_restrict)
    (ν := ν)
  have hTarget := (subgroup_point_fundamental G H).mono
    (Measure.absolutelyContinuous_restrict) (ν := ν)
  have hNonzero := hSource.measure_ne_zero hPositive
  have hIdentity := lintegral_coset_unfolding H hSource hTarget
    (fun _ : ℍ => (1 : ℝ≥0∞)) (fun _ _ => rfl)
  have hSum : ν (dirichletDomain (subgroupSurface G H)) =
      ∑' _ : Deck G ⧸ H, ν (dirichletDomain G) := by
    simpa only [lintegral_const,one_mul,Measure.restrict_apply_univ] using hIdentity
  have hDegree : Finite (Deck G ⧸ H) := by
    by_contra h
    let : Infinite (Deck G ⧸ H) := not_finite_iff_infinite.mp h
    apply hFinite
    rw [inter_comm,← Measure.restrict_apply (measurable_dirichletDomain _)]
    exact hSum.trans (ENNReal.tsum_const_eq_top_of_ne_zero hNonzero)
  exact ⟨Nat.card_pos.ne'⟩

/-- The finite area used in the marked Fricke definition is exactly the
hyperbolic volume of the invariant core inside its physical Dirichlet domain. -/
theorem actual_core_dirichlet_volume (T : SurfaceGroup) :
    volume (CoreCover.coreDomain (Deck T) ∩ dirichletDomain T) =
      WP.V5.Local.BorderedWP.convexCoreArea T := by
  open WP.V5.Spectral.QuotientConjugacyProof in
  unfold WP.V5.Local.BorderedWP.convexCoreArea area
  rw [Measure.map_apply (measurable_projection T) (measurableSet_convexCoreRegion T),
    Measure.restrict_apply ((measurable_projection T) (measurableSet_convexCoreRegion T)),
    preimage_convexCoreRegion]

end WP.V5.Local.CosetUnfolding
