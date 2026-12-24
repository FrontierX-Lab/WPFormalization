import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneBridgeNormalization

/-! Uniqueness over the dense regular locus of the normalized curve. -/


noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry WP.Geometry.Prestable WP.Geometry.ComponentStability

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Fibre

open Clutch.Contract WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.AffineH1 Opposite
open SepTree.Cutting

local notation "k" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ

namespace Bridge

variable {Y X Z E : Scheme.{0}} {q : Y ⟶ k} {s : k ⟶ Y} {r : X ⟶ Y} {c : Z ⟶ Y}

variable [ny : IsNoetherian Y] [ry : IsReduced Y] [ft : LocallyOfFiniteType q]
    [nx : IsNoetherian X] [rx : IsReduced X] [cs : IsClosedImmersion s]

local notation "ν" => Scheme.Hom.fromNormalization (actualGenericStalkCoproductMap Y)
local notation "N" => Scheme.Hom.normalization (actualGenericStalkCoproductMap Y)
local notation "Ω" => actualNodalSmoothComplement (r ≫ q)

omit ft in
theorem normal_away (p : Y ⟶ k) : Away ν (actualNodalSingularι p) := by
  let U := actualNodalSmoothComplement p
  have : IsIso (pullback.snd ν U.ι) := actualGenericStalkNormalization_smoothLocus_isIso p
  intro W a b he ha
  have hu : Set.range (a ≫ ν) ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨w, rfl⟩
    exact ha w
  let l := IsOpenImmersion.lift U.ι _ hu
  have hl : a ≫ ν = l ≫ U.ι := (IsOpenImmersion.lift_fac _ _ _).symm
  have eq : pullback.lift a l hl = pullback.lift b l (he.symm.trans hl) :=
    (cancel_mono (pullback.snd ν U.ι)).mp (by rw [pullback.lift_snd, pullback.lift_snd])
  exact (pullback.lift_fst _ _ hl).symm.trans ((congrArg (· ≫ pullback.fst ν U.ι) eq).trans
    (pullback.lift_fst _ _ _))

omit ft in
theorem normal_dense (h : AtWorstNodal q) :
    Dense (ν ⁻¹' (Set.range (actualNodalSingularι q))ᶜ) := by
  let D := actualGenericStalkCoproductMap Y
  refine Dense.mono ?_ D.toNormalization.denseRange
  rintro _ ⟨x, rfl⟩
  change (D.toNormalization ≫ D.fromNormalization) x ∉ Set.range (actualNodalSingularι q)
  rw [D.toNormalization_fromNormalization, actualNodalSingularι_range]
  obtain ⟨y, t, rfl⟩ := (sigmaOpenCover (actualGenericStalkSpec Y)).exists_eq x
  let _ : Field (Y.presheaf.stalk y.val) :=
    (isField_stalk_of_closure_mem_irreducibleComponents Y _ y.property).toField
  let _ : Subsingleton ↥(actualGenericStalkSpec Y y) :=
    PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mpr (Field.toIsField _)
  change ¬¬ SmoothAt q ((Sigma.ι (actualGenericStalkSpec Y) y ≫ actualGenericStalkCoproductMap Y) t)
  erw [actualGenericStalkCoproductMap, Sigma.ι_comp_desc,
    @Subsingleton.elim ↥(actualGenericStalkSpec Y y) inferInstance t
      (IsLocalRing.closedPoint (Y.presheaf.stalk y.val)), Y.fromSpecStalk_closedPoint]
  exact not_not.mpr (actualNodal_componentGenericPoint_smoothAt q h
    (genericPoints.component y).property (genericPoints.isGenericPoint y))

omit ft in
theorem normal_unique [IsReduced E] [IsFinite ν] (h : AtWorstNodal q)
    (a : E ⟶ N) [IsOpenImmersion a] (b : E ⟶ N) (he : b ≫ ν = a ≫ ν) : b = a := by
  let d := actualNodalSingularι q
  let U : E.Opens := ⟨(a ≫ ν) ⁻¹' (Set.range d)ᶜ,
    d.isClosedEmbedding.isClosed_range.isOpen_compl.preimage (a ≫ ν).continuous⟩
  have : IsDominant U.ι := ⟨by
    rw [DenseRange, Scheme.Opens.range_ι]
    exact (normal_dense h).preimage a.isOpenEmbedding.isOpenMap⟩
  apply ext_of_isDominant_of_isSeparated ν he U.ι
  symm
  apply normal_away q
  · rw [Category.assoc, Category.assoc, he]
  exact fun w => w.property

end Bridge

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Fibre
