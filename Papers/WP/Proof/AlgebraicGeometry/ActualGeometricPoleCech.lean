import Papers.WP.Proof.AlgebraicGeometry.ActualNodalOrderedCechPositiveExactFromH1
import Papers.WP.Proof.AlgebraicGeometry.ActualOrderedCechLastVertex
import Papers.WP.Proof.AlgebraicGeometry.ActualOrderedCechNativeH1
import Papers.WP.Proof.AlgebraicGeometry.ActualPoleScalarHomology
import Papers.WP.Proof.AlgebraicGeometry.ActualStructureAugmentedCechCartesian
import Papers.WP.Proof.Geometry.ActualPointedPrestableConicBaseChange

/-! Cohomology of the original finite ordered cover on a prestable family of any genus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace TensorProduct
open WP.Geometry.Prestable WP.AlgebraicGeometry WP.AlgebraicGeometry.AffineH1
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] {g n m : ℕ}
  (F : PointedPrestableFamily (Spec (CommRingCat.of R)) g n)
  (U : Fin m → F.curve.Opens) (hU : iSup U = ⊤) (hAff : ∀ i, IsAffineOpen (U i))
  (K : Type) [Field K] [Algebra R K]

private abbrev q := F.projection
private abbrev t := Spec.map (CommRingCat.ofHom (algebraMap R K))
private abbrev Y := pullback (q F) (t (R := R) K)
private abbrev p := pullback.snd (q F) (t (R := R) K)
private abbrev f := pullback.fst (q F) (t (R := R) K)
private abbrev H := IsPullback.of_hasPullback (q F) (t (R := R) K)
private abbrev W (i : Fin m) := f F K ⁻¹ᵁ U i
private abbrev structureSheaf {A : Type} [CommRing A] {Z : Scheme.{0}}
    (a : Z ⟶ Spec (CommRingCat.of A)) :=
  (affineGroundModuleSheafFunctor a).obj (SheafOfModules.unit Z.ringCatSheaf)

/-- The original, unaugmented finite ordered complex of the structure sheaf. -/
abbrev actualPrestablePoleCech := actualFiniteOrderedCechComplex (structureSheaf (q F)) U

private abbrev C := actualPrestablePoleCech F U
private abbrev E := actualFiniteOrderedCechComplex (structureSheaf (p F K)) (W F U K)

section Comparison

variable [F.curve.IsSeparated]

/-- Scalar extension into the ordered cochains on the Cartesian cover. -/
abbrev actualPrestablePoleCechCartesianEquiv (j : ℕ) :
    K ⊗[R] (C F U).X j ≃ₗ[K] (E F U K).X j :=
  actualStructureAugmentedCechCartesianEquiv (q F) U hAff (H F K) (j + 1)

private abbrev u := actualPrestablePoleCechCartesianEquiv F U hAff K

private theorem comm (j : ℕ) (x : K ⊗[R] (C F U).X j) :
    u F U hAff K (j + 1) (((C F U).d j (j + 1)).hom.baseChange K x) =
      ((E F U K).d j (j + 1)).hom (u F U hAff K j x) := by
  have h := actualStructureAugmentedCechCartesianEquiv_d (q F) U hAff (H F K) (j + 1) x
  rw [actualStructureAugmentedOrderedCech_d_succ, actualStructureAugmentedOrderedCech_d_succ] at h
  exact h

private theorem constants_comm (a : K) :
    u F U hAff K 0 (actualPoleScalarConstants (C F U) K
      (actualStructureOrderedCechAugmentation (q F) U) a) =
      actualStructureOrderedCechAugmentation (p F K) (W F U K) a := by
  let r := AlgebraTensorModule.rid R K K
  have h := actualStructureOrderedCechAugmentation_baseChange
    (q F) (p F K) (f F K) (H F K).w U (r.symm a)
  rw [show AlgebraTensorModule.rid R K K (r.symm a) = a from r.apply_symm_apply a] at h
  exact h

/-- An ordinary boundary on the base becomes a boundary on the actual fibre.
Thus one may check independence after refining the geometric cover. -/
theorem actualPrestablePoleCech_independent_of_fibre
    {V : Type} [AddCommGroup V] [Module R V] (c : V →ₗ[R] (C F U).X 1)
    (hc : ∀ v, ((C F U).d 1 2).hom (c v) = 0)
    (h : ∀ v, u F U hAff K 1 (c.baseChange K v) ∈
      LinearMap.range ((E F U K).d 0 1).hom → v = 0) :
    Function.Injective (actualPoleScalarClassMap (C F U) K c hc) := by
  apply (actualPoleScalarClassMap_injective_iff (C F U) K c hc).mpr
  rintro v ⟨x, hx⟩
  apply h
  exact ⟨u F U hAff K 0 x, (comm F U hAff K 0 x).symm.trans (congrArg (u F U hAff K 1) hx)⟩

end Comparison

section

include hU hAff

set_option maxHeartbeats 2200000 in
-- The scalar comparison and the native first cohomology use different presentations of the unit.
/-- All field-valued points give the actual constants and the original genus.
The comparison uses the pulled-back cover and the native first cohomology of the same fibre. -/
theorem actualPrestablePoleCech_constants_and_rank :
    Function.Exact (actualPoleScalarConstants (C F U) K
      (actualStructureOrderedCechAugmentation (q F) U))
      (((C F U).d 0 1).hom.baseChange K) ∧
    Module.Finite K (ActualPoleScalarH1 (C F U) K) ∧
    Module.finrank K (ActualPoleScalarH1 (C F U) K) = g := by
  let P := F.geometricFibres K (t (R := R) K)
  let : IsProper (q F) := F.proper
  let : F.curve.IsSeparated := ⟨by rw [← terminal.comp_from (q F)]; infer_instance⟩
  let : IsProper (p F K) := P.proper
  let : (Y F K).IsSeparated := ⟨by rw [← terminal.comp_from (p F K)]; infer_instance⟩
  let : IsAffineHom (f F K) :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) (H F K).flip inferInstance
  have hW : iSup (W F U K) = ⊤ := (f F K).iSup_preimage_eq_top hU
  have hWAff (i : Fin m) : IsAffineOpen (W F U K i) := (hAff i).preimage (f F K)
  let Q := structureSheaf (p F K)
  let a := u F U hAff K
  have ha := comm F U hAff K
  constructor
  · refine actualPoleScalarConstants_exact_of_equivs (C F U) (E F U K) a ha _
      (actualStructureOrderedCechAugmentation (p F K) (W F U K)) (constants_comm F U hAff K) ?_
    intro z
    constructor
    · intro hz
      obtain ⟨s, hs⟩ := exists_topSection_of_actualOrderedCechCycle Q (W F U K) hW z hz
      obtain ⟨b, hb⟩ := P.constants.surjective s
      exact ⟨b, (congrArg (actualFiniteOrderedCech_topCochain Q (W F U K)) hb).trans (funext hs)⟩
    · rintro ⟨b, rfl⟩
      exact actualStructureOrderedCechAugmentation_cycle (p F K) (W F U K) b
  · let j := actualPoleScalarH1Equiv (C F U) (E F U K) a ha ≪≫ₗ
      actualFiniteOrderedCechHomologyOneEquivNativeStructure (p F K) (W F U K) hW hWAff
    let : Module.Finite K (nativeStructureCohomology (p F K) 1) := P.finiteH1
    exact ⟨Module.Finite.of_surjective j.symm.toLinearMap j.symm.surjective,
      j.finrank_eq.trans P.genus⟩

end

private theorem componentList (Z : Scheme.{0}) [IsNoetherian Z] [Nonempty Z] :
    ∃ d : ℕ, Nonempty (Fin (d + 1) ≃ IrreducibleComponent Z) := by
  let A := IrreducibleComponent Z
  let x := Classical.choice (inferInstance : Nonempty Z)
  let : Nonempty A := ⟨⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩⟩
  let : Finite A := (NoetherianSpace.finite_irreducibleComponents (α := ↥Z)).to_subtype
  let : Fintype A := Fintype.ofFinite A
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt (Fintype.card_pos : 0 < Fintype.card A))
  exact ⟨d, ⟨(finCongr hd.symm).trans (Fintype.equivFin A).symm⟩⟩

include hAff

set_option maxHeartbeats 2500000 in
-- Exactness on the pulled-back cover uses all affine subopens of the geometric curve.
/-- Above degree one the original structure cochains are exact after passage
to any geometric field of characteristic zero. -/
theorem actualPrestablePoleCech_higherExact [IsAlgClosed K] [CharZero K] (j : ℕ) :
    Function.Exact (((C F U).d (j + 1) (j + 2)).hom.lTensor K)
      (((C F U).d (j + 2) (j + 3)).hom.lTensor K) := by
  let P := F.geometricFibres K (t (R := R) K)
  let : IsProper (q F) := F.proper
  let : F.curve.IsSeparated := ⟨by rw [← terminal.comp_from (q F)]; infer_instance⟩
  let : IsProper (p F K) := P.proper
  let : (Y F K).IsSeparated := ⟨by rw [← terminal.comp_from (p F K)]; infer_instance⟩
  let : IsLocallyNoetherian (Y F K) := LocallyOfFiniteType.isLocallyNoetherian (p F K)
  let : CompactSpace ↥(Y F K) := QuasiCompact.compactSpace_of_compactSpace (p F K)
  let : IsNoetherian (Y F K) := ⟨⟩
  let : GeometricallyReduced (q F) := F.reduced
  let : GeometricallyConnected (q F) := F.connected
  let : IsReduced (Y F K) :=
    GeometricallyReduced.geometrically_isReduced (t (R := R) K) (f F K) (p F K) (H F K)
  let : ConnectedSpace (Y F K) :=
    GeometricallyConnected.geometrically_connectedSpace (t (R := R) K) (f F K) (p F K) (H F K)
  let : IsAffineHom (f F K) :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) (H F K).flip inferInstance
  have hW (i : Fin m) : IsAffineOpen (W F U K i) := (hAff i).preimage (f F K)
  apply actualPoleScalarHigher_exact_of_equivs (C F U) (E F U K) (u F U hAff K) (comm F U hAff K) j
  obtain ⟨_, ⟨s⟩⟩ := componentList (Y F K)
  let L := SheafOfModules.unit (Y F K).ringCatSheaf
  let e := coproductUniqueIso (fun _ : PUnit => L)
  let : L.IsQuasicoherent := (SheafOfModules.isQuasicoherent _).prop_of_iso e
    (inferInstance : (SheafOfModules.free (R := (Y F K).ringCatSheaf) PUnit).IsQuasicoherent)
  apply actualFiniteOrderedCechComplex_exact_above_one_of_local_exactOne
    (structureSheaf (p F K)) IsAffineOpen _ m (W F U K) hW j
  intro V hV r A hA
  apply actualFiniteOrderedCech_exact_one_of_affine_union (p F K) L A
  exact actualNodal_subopen_of_affine_isAffine (p F K) P.nodal P.dimension.le s hV (iSup_le hA)

end WP.AlgebraicGeometry.MarkedCurves
