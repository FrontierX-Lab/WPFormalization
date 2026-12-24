import Papers.WP.Proof.AlgebraicGeometry.ActualOriginalAffineDualNumberAutomorphism

/-! The original automorphism is determined by its displacement on an actual affine cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TrivSqZeroExt
open scoped DualNumber

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))

private abbrev scalar := Spec.algebraMap K K[ε]
private abbrev C := pullback q (scalar (K := K))
private abbrev ground := pullback.snd q (scalar (K := K))
private abbrev projection := pullback.fst q (scalar (K := K))
private abbrev A (U : X.affineOpens) := Γ(X, U.val)
private abbrev incl (U : X.affineOpens) := pullback.fst (projection q) U.property.fromSpec
private abbrev coeff (U : X.affineOpens) := actualAffineMapAlgebra (U.property.fromSpec ≫ q)

private def affineCover {ι : Type} (V : ι → X.affineOpens)
    (hV : (⨆ i, (V i).val) = ⊤) : X.OpenCover where
  I₀ := ι
  X i := Spec Γ(X, (V i).val)
  f i := (V i).property.fromSpec
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, inferInstance⟩
    have hx : x ∈ ⨆ i, (V i).val := hV.symm ▸ Set.mem_univ x
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    refine ⟨i, ?_⟩
    rw [(V i).property.range_fromSpec]
    exact hi

variable (U : X.affineOpens) (e : C q ≅ C q)
  (he : actualDualNumberClosedFibre q ≫ e.hom = actualDualNumberClosedFibre q)
  (hGround : e.hom ≫ ground q = ground q)

set_option maxHeartbeats 1250000 in
-- The three arrows are the original affine comparison, its pullback, and the same open.
private theorem affineIncl_comp_eq_of_identity
    (hIdentity : let : Algebra K (A U) := coeff q U
      actualOriginalAffineDualNumberCoordinateMap q U e he hGround = AlgHom.id K (A U)[ε]) :
    incl q U ≫ e.hom = incl q U := by
  let : Algebra K (A U) := coeff q U
  let J := actualOriginalAffineOpenDualNumberPullbackIso q U
  let L := actualDualNumberAutomorphismRestrictChart q (incl q U) e he
  let b := actualOriginalAffineDualNumberAutomorphism q U e he
  let φ := actualOriginalAffineDualNumberCoordinateMap q U e he hGround
  have hSpec : Spec.map (CommRingCat.ofHom φ.toRingHom) = b.hom := by
    dsimp only [φ, b, actualOriginalAffineDualNumberCoordinateMap]
    exact actualAffineDualNumberCoordinateMap_spec _ _
  have hφ : φ = AlgHom.id K (A U)[ε] := hIdentity
  have hb : b.hom = 𝟙 _ := by
    rw [hφ] at hSpec
    exact hSpec.symm.trans (Spec.map_id _)
  have hL : L.hom ≫ incl q U = incl q U ≫ e.hom :=
    actualDualNumberAutomorphismRestrictChart_over q (incl q U) e he
  have hComp : b.hom ≫ J.inv ≫ incl q U = J.inv ≫ incl q U ≫ e.hom := by
    change ((J.inv ≫ L.hom ≫ J.hom) ≫ J.inv ≫ incl q U) = _
    simp only [Category.assoc, Iso.hom_inv_id_assoc, hL]
  rw [hb, Category.id_comp] at hComp
  exact (cancel_epi J.inv).mp hComp.symm

set_option maxHeartbeats 1600000 in
-- Restrict to the literal pullback of the chosen affine cover of the original scheme.
/-- Zero displacement on the original affine cover forces the infinitesimal automorphism
to be the identity on its actual dual-number family. -/
theorem actualDualNumberAutomorphism_hom_eq_id_of_coverDisplacements
    {ι : Type} (V : ι → X.affineOpens) (hV : (⨆ i, (V i).val) = ⊤)
    (hDisplacement : ∀ (i : ι) (x : A (V i)),
      (actualOriginalAffineDualNumberCoordinateMap q (V i) e he hGround (inl x)).snd = 0) :
    e.hom = 𝟙 (C q) := by
  apply Scheme.Cover.hom_ext ((affineCover V hV).pullback₁ (projection q))
  intro i
  change incl q (V i) ≫ e.hom = incl q (V i) ≫ 𝟙 _
  let U := V i
  let : Algebra K (A U) := coeff q U
  let φ := actualOriginalAffineDualNumberCoordinateMap q U e he hGround
  have hφ (x : A U) : (φ (inl x)).fst = x :=
    actualOriginalAffineDualNumberCoordinateMap_reduction q U e he hGround (inl x)
  have hε : φ (ε : (A U)[ε]) = ε :=
    actualOriginalAffineDualNumberCoordinateMap_eps q U e he hGround
  have hZero : actualDualNumberAffineDerivation φ hφ = 0 :=
    Derivation.ext (hDisplacement i)
  have hi := actualDualNumberAffine_eq_id_of_derivation_zero φ hφ hε hZero
  rw [Category.comp_id]
  exact affineIncl_comp_eq_of_identity q U e he hGround hi

end WP.AlgebraicGeometry.MarkedCurves
