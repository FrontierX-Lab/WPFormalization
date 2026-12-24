import Papers.WP.Proof.AlgebraicGeometry.ActualConductorAffineOpenModels
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalNormalizedConductorPoints
import Papers.WP.Proof.AlgebraicGeometry.ActualGenericNormalizationSmoothLocus
import Papers.WP.Proof.AlgebraicGeometry.ActualOpenNodalFibre

/-! The exact actual conductor square of an original nodal field curve
satisfies the original structural section pullback. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.NodeAlgebra WP.Geometry.NodeBranchFinite
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem combineConductorPullbacks {W' N' D' T N D X : Scheme.{0}}
    {f : N ⟶ X} {g : D ⟶ X} {e : T ⟶ X}
    {n : N' ⟶ N} {d : D' ⟶ D} {a' : W' ⟶ N'} {b' : W' ⟶ D'}
    {f' : N' ⟶ T} {g' : D' ⟶ T}
    (HN : IsPullback n f' f e) (HD : IsPullback d g' g e) (HC : IsPullback a' b' f' g') :
    ∃ w : W' ⟶ pullback f g,
      IsPullback w (a' ≫ f') (pullback.fst f g ≫ f) e ∧
        a' ≫ n = w ≫ pullback.fst f g ∧ b' ≫ d = w ≫ pullback.snd f g := by
  let H := IsPullback.of_hasPullback f g
  have hw : (a' ≫ n) ≫ f = (b' ≫ d) ≫ g := by
    calc
      _ = a' ≫ f' ≫ e := (Category.assoc _ _ _).trans (congrArg (a' ≫ ·) HN.w)
      _ = (a' ≫ f') ≫ e := (Category.assoc _ _ _).symm
      _ = (b' ≫ g') ≫ e := congrArg (· ≫ e) HC.w
      _ = b' ≫ g' ≫ e := Category.assoc _ _ _
      _ = _ := (congrArg (b' ≫ ·) HD.w.symm).trans (Category.assoc _ _ _).symm
  let w := H.lift (a' ≫ n) (b' ≫ d) hw
  have hFst : w ≫ pullback.fst f g = a' ≫ n := H.lift_fst _ _ _
  have hSnd : w ≫ pullback.snd f g = b' ≫ d := H.lift_snd _ _ _
  have HO : IsPullback a' (w ≫ pullback.snd f g) (n ≫ f) g := by
    rw [hSnd, HN.w]
    exact HC.paste_vert HD.flip
  exact ⟨w, ((IsPullback.paste_vert_iff H hFst.symm).mp HO).flip.paste_vert HN,
    hFst.symm, hSnd.symm⟩

variable {K : Type} [Field K] {X : Scheme.{0}} [IsReduced X] [IsNoetherian X]
  (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q]

private abbrev f := (actualGenericStalkCoproductMap X).fromNormalization
private abbrev g := actualNodalSingularι q
private abbrev a := pullback.fst (f (X := X)) (g q)
private abbrev b := pullback.snd (f (X := X)) (g q)
private abbrev h := pullback.condition (f := f (X := X)) (g := g q)

variable {U : X.Opens} (hU : IsAffineOpen U)

private abbrev A := Γ(X, U)
private abbrev i := hU.fromSpec
private abbrev chart (T : Type) [CommRing T] [Algebra (A (X := X) (U := U)) T] :=
  Spec.map (CommRingCat.ofHom (algebraMap (A (X := X) (U := U)) T))

set_option maxHeartbeats 1800000 in
-- Keep a smooth chart inside the prescribed actual affine open.
omit [LocallyOfFiniteType q] in
private theorem smoothNormalizedChartExists (x : Spec (A (X := X) (U := U)))
    (hs : SmoothAt q (i hU x)) :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra (A (X := X) (U := U)) T)
      (_ : Algebra.Etale (A (X := X) (U := U)) T),
      ∃ y : Spec (CommRingCat.of T), chart (X := X) (U := U) T y = x ∧
        IsIso (pullback.snd (f (X := X)) (chart (X := X) (U := U) T ≫ i hU)) := by
  let _ : _root_.IsReduced (A (X := X) (U := U)) := inferInstanceAs (_root_.IsReduced Γ(X, U))
  let _ : IsNoetherianRing (A (X := X) (U := U)) :=
    IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let p := i hU ≫ q
  have hs' := smoothAt_openImmersion q (i hU) hs
  obtain ⟨T, _, j, hj, y, hy, hiso⟩ := actualGenericStalkNormalization_smoothAffine_isIso p hs'
  let _ : IsOpenImmersion j := hj
  let _ : IsReduced (Spec (CommRingCat.of T)) := isReduced_of_isOpenImmersion j
  let _ : _root_.IsReduced T := (affine_isReduced_iff (CommRingCat.of T)).mp inferInstance
  let _ : IsLocallyNoetherian (Spec (CommRingCat.of T)) := LocallyOfFiniteType.isLocallyNoetherian j
  let _ : IsNoetherianRing T := (isLocallyNoetherian_Spec (R := CommRingCat.of T)).mp inferInstance
  let r := Spec.preimage j
  let _ : Algebra (A (X := X) (U := U)) T := r.hom.toAlgebra
  have hr : chart (X := X) (U := U) T = j := Spec.map_preimage _
  have hr' : Spec.map r = j := Spec.map_preimage _
  let _ : Algebra.Etale (A (X := X) (U := U)) T :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mp (show Etale (Spec.map r) from
      hr' ▸ inferInstanceAs (Etale j))
  refine ⟨T, inferInstance, inferInstance, inferInstance, y, ?_, ?_⟩
  · rwa [hr]
  · rw [hr]
    let nA := (actualGenericStalkCoproductMap (Spec (A (X := X) (U := U)))).fromNormalization
    let _ : IsIso (pullback.snd nA j) := hiso
    let _ : IsIso (actualAffineTotalQuotientMap T).fromNormalization := by
      rw [← actualGenericStalkNormalization_affinePullbackIso_over T j]
      infer_instance
    have hv := actualGenericStalkNormalization_affinePullbackIso_over T (j ≫ i hU)
    let _ : IsIso ((actualGenericStalkNormalization_affinePullbackIso T (j ≫ i hU)).hom ≫
        pullback.snd (f (X := X)) (j ≫ i hU)) :=
      hv ▸ inferInstanceAs (IsIso (actualAffineTotalQuotientMap T).fromNormalization)
    exact IsIso.of_isIso_comp_left
      (actualGenericStalkNormalization_affinePullbackIso T (j ≫ i hU)).hom _

omit [LocallyOfFiniteType q] in
private theorem smoothModelSections (T : Type) [CommRing T] [Algebra Γ(X, U) T]
    (hIso : IsIso (pullback.snd (f (X := X)) (chart (X := X) (U := U) T ≫ i hU))) :
    ∃ M : ActualConductorOpenSpecChart (a q) (b q) (f (X := X)) (g q) (h q) (V := U) T,
      IsPullback M.f'.appTop M.g'.appTop M.a'.appTop M.b'.appTop := by
  let e := chart (X := X) (U := U) T ≫ i hU
  let HN := IsPullback.of_hasPullback (f (X := X)) e
  let HD := IsPullback.of_hasPullback (g q) e
  let fc := pullback.snd (f (X := X)) e
  let gc := pullback.snd (g q) e
  let HC := IsPullback.of_hasPullback fc gc
  obtain ⟨w, HW, ha, hb⟩ := combineConductorPullbacks HN HD HC
  let M := actualConductorOpenSpecChartOfGlobal (a q) (b q) (f (X := X)) (g q) (h q) hU T
    (pullback.fst fc gc) (pullback.snd fc gc) fc gc (pullback.fst (f (X := X)) e)
    (pullback.fst (g q) e) w HN HD HW ha hb HC.w
  let _ : IsIso fc := hIso
  let _ : IsIso (pullback.snd fc gc) := inferInstance
  refine ⟨M, ?_⟩
  change IsPullback fc.appTop gc.appTop (pullback.fst fc gc).appTop (pullback.snd fc gc).appTop
  let _ : IsIso fc.appTop := inferInstanceAs (IsIso (Scheme.Γ.map fc.op))
  let _ : IsIso (pullback.snd fc gc).appTop :=
    inferInstanceAs (IsIso (Scheme.Γ.map (pullback.snd fc gc).op))
  refine IsPullback.of_horiz_isIso ⟨?_⟩
  exact congrArg (fun kv : pullback fc gc ⟶ Spec (CommRingCat.of T) ↦ kv.appTop) HC.w

private local instance : Algebra (CoordinateRing K) K := (nodeResidue K).toRingHom.toAlgebra
private local instance : Algebra (CoordinateRing K) (BranchProduct K) := branchProductAlgebra K
private local instance (priority := 2000) : Module (CoordinateRing K) (BranchProduct K) :=
  Algebra.toModule

set_option maxHeartbeats 2800000 in
-- Use the exact normalized branch rings and the exact reduced original singular chart.
private theorem nodalModelSections {z : X} (c : ActualAffineNodeConductorChart q (i hU) z) :
    ∃ M : ActualConductorOpenSpecChart (a q) (b q) (f (X := X)) (g q) (h q) (V := U) c.T,
      IsPullback M.f'.appTop M.g'.appTop M.a'.appTop M.b'.appTop := by
  let A₀ := Γ(X, U)
  let _ : _root_.IsReduced A₀ := inferInstanceAs (_root_.IsReduced Γ(X, U))
  let _ : IsNoetherianRing A₀ := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let T := c.T
  let B := T ⊗[CoordinateRing K] BranchProduct K
  let C := T ⊗[CoordinateRing K] K
  let e := chart (X := X) (U := U) T ≫ i hU
  let en := Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing K) T))
  let _ : Etale (chart (X := X) (U := U) T) := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    (RingHom.etale_algebraMap.mpr inferInstance)
  let _ : Etale e := inferInstanceAs (Etale (chart (X := X) (U := U) T ≫ i hU))
  let _ : Etale en := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    (RingHom.etale_algebraMap.mpr inferInstance)
  let fc := Spec.map (CommRingCat.ofHom (algebraMap T B))
  let gc := Spec.map (CommRingCat.ofHom (algebraMap T C))
  let HN₀ := actualGenericStalkNormalization_affineEtaleIsPullback A₀ (i hU) T
  let EN := actualAffineEtaleNode_absNormalizationIso K T
  let n := EN.inv ≫ HN₀.isoPullback.hom ≫ pullback.fst (f (X := X)) e
  have heN : EN.inv ≫ (actualAffineTotalQuotientMap T).fromNormalization = fc := by
    rw [← actualAffineEtaleNode_absNormalizationIso_over K T, Iso.inv_hom_id_assoc]
  have HN : IsPullback n fc (f (X := X)) e := by
    apply HN₀.of_iso' EN.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    · rw [Iso.refl_hom, Category.comp_id]
      exact congrArg (EN.inv ≫ ·) HN₀.isoPullback_hom_fst.symm
    · simpa only [Iso.symm_hom, Iso.refl_hom, Category.comp_id] using heN
    · simp
    · rfl
  let ED₀ := actualNodalSingular_etaleNodeOriginIso q e en c.ground_square
  let ED := (pullbackSpecIso (CoordinateRing K) T K).symm ≪≫ ED₀.symm
  let d := ED.hom ≫ pullback.snd e (g q)
  have heD₀ : ED₀.inv ≫ pullback.fst e (g q) = pullback.fst en (nodeOriginSection K) := by
    rw [← actualNodalSingular_etaleNodeOriginIso_over q e en c.ground_square, Iso.inv_hom_id_assoc]
  have heD : ED.hom ≫ pullback.fst e (g q) = gc := by
    change ((pullbackSpecIso (CoordinateRing K) T K).inv ≫ ED₀.inv) ≫ _ = _
    rw [Category.assoc, heD₀]
    exact pullbackSpecIso_inv_fst' (CoordinateRing K) T K
  have HD : IsPullback d gc (g q) e := by
    refine (IsPullback.of_iso_pullback ⟨?_⟩ ED heD rfl).flip
    rw [Category.assoc, ← pullback.condition]
    exact (congrArg (· ≫ e) heD).symm.trans (Category.assoc _ _ _)
  let ρ := ((actualFlatNodeNormalization_eval K T false).prod
    (actualFlatNodeNormalization_eval K T true)).toRingHom
  let Δ := (RingHom.id C).prod (RingHom.id C)
  let ac := Spec.map (CommRingCat.ofHom ρ)
  let bc := Spec.map (CommRingCat.ofHom Δ)
  let HC := actualFlatNodeConductor_isPullback K T
  obtain ⟨w, HW, ha, hb⟩ := combineConductorPullbacks HN HD HC
  let M := actualConductorOpenSpecChartOfGlobal (a q) (b q) (f (X := X)) (g q) (h q) hU T
    ac bc fc gc n d w HN HD HW ha hb HC.w
  exact ⟨M, actualAffineSpecSections_isPullback (actualFlatNodeConductor_isRingPullback K T)⟩

set_option maxHeartbeats 3000000 in
-- The original affine cover is checked by genuine smooth neighbourhoods and true common étale nodes.
/-- The actual conductor of the original normalized nodal curve has
the genuine structure section pullback over every original open. -/
theorem actualNodalNormalizedConductor_sectionPullback (hNodal : AtWorstNodal q) :
    ActualConductorSectionPullback (a q) (b q) (f (X := X)) (g q) (h q) := by
  apply actualConductorSectionPullback_of_affine (a q) (b q) (f (X := X)) (g q) (h q)
  intro V hV
  let f := f (X := X)
  let g := g q
  let a := a q
  let b := b q
  have w : a ≫ f = b ≫ g := h q
  have hP : IsPullback (f.app V) (g.app V) (a.appLE (f ⁻¹ᵁ V) ((a ≫ f) ⁻¹ᵁ V) le_rfl)
      (b.appLE (g ⁻¹ᵁ V) ((a ≫ f) ⁻¹ᵁ V) (by rw [w]; exact le_rfl)) := by
    apply actualConductorOpenSectionPullback_of_etaleModels a b f g w (U := V)
    intro x
    rcases hNodal (i hV x) with hs | hn
    · obtain ⟨T, _, _, _, y, hy, hT⟩ := smoothNormalizedChartExists q hV x hs
      obtain ⟨M, hM⟩ := smoothModelSections q hV T hT
      exact ⟨T, inferInstance, inferInstance, inferInstance, y, M, hy, hM⟩
    · obtain ⟨c⟩ := hn
      obtain ⟨C⟩ := actualAffineNodeConductorChart_exists q (i hV) c ⟨x, rfl⟩
      obtain ⟨M, hM⟩ := nodalModelSections q hV C
      have hy : chart (X := X) (U := V) C.T C.point = x :=
        (i hV).isOpenEmbedding.injective C.point_curve
      exact ⟨C.T, inferInstance, inferInstance, inferInstance, C.point, M, hy, hM⟩
  have ha : a.appLE (f ⁻¹ᵁ V) ((a ≫ f) ⁻¹ᵁ V) le_rfl = a.app (f ⁻¹ᵁ V) := a.appLE_eq_app
  change IsPullback (f.app V) (g.app V) (a.app (f ⁻¹ᵁ V))
    (b.appLE (g ⁻¹ᵁ V) ((a ≫ f) ⁻¹ᵁ V) (by rw [w]; exact le_rfl))
  rwa [ha] at hP

end WP.AlgebraicGeometry.MarkedCurves
