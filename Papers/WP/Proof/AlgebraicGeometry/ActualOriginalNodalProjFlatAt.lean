import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSectionAugmentation
import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeMarkedClosedPointChart
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineRelativeMarkedNodeRingChart
import Papers.WP.Proof.AlgebraicGeometry.ActualCommonNodalAffineFlatChart
import Papers.WP.Proof.AlgebraicGeometry.ActualIdealDualProjEtaleChartGeometry

/-! Actual flat source charts of the original expansion above the nodal closed marking. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable TensorProduct
open WP.AlgebraicGeometry.UniversalSmoothing
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves

local instance actualNodalProjLocalRing {B : Type} [CommRing B] (u w : B) : CommRing (OriginalRing u w) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing B (u * w)))

variable {X Y : Scheme.{0}} [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
  [IsAffineHom (pullback.diagonal (terminal.from X))]
  (f : X ⟶ Y) [Flat f] [LocallyOfFiniteType f] (σ : Y ⟶ X) [IsClosedImmersion σ]
  (hσ : σ ≫ f = 𝟙 Y) (U : X.affineOpens) (hU : U.val ≤ f ⁻¹ᵁ (σ ⁻¹ᵁ U.val))

private abbrev W := σ ⁻¹ᵁ U.val
private abbrev A := Γ(X, U.val)
private abbrev R := Γ(Y, W σ U)
private abbrev hW := U.property.preimage σ
private abbrev fU := Spec.map (f.appLE (W σ U) U.val hU)
private abbrev σU := Spec.map (σ.app U.val)
private abbrev c := actualIdealDualRelativeProj_toBase σ.ker

include hσ in
/-- Above the original nodal point of its own closed fibre, the literal global
marking-ideal expansion has an actual étale node chart through each point. -/
theorem actualOriginalNodalProj_etaleContractionChartAtClosedFibre
    (m : Ideal (R σ U)) [m.IsMaximal] :
    let K := R σ U ⧸ m
    letI : Field K := Ideal.Quotient.field m
    let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk m))
    let s : Spec (R σ U) := ⟨m, inferInstance⟩
    ∀ (x : ↥(pullback i (fU f σ U hU))), NodeNeighbourhood (pullback.fst i (fU f σ U hU)) x →
      pullback.snd i (fU f σ U hU) x = σU σ U s →
      ∀ (z : actualIdealDualRelativeProj σ.ker), c σ z = σ ((hW σ U).fromSpec s) →
        Nonempty (ActualExpandedNodalContractionChart (c σ) f z) := by
  intro K i s x hxNode hx z hz
  let : Field K := Ideal.Quotient.field m
  let : IsNoetherianRing (R σ U) := IsLocallyNoetherian.component_noetherian ⟨W σ U, hW σ U⟩
  let : IsNoetherianRing (A U) := IsLocallyNoetherian.component_noetherian U
  let : Flat (fU f σ U hU) := (HasRingHomProperty.Spec_iff (P := @Flat)).mpr
    (f.flat_appLE (hW σ U) U.property hU)
  let : LocallyOfFiniteType (fU f σ U hU) := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (f.finiteType_appLE (hW σ U) U.property hU)
  let : Algebra (R σ U) (A U) := actualAffineSectionAlgebra f σ U hU
  let ε := actualAffineSectionAugmentation f σ U hU hσ
  have hσU : σU σ U ≫ fU f σ U hU = 𝟙 _ := by
    change Spec.map (CommRingCat.ofHom ε.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (R σ U) (A U))) = 𝟙 _
    rw [← Spec.map_comp, ← Spec.map_id]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext ε.commutes))
  obtain ⟨B, v, t, hv, ht, Z, l, τ, u, w, n, hl, hn, hBase, hMark, hOrig⟩ :=
    actualRelativeMarkedStandardNodeChart_of_closedFibreNode (fU f σ U hU) (σU σ U) hσU m x hxNode s hx
  let : Etale v := hv
  let : Etale l := hl
  let : Etale n := hn
  obtain ⟨D, C, ρ, γ, t', hρ, ht', a, b, r, j, k, hj, hk, hLeft, hRight⟩ :=
    actualAffineRelativeMarkedNodeRingChart_exists ε v t l τ u w n hBase hMark hOrig
  let : Algebra (R σ U) D := ρ.toAlgebra
  let : Algebra D C := γ.toAlgebra
  let : Algebra.Etale (R σ U) D := hρ
  let H := D ⊗[R σ U] A U
  let : IsNoetherianRing (A U ⊗[R σ U] D) := Algebra.FiniteType.isNoetherianRing (A U) _
  let : IsNoetherianRing H := isNoetherianRing_of_ringEquiv _ (Algebra.TensorProduct.comm _ _ _).toRingEquiv
  let : Algebra H C := j.toRingHom.toAlgebra
  let : Algebra.Etale H C := hj
  let : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing H C
  obtain ⟨T, _, _, α, β, δ, _, hα, hβ, hGround, hDelta, hIdeal⟩ :=
    actualCommonNodalAffineChart_exists ε a b r j k hj hk hLeft hRight
  let : Algebra (A U) T := α.toAlgebra
  let : Algebra.Etale (A U) T := hα hρ
  let : Algebra (OriginalRing a b) T := β.toRingHom.toAlgebra
  let : Algebra.Etale (OriginalRing a b) T := hβ
  let v' := Spec.map (CommRingCat.ofHom ρ) ≫ (hW σ U).fromSpec
  let u' := Spec.map (CommRingCat.ofHom α) ≫ U.property.fromSpec
  let n' := Spec.map (CommRingCat.ofHom β.toRingHom)
  let t'' := Spec.map (CommRingCat.ofHom δ.toRingHom) t'
  have hv' : Etale (Spec.map (CommRingCat.ofHom ρ)) := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr hρ
  let : Etale (Spec.map (CommRingCat.ofHom ρ)) := hv'
  let : Etale v' := inferInstanceAs (Etale (Spec.map (CommRingCat.ofHom ρ) ≫ (hW σ U).fromSpec))
  let : Etale n' := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr hβ
  have hNg : n' ≫ relativeAffineNodeProjection (a * b) = Spec.map (CommRingCat.ofHom (algebraMap D T)) := by
    change Spec.map (CommRingCat.ofHom β.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap D (OriginalRing a b))) = _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext β.commutes))
  have hUg : u' ≫ f = Spec.map (CommRingCat.ofHom (algebraMap D T)) ≫ v' := by
    have hU₀ : fU f σ U hU ≫ (hW σ U).fromSpec = U.property.fromSpec ≫ f :=
      (hW σ U).SpecMap_appLE_fromSpec f U.property hU
    change (Spec.map (CommRingCat.ofHom α) ≫ U.property.fromSpec) ≫ f = _
    rw [Category.assoc, ← hU₀, ← Category.assoc, ← Spec.map_comp]
    change Spec.map (CommRingCat.ofHom (α.comp (algebraMap (R σ U) (A U)))) ≫ (hW σ U).fromSpec = _
    rw [hGround]
    change Spec.map (CommRingCat.ofHom ρ ≫ CommRingCat.ofHom (algebraMap D T)) ≫ (hW σ U).fromSpec = _
    rw [Spec.map_comp, Category.assoc]
  have hAt : u' t'' = c σ z := by
    have hAt₀ : Spec.map (CommRingCat.ofHom δ.toRingHom) ≫ u' =
        Spec.map (CommRingCat.ofHom ρ) ≫ (hW σ U).fromSpec ≫ σ := by
      change Spec.map (CommRingCat.ofHom δ.toRingHom) ≫ Spec.map (CommRingCat.ofHom α) ≫ U.property.fromSpec = _
      rw [← Category.assoc, ← Spec.map_comp]
      change Spec.map (CommRingCat.ofHom (δ.toRingHom.comp α)) ≫ U.property.fromSpec = _
      rw [hDelta]
      change Spec.map (CommRingCat.ofHom ε.toRingHom ≫ CommRingCat.ofHom ρ) ≫ U.property.fromSpec = _
      rw [Spec.map_comp, Category.assoc, actualAffineSectionAugmentation_intoOriginal f σ U hU hσ]
    have e := congrArg (fun g : Spec D ⟶ X => g t') hAt₀
    change u' t'' = σ ((hW σ U).fromSpec (Spec.map (CommRingCat.ofHom ρ) t')) at e
    rw [ht', ht, ← hz] at e
    exact e
  have hI : (σ.ker.ideal U).map α = extendedMarkedNodeIdeal a b T := by
    have hε : RingHom.ker ε.toRingHom = σ.ker.ideal U := actualAffineSectionAugmentation_ker f σ U hU hσ
    exact (congrArg (fun I : Ideal (A U) => I.map α) hε.symm).trans hIdeal
  exact actualIdealDualRelativeProj_nodalEtaleContractionChartAt σ.ker U f a b T v' hNg hUg hI z t'' hAt

include hσ in
/-- Above the original nodal point of its own closed fibre, the literal global
marking-ideal expansion has an actual étale node chart through each point. -/
theorem actualOriginalNodalProj_etaleChartAtClosedFibre
    (m : Ideal (R σ U)) [m.IsMaximal] :
    let K := R σ U ⧸ m
    letI : Field K := Ideal.Quotient.field m
    let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk m))
    let s : Spec (R σ U) := ⟨m, inferInstance⟩
    ∀ (x : ↥(pullback i (fU f σ U hU))), NodeNeighbourhood (pullback.fst i (fU f σ U hU)) x →
      pullback.snd i (fU f σ U hU) x = σU σ U s →
      ∀ (z : actualIdealDualRelativeProj σ.ker), c σ z = σ ((hW σ U).fromSpec s) →
        Nonempty (ActualExpandedNodalChart (c σ ≫ f) z) := by
  intro K i s x hxNode hx z hz
  obtain ⟨d⟩ := actualOriginalNodalProj_etaleContractionChartAtClosedFibre f σ hσ U hU m x hxNode hx z hz
  exact ⟨d.toActualExpandedNodalChart⟩

include hσ in
/-- Above the original nodal point of its own closed fibre, the literal global
marking-ideal expansion has a flat source chart through each actual point. -/
theorem actualOriginalNodalProj_flatChartAtClosedFibre
    (m : Ideal (R σ U)) [m.IsMaximal] :
    let K := R σ U ⧸ m
    letI : Field K := Ideal.Quotient.field m
    let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk m))
    let s : Spec (R σ U) := ⟨m, inferInstance⟩
    ∀ (x : ↥(pullback i (fU f σ U hU))), NodeNeighbourhood (pullback.fst i (fU f σ U hU)) x →
      pullback.snd i (fU f σ U hU) x = σU σ U s →
      ∀ (z : actualIdealDualRelativeProj σ.ker), c σ z = σ ((hW σ U).fromSpec s) →
        ∃ (Q : Scheme.{0}) (j : Q ⟶ actualIdealDualRelativeProj σ.ker) (q : Q),
          j q = z ∧ Flat j ∧ Flat (j ≫ c σ ≫ f) := by
  intro K i s x hxNode hx z hz
  obtain ⟨d⟩ := actualOriginalNodalProj_etaleChartAtClosedFibre f σ hσ U hU m x hxNode hx z hz
  let : Etale d.e := d.eEtale
  let : Etale d.v := d.vEtale
  let : Etale d.j := d.jEtale
  let : Flat (expandedEtaleChart_projection d.u d.w d.e) := expandedEtaleChart_projection_flat d.u d.w d.e
  refine ⟨_, d.j, d.point, d.point_eq, inferInstance, ?_⟩
  exact d.projection_eq.symm ▸ inferInstanceAs (Flat (expandedEtaleChart_projection d.u d.w d.e ≫ d.v))

end WP.AlgebraicGeometry.MarkedCurves
