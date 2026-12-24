import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedPositiveGenusLogarithmicZero
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedComponentConductorLine

/-! Original normalized components disjoint from all the markings have
only the conductor in their special divisor. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

private def idealIso_of_sourceIso {D E Z : Scheme.{0}} (a : D ≅ E) (d : E ⟶ Z) :
    ideal d ≅ ideal (a.hom ≫ d) := by
  letI : IsIso (evaluation a.hom) := by
    apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
    intro U
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    exact ConcreteCategory.bijective_of_isIso (a.hom.app U)
  let E₀ := (Scheme.Modules.pushforward d).mapIso (asIso (evaluation a.hom)) ≪≫
    (Scheme.Modules.pushforwardComp a.hom d).app (unit D)
  have h : evaluation d ≫ E₀.hom = evaluation (a.hom ≫ d) := by
    apply Scheme.Modules.hom_ext
    intro U
    ext x
    simp only [E₀, Iso.trans_hom, Scheme.Modules.Hom.comp_app]
    rfl
  exact kernel.mapIso (evaluation d) (evaluation (a.hom ≫ d)) (Iso.refl _) E₀
    (h.trans (Category.id_comp _).symm)

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X : Scheme.{0}}
    [IsReduced X] [IsNoetherian X] (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
    {m n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X)
    (s : Fin m → (Spec (CommRingCat.of K) ⟶ X)) (j : Fin (n + 1))

private abbrev N := actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))
private abbrev r := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j)) ≫
  actualReducedCurveComponentι (e j) ≫ q
private abbrev μ := Sigma.ι
    (fun k => actualIntegralSchemeNormalization (actualReducedCurveComponent (e k))) j ≫
  actualReducedCurveComponentNormalizationMap e
private abbrev c := actualNormalizedComponentConductorι q e j
private abbrev d (hs : ∀ k, s k ≫ q = 𝟙 _) := actualNormalizedComponentSpecialDivisorι q e s j hs

set_option maxRecDepth 3600 in
set_option maxHeartbeats 4700000 in
-- The only removed summands of the original special locus are the empty marked pullbacks.
omit [IsAlgClosed K] in
/-- On an original normalized component disjoint from the markings, the
original special-divisor ideal module is that of its conductor. -/
theorem exists_actualNormalizedUnmarkedComponent_specialIdealIso
    (hs : ∀ k, s k ≫ q = 𝟙 _) (hNodal : AtWorstNodal q)
    (hDisjoint : ∀ k, Disjoint (Set.range (μ e j)) (Set.range (s k))) :
    Nonempty (ideal (c q e j) ≅ ideal (d q e s j hs)) := by
  let _ := actualNormalizedComponentConductor_isReduced q e j hNodal
  let _ := actualNormalizedComponentSpecialDivisor_isReduced q e s j hs
  have hRange : Set.range (d q e s j hs) = Set.range (c q e j) := by
    change Set.range (Scheme.IdealSheafData.vanishingIdeal
      (actualNormalizedComponentSpecialLocus q e s j hs)).subschemeι = _
    rw [Scheme.IdealSheafData.range_subschemeι]
    change Set.range (c q e j) ∪
      (⋃ k, Set.range (pullback.fst (μ e j) (s k))) = Set.range (c q e j)
    apply Set.union_eq_left.mpr
    intro z hz
    obtain ⟨k, w, rfl⟩ := Set.mem_iUnion.mp hz
    have hEq : μ e j (pullback.fst (μ e j) (s k) w) = s k (pullback.snd (μ e j) (s k) w) :=
      congrArg (fun f : pullback (μ e j) (s k) ⟶ X => f w) pullback.condition
    exact ((Set.disjoint_left.mp (hDisjoint k)) (Set.mem_range_self _) ⟨_, hEq.symm⟩).elim
  obtain ⟨E, hE⟩ := reducedClosedImmersion_exists_iso_of_range_eq (d q e s j hs) (c q e j) hRange
  exact ⟨hE ▸ idealIso_of_sourceIso E (c q e j)⟩

set_option maxRecDepth 3900 in
set_option maxHeartbeats 5400000 in
-- Read the old stable logarithmic zero on the same unmarked normalized conductor line.
/-- A component where the original markings are absent inherits a
genuine rational zero of its canonical conductor twist from original stability. -/
theorem exists_actualNormalizedUnmarkedComponent_canonicalRationalZero
    [PreconnectedSpace X] [Finite (MarkedFamilyIso q q s s)]
    (hs : ∀ k, s k ≫ q = 𝟙 _) (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1)
    {g : ℕ} (hRange : 2 < 2 * g + m) (hGenus : Module.finrank K (nativeStructureCohomology q 1) = g)
    (hDisjoint : ∀ k, Disjoint (Set.range (μ e j)) (Set.range (s k))) :
    letI := actualNormalizedComponent_isSeparated q e j hNodal
    let A := actualNormalizedComponentCanonicalModuleFrame q e j hNodal
    Nonempty (ActualLineRationalZero (r q e j)
      (actualNormalizedComponentConductorTwist q e j (actualCanonicalModuleAtlasLine A))) := by
  let _ := actualNormalizedComponent_isSeparated q e j hNodal
  let A := actualNormalizedComponentCanonicalModuleFrame q e j hNodal
  let M := actualCanonicalModuleAtlasLine A
  obtain ⟨I⟩ := exists_actualNormalizedUnmarkedComponent_specialIdealIso q e s j hs hNodal hDisjoint
  obtain ⟨z⟩ := exists_actualStableNormalizedLogarithmicSection_withRationalZero
    q e s j hs hNodal hDim hRange hGenus
  let E : homSheaf (N e j) (ideal (d q e s j hs)) M ≅
      actualNormalizedComponentConductorTwist q e j M :=
    WP.Geometry.ModuleHomSheaf.Pullback.homIso (N e j) I.symm (Iso.refl M)
  let t := z.value ≫ E.hom
  have ht : t ≠ 0 := by
    intro he
    apply z.value_ne_zero
    apply (cancel_mono E.hom).mp
    calc
      z.value ≫ E.hom = 0 := he
      _ = 0 ≫ E.hom := by simp
  have hz : (Scheme.Modules.pullback z.point).map t = 0 := by
    rw [show t = z.value ≫ E.hom from rfl, Functor.map_comp, z.value_pullback_zero, zero_comp]
  exact ⟨⟨z.point, z.point_over, t, ht, hz⟩⟩

end WP.AlgebraicGeometry.MarkedCurves
