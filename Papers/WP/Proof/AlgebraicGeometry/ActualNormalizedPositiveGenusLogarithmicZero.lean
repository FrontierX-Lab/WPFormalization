import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedSpecialDivisorLogarithmicDimension
import Papers.WP.Proof.AlgebraicGeometry.ActualTwistedLineSectionFromModuleMap

/-! Every positive-genus stable normalized component supplies a
genuine nonzero logarithmic section with an actual rational zero. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X : Scheme.{0}}
  [IsReduced X] [IsNoetherian X] (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
  {m n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X)
  (s : Fin m → (Spec (CommRingCat.of K) ⟶ X)) (j : Fin (n + 1))

private abbrev N := actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))
private abbrev r := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j)) ≫
  actualReducedCurveComponentι (e j) ≫ q
private abbrev d (hMark : ∀ k, s k ≫ q = 𝟙 _) :=
  actualNormalizedComponentSpecialDivisorι q e s j hMark

set_option maxRecDepth 2400 in
set_option maxHeartbeats 1800000 in
-- The genuine zero of a canonical section or the actual divisor inclusion is preserved in the twist.
/-- A nonzero canonical section gives a nonzero genuine logarithmic
section with a zero at the original point if the original section or
the original branch-and-mark inclusion vanishes there. -/
theorem exists_actualNormalizedLogarithmicSection_fromCanonicalWithZero
    (hMark : ∀ k, s k ≫ q = 𝟙 _) (hNodal : AtWorstNodal q)
    (hDim : topologicalKrullDim X ≤ 1)
    (p : Spec (CommRingCat.of K) ⟶ N e j) :
    let _ := actualNormalizedComponent_isSeparated q e j hNodal
    let A := actualNormalizedComponentCanonicalModuleFrame q e j hNodal
    let M := actualCanonicalModuleAtlasLine A
    let L := homSheaf (N e j) (ideal (d q e s j hMark)) M
    ∀ t : unit (N e j) ⟶ M, t ≠ 0 →
      ((Scheme.Modules.pullback p).map (inclusion (d q e s j hMark)) = 0 ∨
        (Scheme.Modules.pullback p).map t = 0) →
        ∃ z : unit (N e j) ⟶ L, z ≠ 0 ∧ (Scheme.Modules.pullback p).map z = 0 := by
  let _ := actualNormalizedComponent_isSeparated q e j hNodal
  let A := actualNormalizedComponentCanonicalModuleFrame q e j hNodal
  let M := actualCanonicalModuleAtlasLine A
  let δ := d q e s j hMark
  let I := ideal δ
  let P := actualNormalizedComponentPrestableFieldFibre q e j hNodal
  let _ : IsProper (r q e j) := P.proper
  let _ : Finite ↥(actualNormalizedComponentSpecialDivisor q e s j hMark) :=
    actualNormalizedComponentSpecialDivisor_finite q e s j hMark hNodal hDim
  change ∀ t : unit (N e j) ⟶ M, t ≠ 0 →
    ((Scheme.Modules.pullback p).map (inclusion δ) = 0 ∨
      (Scheme.Modules.pullback p).map t = 0) →
    ∃ z : unit (N e j) ⟶ homSheaf (N e j) I M, z ≠ 0 ∧ (Scheme.Modules.pullback p).map z = 0
  intro t ht hz
  let U (x : N e j) := (A x).originalOpen
  have hU : iSup U = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, (A x).originalOpen_mem⟩
  let a (x : N e j) : unit (U x).toScheme ≅ (Scheme.Modules.pullback (U x).ι).obj M :=
    (actualCanonicalModuleAtlasLine_frame A x).symm ≪≫
      (Scheme.Modules.restrictFunctorIsoPullback (U x).ι).app M
  have ht' := (actualFiniteClosedCurveTwist_section_nonzero_and_vanishes
    (r q e j) δ P.dimension U hU a t ht).1
  choose V hV F using actualNormalizedComponentSpecialDivisorIdeal_rankOneFrames q e s j
    hMark hNodal hDim
  let W (x : N e j) := (V x).val
  have hW : iSup W = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, hV x⟩
  exact ⟨actualTwistedLineSectionFromModuleMap (inclusion δ) t,
    actualTwistedLineSectionFromModuleMap_nonzero _ _ ht',
    actualTwistedLineSectionFromModuleMap_pullback_zero p (inclusion δ) t W hW
      (fun x ↦ (F x).some) hz⟩

set_option maxRecDepth 2400 in
set_option maxHeartbeats 1750000 in
-- The native genus bound gives a canonical zero on the exact original rational fibre.
/-- In normalized genus at least two there is a genuine logarithmic
section with an actual zero at any prescribed original rational
point, including when the original special divisor is empty. -/
theorem exists_actualNormalizedLogarithmicSection_zeroAtRationalPoint_of_genus_ge_two
    (hMark : ∀ k, s k ≫ q = 𝟙 _) (hNodal : AtWorstNodal q)
    (hDim : topologicalKrullDim X ≤ 1)
    (hG : 2 ≤ Module.finrank K (nativeStructureCohomology (r q e j) 1))
    (p : Spec (CommRingCat.of K) ⟶ N e j) (hp : p ≫ r q e j = 𝟙 _) :
    let _ := actualNormalizedComponent_isSeparated q e j hNodal
    let A := actualNormalizedComponentCanonicalModuleFrame q e j hNodal
    let L := homSheaf (N e j) (ideal (d q e s j hMark)) (actualCanonicalModuleAtlasLine A)
    ∃ t : unit (N e j) ⟶ L, t ≠ 0 ∧ (Scheme.Modules.pullback p).map t = 0 := by
  let _ := actualNormalizedComponent_isSeparated q e j hNodal
  let P := actualNormalizedComponentPrestableFieldFibre q e j hNodal
  let A := actualNormalizedComponentCanonicalModuleFrame q e j hNodal
  let M := actualCanonicalModuleAtlasLine A
  let x := p (IsLocalRing.closedPoint K)
  let E := actualLocalUnitFrame_rationalFibre M (A x).originalOpen
    (actualCanonicalModuleAtlasLine_frame A x) p (A x).originalOpen_mem
  have hg : 2 ≤ Module.finrank K
      (((affineGroundModuleSheafFunctor (r q e j)).obj M).obj.obj (op ⊤)) := by
    rw [show M = actualCanonicalModuleAtlasLine A from rfl,
      actualPrestableCanonicalGlobalSections_finrank (r q e j) P A]
    exact hG
  obtain ⟨t, ht, hz⟩ := exists_actualFramedLine_nonzeroSection_zeroAtRationalPoint
    (r q e j) M p hp E hg
  exact exists_actualNormalizedLogarithmicSection_fromCanonicalWithZero q e s j hMark hNodal hDim
    p t ht (Or.inr hz)

set_option maxRecDepth 2400 in
set_option maxHeartbeats 1750000 in
-- A genuine nonzero canonical section on the normalized component is tested on its actual boundary.
/-- In positive normalized genus, the genuine logarithmic line has
a nonzero section vanishing at a specified actual special point. -/
theorem exists_actualNormalizedLogarithmicSection_zeroAtSpecialPoint_of_positive_genus
    (hMark : ∀ k, s k ≫ q = 𝟙 _) (hNodal : AtWorstNodal q)
    (hDim : topologicalKrullDim X ≤ 1)
    (hG : 0 < Module.finrank K (nativeStructureCohomology (r q e j) 1))
    (p : Spec (CommRingCat.of K) ⟶ N e j) (hp : p ∈ originalNormalizedSpecialPoints q e s j) :
    let _ := actualNormalizedComponent_isSeparated q e j hNodal
    let A := actualNormalizedComponentCanonicalModuleFrame q e j hNodal
    let L := homSheaf (N e j) (ideal (d q e s j hMark)) (actualCanonicalModuleAtlasLine A)
    ∃ t : unit (N e j) ⟶ L, t ≠ 0 ∧ (Scheme.Modules.pullback p).map t = 0 := by
  let _ := actualNormalizedComponent_isSeparated q e j hNodal
  let P := actualNormalizedComponentPrestableFieldFibre q e j hNodal
  let A := actualNormalizedComponentCanonicalModuleFrame q e j hNodal
  let M := actualCanonicalModuleAtlasLine A
  let F := (affineGroundModuleSheafFunctor (r q e j)).obj M
  have hg : 0 < Module.finrank K (F.obj.obj (op ⊤)) := by
    change 0 < Module.finrank K (((affineGroundModuleSheafFunctor (r q e j)).obj
      (actualCanonicalModuleAtlasLine A)).obj.obj (op ⊤))
    rw [actualPrestableCanonicalGlobalSections_finrank (r q e j) P A]
    exact hG
  obtain ⟨a, ha⟩ : ∃ a : F.obj.obj (op ⊤), a ≠ 0 := by
    by_contra! h
    let _ : Subsingleton (F.obj.obj (op ⊤)) := ⟨fun a b ↦ (h a).trans (h b).symm⟩
    exact (not_lt_of_ge (Module.finrank_zero_of_subsingleton.le)) hg
  let E := actualGlobalUnitSectionEquiv M
  let t : unit (N e j) ⟶ M := E.symm a
  have ht : t ≠ 0 := by
    intro h
    apply ha
    rw [← E.apply_symm_apply a, ← show t = E.symm a from rfl, h]
    rfl
  obtain ⟨w, hw⟩ :=
    (originalNormalizedSpecialPoints_iff_factors_specialDivisor q e s j hMark p hp.1).mp hp
  have hZero :
      (Scheme.Modules.pullback p).map (inclusion (d q e s j hMark)) = 0 := by
    rw [← hw]
    simpa only [Category.comp_id] using actualClosedDivisorTwist_section_pullback_zero
      (d q e s j hMark) w (𝟙 (unit (N e j)))
  exact exists_actualNormalizedLogarithmicSection_fromCanonicalWithZero q e s j hMark hNodal hDim
    p t ht (Or.inl hZero)

/-- A genuine rational point and nonzero line section whose actual
pullback to that point is zero. -/
structure ActualLineRationalZero {K : Type} [Field K] {Y : Scheme.{0}}
    (q : Y ⟶ Spec (CommRingCat.of K)) (L : Y.Modules) where
  point : Spec (CommRingCat.of K) ⟶ Y
  point_over : point ≫ q = 𝟙 _
  value : unit Y ⟶ L
  value_ne_zero : value ≠ 0
  value_pullback_zero : (Scheme.Modules.pullback point).map value = 0

set_option maxRecDepth 2500 in
set_option maxHeartbeats 1800000 in
-- Use the native genus and the original connected stable branch-and-mark conditions separately.
/-- Every true normalized component of an original stable marked
field fibre supplies a nonzero logarithmic section on its actual
branch-and-mark twist with a genuine rational zero. -/
theorem exists_actualStableNormalizedLogarithmicSection_withRationalZero
    [PreconnectedSpace X] [Finite (MarkedFamilyIso q q s s)]
    (hMark : ∀ k, s k ≫ q = 𝟙 _) (hNodal : AtWorstNodal q)
    (hDim : topologicalKrullDim X ≤ 1)
    {g : ℕ} (hRange : 2 < 2 * g + m)
    (hGenus : Module.finrank K (nativeStructureCohomology q 1) = g) :
    let _ := actualNormalizedComponent_isSeparated q e j hNodal
    let A := actualNormalizedComponentCanonicalModuleFrame q e j hNodal
    let L := homSheaf (N e j) (ideal (d q e s j hMark)) (actualCanonicalModuleAtlasLine A)
    Nonempty (ActualLineRationalZero (r q e j) L) := by
  let _ := actualNormalizedComponent_isSeparated q e j hNodal
  let A := actualNormalizedComponentCanonicalModuleFrame q e j hNodal
  let L := homSheaf (N e j) (ideal (d q e s j hMark)) (actualCanonicalModuleAtlasLine A)
  change Nonempty (ActualLineRationalZero (r q e j) L)
  let P := actualNormalizedComponentPrestableFieldFibre q e j hNodal
  let _ : IsProper (r q e j) := P.proper
  let _ : JacobsonSpace ↥(N e j) := LocallyOfFiniteType.jacobsonSpace (r q e j)
  obtain ⟨x, _, hx⟩ := nonempty_inter_closedPoints (Z := Set.univ (α := N e j))
    Set.univ_nonempty isClosed_univ.isLocallyClosed
  let p := pointOfClosedPoint (r q e j) x hx
  have hp : p ≫ r q e j = 𝟙 _ := pointOfClosedPoint_comp (r q e j) x hx
  let h := Module.finrank K (nativeStructureCohomology (r q e j) 1)
  by_cases hZero : h = 0
  · obtain ⟨t, ht, hz⟩ :=
      exists_actualStableGenusZeroNormalizedLogarithmicSection_zeroAtRationalPoint
        q e s j hMark hNodal hDim hRange hGenus hZero p hp
    exact ⟨⟨p, hp, t, ht, hz⟩⟩
  by_cases hOne : h = 1
  · let v := Sigma.ι (N e) j ≫ actualReducedCurveComponentNormalizationMap e
    have hv : v ≫ q = r q e j := by
      change ((Sigma.ι (N e) j ≫ actualReducedCurveComponentNormalizationMap e) ≫ q) = _
      rw [actualReducedCurveComponentNormalizationMap, Sigma.ι_comp_desc, Category.assoc]
    have hvOne : Module.finrank K (nativeStructureCohomology (v ≫ q) 1) = 1 := by
      rw [hv]
      exact hOne
    have hSpecial : (originalNormalizedSpecialPoints q e s j).Nonempty :=
      originalNormalizedSpecialPoints_nonempty_of_genus_one q e s hNodal hDim j hMark
        hRange hGenus hvOne
    obtain ⟨z, hz⟩ := hSpecial
    have hg : 0 < h := by omega
    have hzOver : z ≫ v ≫ q = 𝟙 _ := hz.1
    rw [hv] at hzOver
    obtain ⟨t, ht, htz⟩ :=
      exists_actualNormalizedLogarithmicSection_zeroAtSpecialPoint_of_positive_genus
        q e s j hMark hNodal hDim hg z hz
    exact ⟨⟨z, hzOver, t, ht, htz⟩⟩
  have hTwo : 2 ≤ h := by omega
  obtain ⟨t, ht, hz⟩ :=
    exists_actualNormalizedLogarithmicSection_zeroAtRationalPoint_of_genus_ge_two
      q e s j hMark hNodal hDim hTwo p hp
  exact ⟨⟨p, hp, t, ht, hz⟩⟩

end WP.AlgebraicGeometry.MarkedCurves
