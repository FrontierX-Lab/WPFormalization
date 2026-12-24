import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkExceptionalChartData
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkExceptionalTwoAttachments
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkOriginalGoodFibreComponentCover
import Papers.WP.Proof.AlgebraicGeometry.ActualStableFieldMarkLiftOnComponent

/-! The literal canonical chart of the original geometric family around the
exceptional component has only the two original attachment nodes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable
open WP.Geometry.SectionConormal

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R K : Type} [CommRing R] [Field K] [IsAlgClosed K] [CharZero K] {g : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)
    (y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))

private abbrev X := F.prestable.curve
private abbrev C := (cartesianStableFamily F y).prestable.curve
private abbrev q := (cartesianStableFamily F y).prestable.projection
private abbrev L := actualStableCanonicalModuleLine_arbitraryBase F
private abbrev f := pullback.fst F.prestable.projection y
private abbrev T := F.prestable.geometricFibres K y

variable {m : ℕ} (O : Fin m → (X F).Opens)
    (A : ∀ i, (L F).over (O i) ≅ SheafOfModules.unit ((X F).ringCatSheaf.over (O i)))

private abbrev u (i j : Fin m) : Γ(X F, O i ⊓ O j) := actualOpenFrameTransition O A i j
private abbrev V (i : Fin m) := f F y ⁻¹ᵁ O i
private abbrev v := actualZariskiGluedLine_restrictTransition O (u F O A) (f F y)

variable {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent (C F y)) (j : Fin (n + 1))

private abbrev N (k : Fin (n + 1)) :=
  actualIntegralSchemeNormalization (actualReducedCurveComponent (e k))
private abbrev ν (k : Fin (n + 1)) :=
  actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e k)) ≫
    actualReducedCurveComponentι (e k)

section Geometric

variable [IsReduced (C F y)] [IsNoetherian (C F y)] [IsProper (q F y)]

private abbrev fN := (actualGenericStalkCoproductMap (C F y)).fromNormalization
private abbrev sN := actualNodalSingularι (q F y)
private abbrev a := pullback.fst (fN F y) (sN F y)
private abbrev b := pullback.snd (fN F y) (sN F y)
private abbrev π := actualNormalizationComponentι (q F y) e
private abbrev badBranches := (a F y) ⁻¹' Set.range (π F y e j)

private abbrev HasTwoBranches := Nat.card (originalNormalizedSpecialPoints (q F y) e
  (Fin.elim0 : Fin 0 → (Spec (CommRingCat.of K) ⟶ C F y)) j) = 2

set_option maxRecDepth 5100 in
set_option maxHeartbeats 10800000 in
-- Compare the actual positive powers with the trivial normalized canonical component.
private theorem exists_chart_with_singular_locus
    (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i)) (hRange : 2 < 2 * g)
    (hGenus : Module.finrank K (nativeStructureCohomology (ν F y e j ≫ q F y) 1) = 0)
    (hBranches : HasTwoBranches F y e j)
    (hMark : (cartesianStableFamily F y).prestable.marks 0 (IsLocalRing.closedPoint K) ∈ (e j).val)
    (hDistinct : Set.InjOn (b F y) (badBranches F y e j)) :
    ∃ (d : ℕ) (_ : 0 < d) (t : actualZariskiLinePowerSections (V F y O) (v F y O A) d),
      let U := actualZariskiLinePowerSections_nonvanishing (V F y O) (v F y O A) t
      (π F y e j ≫ fN F y) ⁻¹ᵁ U = ⊤ ∧
      (∀ z : actualNodalSingularScheme (q F y), sN F y z ∈ U ↔
        ∃ w ∈ badBranches F y e j, b F y w = z) ∧
      ∀ k, k ≠ j → IsAffineOpen ((π F y e k ≫ fN F y) ⁻¹ᵁ U) := by
  let _ : (C F y).IsSeparated := ⟨by rw [← terminal.comp_from (q F y)]; infer_instance⟩
  let _ : IsAffineHom (f F y) := MorphismProperty.pullback_fst _ _ (inferInstance : IsAffineHom y)
  have hV : iSup (V F y O) = ⊤ := (f F y).iSup_preimage_eq_top hO
  have hAffV (i : Fin m) : IsAffineOpen (V F y O i) := (hAff i).preimage (f F y)
  let T₀ := T F y
  obtain ⟨hLift, hSmooth⟩ := actualStableFieldMark_lift_on_normalizedComponent
    (cartesianStableFamily F y) 0 (e j) hMark
  have hGood := actualForgetOnlyMarkGeometricCanonical_goodComponent_hasAffinePositiveCover
    F y O A e j hO (by omega) hLift hSmooth
  let bad := π F y e j
  let U := V F y O
  let w := v F y O A
  have huV (i k : Fin m) : IsUnit (w i k) :=
    (actualOpenFrameTransition O A i k).isUnit.map ((f F y).app (O i ⊓ O k)).hom
  let LC := (Scheme.Modules.pullback (f F y)).obj (L F)
  let AC := actualRankOneFrame_pullback O A (f F y) (Iso.refl LC) hO
  have hFrame : (fun i k => (actualOpenFrameTransition U AC i k).val) = w :=
    actualRankOneFrame_pullback_transition O A (f F y) (Iso.refl LC) hO
  let z := bad ≫ fN F y
  let E := Scheme.Modules.pullbackComp z (f F y)
  have hUnit : (Scheme.Modules.pullback z).obj LC ≅ unit (N F y e j) :=
    E.app (L F) ≪≫ actualForgetOnlyMarkBadCanonicalFibre_unitIso F y e j hGenus hBranches
  exact actualNodalLinePower_exists_standardChart_atTrivialComponent (q F y)
    T₀.nodal T₀.dimension.le e j U w hV (fun i => by simpa only [top_inf_eq] using hAffV i)
    (fun i k => by
      let _ : IsSeparated (terminal.from (C F y)) := by
        rw [← terminal.comp_from (q F y)]
        infer_instance
      let _ : IsClosedImmersion (pullback.diagonal (terminal.from (C F y))) := inferInstance
      let hDiagonal : IsAffineHom (pullback.diagonal (terminal.from (C F y))) := inferInstance
      simpa only [top_inf_eq] using @IsAffineOpen.inf (C F y) hDiagonal _ _ (hAffV i) (hAffV k))
    huV hDistinct (by
      intro d
      have h := actualTrivialPullbackLinePower_exists_nonvanishing_top U AC z hV hUnit d
      let Z (i : Fin m) := z ⁻¹ᵁ U i
      let H (r : ∀ i k : Fin m, Γ(C F y, U i ⊓ U k)) : Prop :=
        let v := actualZariskiGluedLine_restrictTransition U r z
        ∃ t : actualZariskiLinePowerSections Z v d,
          actualZariskiLinePowerSections_nonvanishing Z v t = ⊤
      change H (fun i k => (actualOpenFrameTransition U AC i k).val) at h
      change H w
      exact Eq.mp (congrArg H hFrame) h) hGood

private theorem attachment_image {B D : Type} (f : B → D) (c₀ c₁ : B) (z : D) :
    (∃ w ∈ ({c₀, c₁} : Set B), f w = z) ↔ z ∈ ({f c₀, f c₁} : Set D) := by
  constructor
  · rintro ⟨w, hw, he⟩
    rcases Set.mem_insert_iff.mp hw with rfl | hi
    · exact Set.mem_insert_iff.mpr (Or.inl he.symm)
    · obtain rfl := Set.mem_singleton_iff.mp hi
      exact Set.mem_insert_iff.mpr (Or.inr he.symm)
  · intro hz
    rcases Set.mem_insert_iff.mp hz with hz₀ | hz₁
    · exact ⟨c₀, Set.mem_insert _ _, hz₀.symm⟩
    · exact ⟨c₁, Set.mem_insert_of_mem _ rfl, (Set.mem_singleton_iff.mp hz₁).symm⟩

set_option maxRecDepth 5200 in
set_option maxHeartbeats 10500000 in
-- Package the actual affine windows, retaining each original attachment.
private def chartOfAttachments
    (c₀ c₁ d₀ d₁ : actualNodalNormalizedConductor (q F y))
    (hp : badBranches F y e j = {c₀, c₁})
    (hd₀ : d₀ ∉ badBranches F y e j) (hd₁ : d₁ ∉ badBranches F y e j)
    (hb : b F y c₀ ≠ b F y c₁)
    (hFibre₀ : ((b F y) ⁻¹' {b F y c₀}) = {c₀, d₀})
    (hFibre₁ : ((b F y) ⁻¹' {b F y c₁}) = {c₁, d₁})
    (d : ℕ) (hd : 0 < d) (t : actualZariskiLinePowerSections (V F y O) (v F y O A) d)
    (hFull : (π F y e j ≫ fN F y) ⁻¹ᵁ
      actualZariskiLinePowerSections_nonvanishing (V F y O) (v F y O A) t = ⊤)
    (hNodes : ∀ z : actualNodalSingularScheme (q F y),
      sN F y z ∈ actualZariskiLinePowerSections_nonvanishing (V F y O) (v F y O A) t ↔
        ∃ w ∈ badBranches F y e j, b F y w = z)
    (hAffines : ∀ k, k ≠ j → IsAffineOpen ((π F y e k ≫ fN F y) ⁻¹ᵁ
      actualZariskiLinePowerSections_nonvanishing (V F y O) (v F y O A) t)) :
    ActualForgetOnlyMarkExceptionalChartData F y O A e j := by
  have hSingular :
      let U : (C F y).Opens := actualZariskiLinePowerSections_nonvanishing (V F y O) (v F y O A) t
      (sN F y ⁻¹' (U : Set (C F y))) = {b F y c₀, b F y c₁} := by
    ext node
    change sN F y node ∈ actualZariskiLinePowerSections_nonvanishing (V F y O) (v F y O A) t ↔ _
    rw [hNodes node]
    change (∃ u ∈ badBranches F y e j, b F y u = node) ↔ node ∈ {b F y c₀, b F y c₁}
    rw [hp]
    exact attachment_image (b F y) c₀ c₁ node
  exact {
    degree := d
    positive := hd
    sectionPower := t
    exceptional_full := hFull
    retained_affine := hAffines
    exceptional₀ := c₀
    exceptional₁ := c₁
    retained₀ := d₀
    retained₁ := d₁
    distinct := hb
    singular := hSingular
    exceptionalBranches := hp
    retained₀_not_exceptional := hd₀
    retained₁_not_exceptional := hd₁
    fibre₀ := hFibre₀
    fibre₁ := hFibre₁ }

private theorem injective_two_attachments {B D : Type} (f : B → D) {S : Set B} {c₀ c₁ : B}
    (hp : S = {c₀, c₁}) (hb : f c₀ ≠ f c₁) : Set.InjOn f S := by
  rw [hp]
  intro x hx z hz he
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hz
  rcases hx with rfl | rfl <;> rcases hz with rfl | rfl
  · rfl
  · exact (hb he).elim
  · exact (hb he.symm).elim
  · rfl

set_option maxRecDepth 5200 in
set_option maxHeartbeats 12000000 in
-- Insert the original named attachment endpoints into the original chart.
/-- In the original genus-at-least-two family, the exceptional component and its two
attachment nodes have a genuine canonical chart that is affine on every retained component. -/
theorem actualForgetOnlyMarkGeometricCanonical_exceptionalChart
    (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i)) (hRange : 2 < 2 * g)
    (hGenus : Module.finrank K (nativeStructureCohomology (ν F y e j ≫ q F y) 1) = 0)
    (hBranches : HasTwoBranches F y e j)
    (hMark : (cartesianStableFamily F y).prestable.marks 0
      (IsLocalRing.closedPoint K) ∈ (e j).val) :
    Nonempty (ActualForgetOnlyMarkExceptionalChartData F y O A e j) := by
  obtain ⟨c₀, c₁, d₀, d₁, _, hPair, hd₀, hd₁, hb, hFibre₀, hFibre₁⟩ :=
    actualForgetOnlyMarkExceptional_distinctTwoAttachments F y e j hRange hGenus hBranches
  have hp : badBranches F y e j = {c₀, c₁} := hPair
  have hDistinct := injective_two_attachments (b F y) hp hb
  obtain ⟨d, hd, t, hFull, hNodes, hAffines⟩ := exists_chart_with_singular_locus
    F y O A e j hO hAff hRange hGenus hBranches hMark hDistinct
  exact ⟨chartOfAttachments F y O A e j c₀ c₁ d₀ d₁ hp hd₀ hd₁ hb hFibre₀ hFibre₁
    d hd t hFull hNodes hAffines⟩

end Geometric

end WP.AlgebraicGeometry.MarkedCurves
