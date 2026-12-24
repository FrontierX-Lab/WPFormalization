import Papers.WP.Proof.AlgebraicGeometry.ActualNodalPositivePowerCoverFromNormalization
import Papers.WP.Proof.AlgebraicGeometry.ActualClopenLinePowerPrescribedInterpolation
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjAffineSubcover
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalNormalizedConductorPointFibreCount

/-! A standard chart containing the entire exceptional component can retain
exactly its two original attachment nodes and affine pieces on all other normalized components. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {X : Scheme.{0}} [IsNoetherian X] [X.IsSeparated] [IsReduced X]
    (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1)
    {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X) (k : Fin (n + 1))
    {ι : Type} [Finite ι] (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

private abbrev N := (actualGenericStalkCoproductMap X).normalization
private abbrev f := (actualGenericStalkCoproductMap X).fromNormalization
private abbrev D := actualNodalSingularScheme q
private abbrev B := actualNodalNormalizedConductor q
private abbrev g := actualNodalSingularι q
private abbrev a : B q ⟶ N (X := X) := pullback.fst f (g q)
private abbrev b : B q ⟶ D q := pullback.snd f (g q)
private abbrev π := actualNormalizationComponentι q e
private abbrev Oₙ (i : ι) := f ⁻¹ᵁ O i
private abbrev uₙ := actualZariskiGluedLine_restrictTransition O u f
private abbrev Oⱼ (j : Fin (n + 1)) (i : ι) := π q e j ⁻¹ᵁ Oₙ O i
private abbrev uⱼ (j : Fin (n + 1)) :=
  actualZariskiGluedLine_restrictTransition (Oₙ O) (uₙ O u) (π q e j)
private abbrev NV {Y : Scheme.{0}} {ι : Type} (O : ι → Y.Opens)
    (u : ∀ i j, Γ(Y, O i ⊓ O j)) {d : ℕ} :=
  actualZariskiLinePowerSections_nonvanishing O u (d := d)

omit [IsAlgClosed K] [CharZero K] in
private theorem evaluation_congr {Y : Scheme.{0}} {σ : Type} (P : σ → Y.Opens)
    (v : ∀ i j, Γ(Y, P i ⊓ P j)) {p p' : Spec (CommRingCat.of K) ⟶ Y}
    (h : p = p') {i j : σ} (hij : i = j)
    (hp : ⊤ ≤ p ⁻¹ᵁ ((⊤ : Y.Opens) ⊓ P i))
    (hp' : ⊤ ≤ p' ⁻¹ᵁ ((⊤ : Y.Opens) ⊓ P j))
    {d : ℕ} (s : actualZariskiLinePowerSections P v d) :
    actualLinePowerRationalFrameEvaluation P v p hp s =
      actualLinePowerRationalFrameEvaluation P v p' hp' s := by
  subst p' j
  rfl

set_option maxRecDepth 5300 in
set_option maxHeartbeats 8800000 in
-- Prescribe the exceptional section and its residues at every original normalized attachment.
include hNodal hDim in
omit [X.IsSeparated] in
/-- A genuine positive chart contains the entire chosen trivial component. It meets the
singular locus at the attachments and has affine pullback on each retained component. -/
theorem actualNodalLinePower_exists_standardChart_atTrivialComponent
    (hCover : iSup O = ⊤) (hO : ∀ i, IsAffineOpen ((⊤ : X.Opens) ⊓ O i))
    (hOverlap : ∀ i j, IsAffineOpen ((⊤ : X.Opens) ⊓ (O i ⊓ O j)))
    (hu : ∀ i j, IsUnit (u i j))
    (hDistinct : Set.InjOn (b q : B q → D q) ((a q) ⁻¹' (Set.range (π q e k))))
    (hUnit : ∀ d, ∃ s : actualZariskiLinePowerSections (Oⱼ q e O k) (uⱼ q e O u k) d,
      NV (Oⱼ q e O k) (uⱼ q e O u k) s = ⊤)
    (hGood : ∀ (j) (_ : j ≠ k)
      (z : actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))),
      ∃ (d : ℕ) (_ : 0 < d)
        (s : actualZariskiLinePowerSections (Oⱼ q e O j) (uⱼ q e O u j) d),
        z ∈ NV (Oⱼ q e O j) (uⱼ q e O u j) s ∧
        IsAffineOpen (NV (Oⱼ q e O j) (uⱼ q e O u j) s)) :
    ∃ (d : ℕ) (_ : 0 < d) (t : actualZariskiLinePowerSections O u d),
      (π q e k ≫ f (X := X)) ⁻¹ᵁ NV O u t = ⊤ ∧
      (∀ z : D q, g q z ∈ NV O u t ↔
        ∃ w : B q, a q w ∈ Set.range (π q e k) ∧ b q w = z) ∧
      ∀ j, j ≠ k → IsAffineOpen ((π q e j ≫ f (X := X)) ⁻¹ᵁ NV O u t) := by
  classical
  let f₀ := f (X := X)
  let r := f₀ ≫ q
  let _ : IsFinite f₀ := actualGenericStalkNormalization_isFinite q e
  let _ : Surjective f₀ := actualGenericStalkNormalization_surjective q e
  let _ : LocallyOfFiniteType r := inferInstanceAs (LocallyOfFiniteType (f₀ ≫ q))
  let _ : Finite ↥(D q) := actualNodalSingularScheme_finite q hNodal hDim
  let _ : Finite ↥(B q) := actualNodalNormalizedConductor_finite q e hNodal hDim
  let _ : IsReduced (B q) := actualNodalNormalizedConductor_isReduced q hNodal
  let H : a q ≫ f₀ = b q ≫ g q := pullback.condition
  let qB := (a q ≫ f₀) ≫ q
  let _ : LocallyOfFiniteType qB := inferInstanceAs (LocallyOfFiniteType ((a q ≫ f₀) ≫ q))
  let bad := π q e k
  let bc := actualNormalizationComponentι_isClosed_range q e k
  have hFrame (x : X) : ∃ i, x ∈ ((⊤ : X.Opens) ⊓ O i) := by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hCover.symm ▸ Opens.mem_top x)
    exact ⟨i, trivial, hi⟩
  choose frame hframe using hFrame
  have hAffN (i : ι) : IsAffineOpen ((⊤ : (N (X := X)).Opens) ⊓ Oₙ O i) :=
    (hO i).preimage f₀
  have hOverlapN (i j : ι) :
      IsAffineOpen ((⊤ : (N (X := X)).Opens) ⊓ (Oₙ O i ⊓ Oₙ O j)) :=
    (hOverlap i j).preimage f₀
  have huN (i j : ι) : IsUnit (uₙ O u i j) :=
    (hu i j).map (f₀.app (O i ⊓ O j)).hom
  let T : Set (N (X := X)) := Set.range (a q) \ Set.range bad
  have hTfin : T.Finite := (Set.finite_range (a q)).subset (fun _ h => h.1)
  let _ : Finite ↥T := hTfin.to_subtype
  let pB (z : B q) := finiteReducedScheme_rationalPoint qB z ≫ a q
  have hpB (z : B q) : pB z ≫ r = 𝟙 _ := by
    simpa only [pB, r, qB, Category.assoc] using finiteReducedScheme_rationalPoint_ground qB z
  have hpaB (z : B q) : pB z (IsLocalRing.closedPoint K) = a q z := by
    rw [Scheme.Hom.comp_apply, finiteReducedScheme_rationalPoint_apply]
  have hTc (z : T) : IsClosed ({z.val} : Set (N (X := X))) := by
    obtain ⟨w, hw⟩ := z.property.1
    let _ : IsClosedImmersion (pB w) := isClosedImmersion_of_comp_eq_id r (pB w) (hpB w)
    have hRange : Set.range (pB w) = {z.val} := by
      rw [Set.range_eq_singleton]
      intro t
      rw [show t = IsLocalRing.closedPoint K from Subsingleton.elim _ _, hpaB, hw]
    rw [← hRange]
    exact (pB w).isClosedEmbedding.isClosed_range
  let p (z : T) := pointOfClosedPoint r z.val (hTc z)
  have hp (z : T) : p z ≫ r = 𝟙 _ := pointOfClosedPoint_comp r z.val (hTc z)
  have hpa (z : T) : p z (IsLocalRing.closedPoint K) = z.val :=
    pointOfClosedPoint_apply r z.val (hTc z) _
  have hpinj : Function.Injective (fun z => p z (IsLocalRing.closedPoint K)) := by
    intro z w he
    exact Subtype.ext ((hpa z).symm.trans (he.trans (hpa w)))
  let j (z : T) := frame (f₀ z.val)
  have hpj (z : T) : ⊤ ≤ (p z) ⁻¹ᵁ ((⊤ : (N (X := X)).Opens) ⊓ Oₙ O (j z)) :=
    actualRationalPoint_top_le_preimage (p z) (by rw [hpa]; exact hframe (f₀ z.val))
  have hLocal (z : T) : ∃ (d : ℕ) (_ : 0 < d)
      (s : actualZariskiLinePowerSections (Oₙ O) (uₙ O u) d),
      IsAffineOpen (NV (Oₙ O) (uₙ O u) s) ∧
        p z (IsLocalRing.closedPoint K) ∈ NV (Oₙ O) (uₙ O u) s := by
    have hz : z.val ∈ ⨆ l, (π q e l).opensRange :=
      (actualNormalizationComponentι_iSup_opensRange q e).symm ▸ Opens.mem_top z.val
    obtain ⟨l, w, hw⟩ := Opens.mem_iSup.mp hz
    have hl : l ≠ k := by
      intro he
      subst l
      exact z.property.2 ⟨w, hw⟩
    obtain ⟨d, hd, v, hmem, haff⟩ := hGood l hl w
    let hc := actualNormalizationComponentι_isClosed_range q e l
    obtain ⟨s, hs, h₀⟩ :=
      actualClopenLinePowerSection_exists_extension (π q e l) hc (Oₙ O) (uₙ O u) v
    refine ⟨d, hd, s, ?_⟩
    rw [hpa]
    change IsAffineOpen (actualZariskiLinePowerSections_nonvanishing (Oₙ O) (uₙ O u) s) ∧
      z.val ∈ actualZariskiLinePowerSections_nonvanishing (Oₙ O) (uₙ O u) s
    rw [actualClopenLinePowerSection_extension_nonvanishing (π q e l) hc
      (Oₙ O) (uₙ O u) v s hs h₀]
    exact ⟨haff.image_of_isOpenImmersion (π q e l), ⟨w, hmem, hw⟩⟩
  obtain ⟨d, hd, interp⟩ := exists_actualClopenLinePower_prescribedRationalInterpolation
    r (Oₙ O) (uₙ O u) bad bc hAffN hOverlapN huN p hp hpinj j hpj
    (fun z => by rw [hpa]; exact z.property.2) hLocal
  obtain ⟨v, hv⟩ := hUnit d
  obtain ⟨c, hc, h₀c⟩ :=
    actualClopenLinePowerSection_exists_extension bad bc (Oₙ O) (uₙ O u) v
  have hcNV : NV (Oₙ O) (uₙ O u) c = bad.opensRange := by
    change actualZariskiLinePowerSections_nonvanishing (Oₙ O) (uₙ O u) c = _
    rw [actualClopenLinePowerSection_extension_nonvanishing bad bc
      (Oₙ O) (uₙ O u) v c hc h₀c]
    change bad ''ᵁ NV (Oⱼ q e O k) (uⱼ q e O u k) v = _
    rw [hv]
    exact bad.image_top_eq_opensRange
  let jD (z : D q) := frame (g q z)
  have hfg (z : B q) : f₀ (a q z) = g q (b q z) :=
    congrArg (fun h : B q ⟶ X => h z) H
  have hpBj (z : B q) :
      ⊤ ≤ (pB z) ⁻¹ᵁ ((⊤ : (N (X := X)).Opens) ⊓ Oₙ O (jD (b q z))) :=
    actualRationalPoint_top_le_preimage (pB z) (by
      rw [hpaB]
      refine ⟨trivial, ?_⟩
      change f₀ (a q z) ∈ O (frame (g q (b q z)))
      rw [hfg]
      exact (hframe (g q (b q z))).2)
  let valueB (z : B q) :=
    actualLinePowerRationalFrameEvaluation (Oₙ O) (uₙ O u) (pB z) (hpBj z) c
  have hNZ (z : B q) (hz : a q z ∈ Set.range bad) : valueB z ≠ 0 := by
    apply (actualLinePowerRationalFrameEvaluation_ne_zero_iff (Oₙ O) (uₙ O u)
      (pB z) (hpBj z) huN c).mpr
    change pB z (IsLocalRing.closedPoint K) ∈ NV (Oₙ O) (uₙ O u) c
    rw [hpaB, hcNV]
    exact hz
  let hits (t : D q) := ∃ z : B q, a q z ∈ Set.range bad ∧ b q z = t
  let valueD (t : D q) : K := if h : hits t then valueB h.choose else 0
  have hD_B (z : B q) (hz : a q z ∈ Set.range bad) : valueD (b q z) = valueB z := by
    let h : hits (b q z) := ⟨z, hz, rfl⟩
    rw [show valueD (b q z) = valueB h.choose from dite_eq_left h]
    exact congrArg valueB (hDistinct h.choose_spec.1 hz h.choose_spec.2)
  have hD_hit (t : D q) : valueD t ≠ 0 ↔ hits t := by
    by_cases h : hits t
    · rw [show valueD t = valueB h.choose from dite_eq_left h]
      exact iff_of_true (hNZ _ h.choose_spec.1) h
    · rw [show valueD t = 0 from dite_eq_right h]
      simp [h]
  let atNode (z : T) := ∃ t : D q, g q t = f₀ z.val
  let value (z : T) : K := if h : atNode z then valueD h.choose else 1
  have hValue (z : T) (t : D q) (ht : g q t = f₀ z.val) : value z = valueD t := by
    let h : atNode z := ⟨t, ht⟩
    rw [show value z = valueD h.choose from dite_eq_left h]
    exact congrArg valueD ((g q).isClosedEmbedding.injective (h.choose_spec.trans ht.symm))
  obtain ⟨s, hsB, hs⟩ := interp v value
  have hEvalB (z : B q) : actualLinePowerRationalFrameEvaluation (Oₙ O) (uₙ O u)
      (pB z) (hpBj z) s = valueD (b q z) := by
      by_cases hbad : a q z ∈ Set.range bad
      · rw [hD_B z hbad]
        exact actualLinePowerRationalFrameEvaluation_eq_of_equal_pullbacks (Oₙ O) (uₙ O u) bad
          huN (pB z) (hpBj z) (by rw [hpaB]; exact hbad) s c (hsB.trans hc.symm)
      · let zT : T := ⟨a q z, ⟨z, rfl⟩, hbad⟩
        have he : pB z = p zT := by
          apply ext_of_apply_closedPoint_eq r
          · exact hpB z
          · exact hp zT
          · rw [hpaB, hpa]
        have hFrameEq : jD (b q z) = j zT := congrArg frame (hfg z).symm
        rw [evaluation_congr (Oₙ O) (uₙ O u) he hFrameEq (hpBj z) (hpj zT), hs,
          hValue zT (b q z) (hfg z).symm]
  obtain ⟨t, ht⟩ := actualConductorLinePowerSection_exists_of_oneFrameBranchValues
    q f₀ (g q) (a q) (b q) H (actualNodalNormalizedConductor_sectionPullback q hNodal)
    O u s jD (fun z => hframe (g q z)) valueD hEvalB
  have hPre : f₀ ⁻¹ᵁ NV O u t = NV (Oₙ O) (uₙ O u) s := by
    rw [← actualZariskiLinePowerSections_nonvanishing_pullback, ht]
  refine ⟨d, hd, t, ?_, ?_, ?_⟩
  · rw [Scheme.Hom.comp_preimage, hPre, ← actualZariskiLinePowerSections_nonvanishing_pullback, hsB]
    exact hv
  · intro z
    have hn := actualNodalNormalizedConductor_fibre_ncard q e hNodal hDim z
    obtain ⟨w, hw⟩ := Set.nonempty_of_ncard_ne_zero (by rw [hn]; decide)
    have hb : b q w = z := Set.mem_singleton_iff.mp hw
    have htest : g q z ∈ NV O u t ↔ valueD z ≠ 0 := by
      rw [← hb, ← hfg w]
      change a q w ∈ f₀ ⁻¹ᵁ NV O u t ↔ valueD (b q w) ≠ 0
      rw [hPre, ← hpaB w, ← hEvalB w]
      exact (actualLinePowerRationalFrameEvaluation_ne_zero_iff
        (Oₙ O) (uₙ O u) (pB w) (hpBj w) huN s).symm
    exact htest.trans (hD_hit z)
  · intro l hL
    rw [Scheme.Hom.comp_preimage, hPre, ← actualZariskiLinePowerSections_nonvanishing_pullback]
    let i := actualReducedCurveComponentι (e l)
    let v := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e l))
    let _ : IsFinite v := actualIntegralSchemeNormalizationMap_finite (i ≫ q)
    let _ : IsProper ((v ≫ i) ≫ q) := inferInstance
    let w := (π q e l ≫ f₀) ≫ q
    let _ : IsProper w := by
      unfold w
      rw [actualNormalizationComponentι_comp_normalization]
      infer_instance
    let _ : (actualIntegralSchemeNormalization
        (actualReducedCurveComponent (e l))).IsSeparated := by
      exact ⟨by rw [← terminal.comp_from w]; infer_instance⟩
    let : IsClosedImmersion (π q e l) := IsClosedImmersion.of_isPreimmersion _
      (actualNormalizationComponentι_isClosed_range q e l)
    have hAffine (i : ι) : IsAffineOpen (⊤ ⊓ Oⱼ q e O l i) := (hAffN i).preimage (π q e l)
    have hInter (i j : ι) : IsAffineOpen (⊤ ⊓ (Oⱼ q e O l i ⊓ Oⱼ q e O l j)) :=
      (hOverlapN i j).preimage (π q e l)
    exact actualZariskiLineSectionProj_isAffineOpen_nonvanishing_of_affinePositiveSubcover
      (Oⱼ q e O l) (uⱼ q e O u l) hAffine hInter
      (fun i j => (huN i j).map (((π q e l).app (Oₙ O i ⊓ Oₙ O j)).hom))
      w (fun x => by obtain ⟨m, hm, v, hv, ha⟩ := hGood l hL x; exact ⟨m, hm, v, ha, hv⟩)
      (actualZariskiLinePowerSections_pullback (Oₙ O) (uₙ O u) (π q e l) d s) hd

end WP.AlgebraicGeometry.MarkedCurves
