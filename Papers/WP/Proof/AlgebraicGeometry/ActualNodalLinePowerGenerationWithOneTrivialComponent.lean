import Papers.WP.Proof.AlgebraicGeometry.ActualNodalPositivePowerCoverFromNormalization
import Papers.WP.Proof.AlgebraicGeometry.ActualClopenLinePowerPrescribedInterpolation

/-! A genuine positive cover of a nodal curve from one trivial normalized
component and positive sections on the other original components. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

/-- For two branches on one component, an attachment to another component
excludes a self-node on the first component when every node has two branches. -/
theorem actualConductorBranchMap_injOn_of_two_and_external
    {B D : Type} [Finite B] (b : B → D) (S : Set B) (hS : S.ncard = 2)
    (hFibre : ∀ x : D, (b ⁻¹' {x}).ncard = 2)
    (hExternal : ∃ y ∈ S, ∃ z ∉ S, b y = b z) : Set.InjOn b S := by
  classical
  intro a ha a' ha' he
  by_contra hn
  let P : Set B := {a, a'}
  have hP : P.ncard = 2 := Set.ncard_pair hn
  have hPS : P ⊆ S := by
    intro z hz
    rcases (show z = a ∨ z = a' from by simpa only [P, Set.mem_insert_iff,
      Set.mem_singleton_iff] using hz) with rfl | rfl
    · exact ha
    · exact ha'
  have hPS' : P = S := Set.eq_of_subset_of_ncard_le hPS (by rw [hS, hP])
  let T := b ⁻¹' {b a}
  have hPT : P ⊆ T := by
    intro z hz
    rcases (show z = a ∨ z = a' from by simpa only [P, Set.mem_insert_iff,
      Set.mem_singleton_iff] using hz) with rfl | rfl
    · rfl
    · exact he.symm
  have hPT' : P = T := Set.eq_of_subset_of_ncard_le hPT (by rw [hP]; exact (hFibre (b a)).le)
  obtain ⟨y, hy, z, hz, hyz⟩ := hExternal
  have hy' : y ∈ T := hPT' ▸ hPS'.symm ▸ hy
  have hz' : z ∈ T := (Set.mem_singleton_iff.mpr (hyz.symm.trans hy') : b z ∈ {b a})
  exact hz (hPS' ▸ hPT'.symm ▸ hz')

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
set_option maxHeartbeats 7500000 in
-- Use the section on the trivial component to choose the residue at each attached node.
include hNodal hDim in
omit [X.IsSeparated] in
/-- Exact powers generate on the original nodal curve if the chosen
normalized component has a nowhere-vanishing section in each degree,
with at most one of its branches at each original node, and the other
normalized components have affine positive nonvanishing covers. -/
theorem actualNodalLinePower_hasPositiveCover_of_oneTrivialNormalizedComponent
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
    actualZariskiLineSectionProj_hasPositiveCover O u := by
  classical
  let f₀ := f (X := X)
  let r := f₀ ≫ q
  let _ : IsFinite f₀ := actualGenericStalkNormalization_isFinite q e
  let _ : Surjective f₀ := actualGenericStalkNormalization_surjective q e
  let _ : LocallyOfFiniteType r := inferInstanceAs (LocallyOfFiniteType (f₀ ≫ q))
  let _ : JacobsonSpace ↥(N (X := X)) := LocallyOfFiniteType.jacobsonSpace r
  let _ : JacobsonSpace ↥X := LocallyOfFiniteType.jacobsonSpace q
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
  have hClosed (x : X) (hx : IsClosed ({x} : Set X)) :
      ∃ (d : ℕ) (_ : 0 < d) (s : actualZariskiLinePowerSections O u d), x ∈ NV O u s := by
    obtain ⟨y₁, hy₁⟩ := f₀.surjective x
    obtain ⟨y, hy, hyC⟩ := nonempty_inter_closedPoints
      (Z := f₀ ⁻¹' ({x} : Set X)) ⟨y₁, hy₁⟩
      (hx.preimage f₀.continuous).isLocallyClosed
    have hfy : f₀ y = x := Set.mem_singleton_iff.mp hy
    let S : Set (N (X := X)) := Set.range (a q) ∪ {y}
    let T : Set (N (X := X)) := S \ Set.range bad
    have hSfin : S.Finite := (Set.finite_range _).union (Set.finite_singleton y)
    have hTfin : T.Finite := hSfin.subset (fun _ h => h.1)
    let _ : Finite ↥T := hTfin.to_subtype
    let pB (z : B q) := finiteReducedScheme_rationalPoint qB z ≫ a q
    have hpB (z : B q) : pB z ≫ r = 𝟙 _ := by
      simpa only [pB, r, qB, Category.assoc] using finiteReducedScheme_rationalPoint_ground qB z
    have hpaB (z : B q) : pB z (IsLocalRing.closedPoint K) = a q z := by
      rw [Scheme.Hom.comp_apply, finiteReducedScheme_rationalPoint_apply]
    have hTc (z : T) : IsClosed ({z.val} : Set (N (X := X))) := by
      rcases z.property.1 with ⟨w, hw⟩ | hz
      · let _ : IsClosedImmersion (pB w) := isClosedImmersion_of_comp_eq_id r (pB w) (hpB w)
        have hRange : Set.range (pB w) = {z.val} := by
          rw [Set.range_eq_singleton]
          intro t
          rw [show t = IsLocalRing.closedPoint K from Subsingleton.elim _ _, hpaB, hw]
        rw [← hRange]
        exact (pB w).isClosedEmbedding.isClosed_range
      · exact (Set.mem_singleton_iff.mp hz).symm ▸ hyC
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
    let valueD (t : D q) : K := if h : hits t then valueB h.choose else if g q t = x then 1 else 0
    have hD_B (z : B q) (hz : a q z ∈ Set.range bad) : valueD (b q z) = valueB z := by
      let h : hits (b q z) := ⟨z, hz, rfl⟩
      rw [show valueD (b q z) = valueB h.choose from dite_eq_left h]
      exact congrArg valueB (hDistinct h.choose_spec.1 hz h.choose_spec.2)
    have hD_ne (t : D q) (ht : g q t = x) : valueD t ≠ 0 := by
      by_cases h : hits t
      · rw [show valueD t = valueB h.choose from dite_eq_left h]
        exact hNZ _ h.choose_spec.1
      · rw [show valueD t = (if g q t = x then 1 else 0) from dite_eq_right h, ite_eq_left ht]
        exact one_ne_zero
    let atNode (z : T) := ∃ t : D q, g q t = f₀ z.val
    let value (z : T) : K := if h : atNode z then valueD h.choose else 1
    have hValue (z : T) (t : D q) (ht : g q t = f₀ z.val) : value z = valueD t := by
      let h : atNode z := ⟨t, ht⟩
      rw [show value z = valueD h.choose from dite_eq_left h]
      exact congrArg valueD ((g q).isClosedEmbedding.injective (h.choose_spec.trans ht.symm))
    obtain ⟨s, hsB, hs⟩ := interp v value
    obtain ⟨t, ht⟩ := actualConductorLinePowerSection_exists_of_oneFrameBranchValues
      q f₀ (g q) (a q) (b q) H (actualNodalNormalizedConductor_sectionPullback q hNodal)
      O u s jD (fun z => hframe (g q z)) valueD (by
        intro z
        change actualLinePowerRationalFrameEvaluation (Oₙ O) (uₙ O u) (pB z) (hpBj z) s =
          valueD (b q z)
        by_cases hbad : a q z ∈ Set.range bad
        · rw [hD_B z hbad]
          exact actualLinePowerRationalFrameEvaluation_eq_of_equal_pullbacks (Oₙ O) (uₙ O u) bad
            huN (pB z) (hpBj z) (by rw [hpaB]; exact hbad) s c (hsB.trans hc.symm)
        · let zT : T := ⟨a q z, Or.inl ⟨z, rfl⟩, hbad⟩
          have he : pB z = p zT := by
            apply ext_of_apply_closedPoint_eq r
            · exact hpB z
            · exact hp zT
            · rw [hpaB, hpa]
          have hFrameEq : jD (b q z) = j zT := congrArg frame (hfg z).symm
          rw [evaluation_congr (Oₙ O) (uₙ O u) he hFrameEq (hpBj z) (hpj zT), hs,
            hValue zT (b q z) (hfg z).symm])
    have hyMem : y ∈ NV (Oₙ O) (uₙ O u) s := by
      by_cases hyBad : y ∈ Set.range bad
      · obtain ⟨w, rfl⟩ := hyBad
        have hw : w ∈ bad ⁻¹ᵁ NV (Oₙ O) (uₙ O u) s := by
          change w ∈ bad ⁻¹ᵁ
            actualZariskiLinePowerSections_nonvanishing (Oₙ O) (uₙ O u) s
          rw [← actualZariskiLinePowerSections_nonvanishing_pullback, hsB]
          change w ∈ NV (Oⱼ q e O k) (uⱼ q e O u k) v
          rw [hv]
          exact Opens.mem_top w
        exact hw
      · let yT : T := ⟨y, Or.inr rfl, hyBad⟩
        have hV : value yT ≠ 0 := by
          by_cases hyNode : atNode yT
          · rw [hValue yT hyNode.choose hyNode.choose_spec]
            exact hD_ne hyNode.choose (hyNode.choose_spec.trans hfy)
          · rw [show value yT = 1 from dite_eq_right hyNode]
            exact one_ne_zero
        have hyV := (actualLinePowerRationalFrameEvaluation_ne_zero_iff
          (Oₙ O) (uₙ O u) (p yT) (hpj yT) huN s).mp (by rw [hs]; exact hV)
        change p yT (IsLocalRing.closedPoint K) ∈ NV (Oₙ O) (uₙ O u) s at hyV
        rw [hpa] at hyV
        exact hyV
    rw [← ht] at hyMem
    change y ∈ actualZariskiLinePowerSections_nonvanishing (fun i => f₀ ⁻¹ᵁ O i)
      (actualZariskiGluedLine_restrictTransition O u f₀)
      (actualZariskiLinePowerSections_pullback O u f₀ d t) at hyMem
    rw [actualZariskiLinePowerSections_nonvanishing_pullback O u f₀ t] at hyMem
    change f₀ y ∈ NV O u t at hyMem
    exact ⟨d, hd, t, hfy ▸ hyMem⟩
  let W : X.Opens := ⨆ z : {s : (d : ℕ) × actualZariskiLinePowerSections O u d // 0 < s.1},
    NV O u z.val.2
  intro x
  have hx : x ∈ W := by
    by_contra h
    obtain ⟨z, hz, hzC⟩ := nonempty_inter_closedPoints (Z := (W : Set X)ᶜ) ⟨x, h⟩
      W.isOpen.isClosed_compl.isLocallyClosed
    obtain ⟨d, hd, s, hs⟩ := hClosed z hzC
    exact hz (Opens.mem_iSup.mpr ⟨⟨⟨d, s⟩, hd⟩, hs⟩)
  obtain ⟨⟨⟨d, s⟩, hd⟩, hs⟩ := Opens.mem_iSup.mp hx
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hs
  exact ⟨d, hd, s, i, hi⟩

end WP.AlgebraicGeometry.MarkedCurves
