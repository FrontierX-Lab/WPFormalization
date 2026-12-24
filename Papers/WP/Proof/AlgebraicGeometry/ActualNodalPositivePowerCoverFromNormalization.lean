import Papers.WP.Proof.AlgebraicGeometry.ActualConductorLinePowerFromBranchValues
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizationClopenPowerCover
import Papers.WP.Proof.AlgebraicGeometry.ActualIntegralCurveClosedPointAvoidance
import Papers.WP.Proof.AlgebraicGeometry.ActualLinePowerFiniteRationalInterpolation
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalAffineNonvanishingDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedFiniteSupportAffineComplement

/-! Actual affine positive power sections on the original normalized
components yield actual affine positive power sections on the nodal curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
  {X : Scheme.{0}} [IsNoetherian X] [X.IsSeparated] [IsReduced X]
  (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
  (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1)
  {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X)
  {ι : Type} [Finite ι] (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

private abbrev C := (actualGenericStalkCoproductMap X).normalization
private abbrev f := (actualGenericStalkCoproductMap X).fromNormalization
private abbrev g := actualNodalSingularι q
private abbrev D := actualNodalSingularScheme q
private abbrev B := actualNodalNormalizedConductor q
private abbrev a : B q ⟶ C (X := X) := pullback.fst f (g q)
private abbrev b : B q ⟶ D q := pullback.snd f (g q)
private abbrev π := actualNormalizationComponentι q e
private abbrev Oₙ (i : ι) := f ⁻¹ᵁ O i
private abbrev uₙ := actualZariskiGluedLine_restrictTransition O u f
private abbrev Oⱼ (j : Fin (n + 1)) (i : ι) := π q e j ⁻¹ᵁ Oₙ O i
private abbrev uⱼ (j : Fin (n + 1)) :=
  actualZariskiGluedLine_restrictTransition (Oₙ O) (uₙ O u) (π q e j)
private abbrev NV {Y : Scheme.{0}} {ι : Type} (O : ι → Y.Opens)
    (u : ∀ i j, Γ(Y, O i ⊓ O j)) {m : ℕ} :=
  actualZariskiLinePowerSections_nonvanishing O u (d := m)

omit [IsAlgClosed K] [CharZero K] in
private theorem rationalPoint_isClosed {Y : Scheme.{0}}
    (r : Y ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType r]
    (p : Spec (CommRingCat.of K) ⟶ Y) (hp : p ≫ r = 𝟙 _) :
    IsClosed ({p (IsLocalRing.closedPoint K)} : Set Y) := by
  let _ := isClosedImmersion_of_comp_eq_id r p hp
  have he : Set.range p = {p (IsLocalRing.closedPoint K)} := by
    rw [Set.range_eq_singleton]
    exact fun x => congrArg p (Subsingleton.elim x _)
  rw [← he]
  exact p.isClosedEmbedding.isClosed_range

omit [IsAlgClosed K] [CharZero K] in
private theorem nonvanishing_zero {Y : Scheme.{0}} {σ : Type} (P : σ → Y.Opens)
    (v : ∀ i j, Γ(Y, P i ⊓ P j)) (d : ℕ) :
    NV P v (0 : actualZariskiLinePowerSections P v d) = ⊥ := by
  apply bot_unique
  intro y hy
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hy
  change y ∈ Y.basicOpen (0 : Γ(Y, (⊤ : Y.Opens) ⊓ P i)) at hi
  rwa [Y.basicOpen_zero] at hi

omit [IsAlgClosed K] [CharZero K] in
private theorem frameEvaluation_congr {Y : Scheme.{0}} {σ : Type} (P : σ → Y.Opens)
    (v : ∀ i j, Γ(Y, P i ⊓ P j)) {p p' : Spec (CommRingCat.of K) ⟶ Y}
    (h : p = p') {i j : σ} (hij : i = j)
    (hp : ⊤ ≤ p ⁻¹ᵁ ((⊤ : Y.Opens) ⊓ P i))
    (hp' : ⊤ ≤ p' ⁻¹ᵁ ((⊤ : Y.Opens) ⊓ P j))
    {d : ℕ} (s : actualZariskiLinePowerSections P v d) :
    actualLinePowerRationalFrameEvaluation P v p hp s =
      actualLinePowerRationalFrameEvaluation P v p' hp' s := by
  subst p' j
  rfl

private theorem component_range_mem {Y : Scheme.{0}} (Z : IrreducibleComponent Y) :
    Set.range (actualReducedCurveComponentι Z) ∈ irreducibleComponents Y := by
  rw [actualReducedCurveComponentι, Scheme.IdealSheafData.range_subschemeι]
  exact Z.property

include hNodal hDim

set_option maxHeartbeats 4200000 in
-- Interpolate prescribed residues on the actual normalization, including one auxiliary zero on each
-- normalized component, then descend the section and the affineness of its open.
/-- Every original nodal point belongs to an affine nonvanishing
open of a positive power of its actual framed line, provided those
genuine normalized component powers already have such covers. -/
theorem actualNodalLinePower_affinePositiveCover_of_normalizedComponents
    (hCover : iSup O = ⊤) (hO : ∀ i, IsAffineOpen ((⊤ : X.Opens) ⊓ O i))
    (hOverlap : ∀ i j, IsAffineOpen ((⊤ : X.Opens) ⊓ (O i ⊓ O j)))
    (hu : ∀ i j, IsUnit (u i j))
    (hLocal : ∀ j (y : actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))),
      ∃ (d : ℕ) (_ : 0 < d) (s : actualZariskiLinePowerSections (Oⱼ q e O j) (uⱼ q e O u j) d),
        y ∈ NV (Oⱼ q e O j) (uⱼ q e O u j) s ∧
          IsAffineOpen (NV (Oⱼ q e O j) (uⱼ q e O u j) s)) :
    ∀ x : X, ∃ (d : ℕ) (_ : 0 < d) (s : actualZariskiLinePowerSections O u d),
      x ∈ NV O u s ∧ IsAffineOpen (NV O u s) := by
  classical
  let f₀ := f (X := X)
  let r := f₀ ≫ q
  let _ : IsFinite f₀ := actualGenericStalkNormalization_isFinite q e
  let _ : Surjective f₀ := actualGenericStalkNormalization_surjective q e
  let _ : LocallyOfFiniteType r := inferInstanceAs (LocallyOfFiniteType (f₀ ≫ q))
  let _ : JacobsonSpace ↥(C (X := X)) := LocallyOfFiniteType.jacobsonSpace r
  let _ : JacobsonSpace ↥X := LocallyOfFiniteType.jacobsonSpace q
  let _ : Finite ↥(D q) := actualNodalSingularScheme_finite q hNodal hDim
  let _ : Finite ↥(B q) := actualNodalNormalizedConductor_finite q e hNodal hDim
  let _ : IsReduced (B q) := actualNodalNormalizedConductor_isReduced q hNodal
  let H : a q ≫ f₀ = b q ≫ g q := pullback.condition
  let qB := (a q ≫ f₀) ≫ q
  let qD := g q ≫ q
  let _ : LocallyOfFiniteType qB := inferInstanceAs (LocallyOfFiniteType ((a q ≫ f₀) ≫ q))
  let _ : LocallyOfFiniteType qD := inferInstanceAs (LocallyOfFiniteType (g q ≫ q))
  have hNLocal := actualClopenPositivePowerCover_of_components (π q e) (Oₙ O) (uₙ O u)
    (actualNormalizationComponentι_isClosed_range q e)
    (actualNormalizationComponentι_iSup_opensRange q e) hLocal
  have hFrame (x : X) : ∃ i, x ∈ ((⊤ : X.Opens) ⊓ O i) := by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hCover.symm ▸ Opens.mem_top x)
    exact ⟨i, trivial, hi⟩
  choose frame hframe using hFrame
  let P := {z : (d : ℕ) × actualZariskiLinePowerSections O u d //
    0 < z.1 ∧ IsAffineOpen (NV O u z.2)}
  let V : X.Opens := ⨆ z : P, NV O u z.val.2
  have hClosed (x : X) (hx : IsClosed ({x} : Set X)) : x ∈ V := by
    obtain ⟨y₁, hy₁⟩ := f₀.surjective x
    obtain ⟨y, hy, hyC⟩ := nonempty_inter_closedPoints
      (Z := f₀ ⁻¹' ({x} : Set X)) ⟨y₁, hy₁⟩
      (hx.preimage f₀.continuous).isLocallyClosed
    let S : Set (C (X := X)) := Set.range (a q) ∪ {y}
    have hSfin : S.Finite := (Set.finite_range _).union (Set.finite_singleton _)
    have hSc (z : C (X := X)) (hz : z ∈ S) : IsClosed ({z} : Set (C (X := X))) := by
      rcases hz with ⟨w, rfl⟩ | hz
      · let p := finiteReducedScheme_rationalPoint qB w
        have hp : (p ≫ a q) ≫ r = 𝟙 _ := by
          calc
            _ = p ≫ qB := by simp only [r, qB, Category.assoc]
            _ = _ := finiteReducedScheme_rationalPoint_ground qB w
        have hc := rationalPoint_isClosed r (p ≫ a q) hp
        rwa [Scheme.Hom.comp_apply, finiteReducedScheme_rationalPoint_apply] at hc
      · obtain rfl := Set.mem_singleton_iff.mp hz
        exact hyC
    have hExtra (j : Fin (n + 1)) :
        ∃ (p : Spec (CommRingCat.of K) ⟶
          actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))),
          p ≫ π q e j ≫ r = 𝟙 _ ∧ π q e j (p (IsLocalRing.closedPoint K)) ∉ S := by
      let A := actualReducedCurveComponent (e j)
      let i := actualReducedCurveComponentι (e j)
      let _ : IsIntegral A := inferInstance
      have hRange : Set.range i ∈ irreducibleComponents X := component_range_mem (e j)
      have hA := actualNodal_closedComponent_dimension_eq_one q hNodal i hRange
      have hN := actualIntegralCurveNormalization_dimension_eq_one (i ≫ q) hA
      let rj := π q e j ≫ r
      have hFin : ((π q e j) ⁻¹' S).Finite :=
        hSfin.preimage (π q e j).isOpenEmbedding.injective.injOn
      have hClosed' (z : actualIntegralSchemeNormalization A) (hz : π q e j z ∈ S) :
          IsClosed ({z} : Set (actualIntegralSchemeNormalization A)) := by
        have he : (π q e j) ⁻¹' {π q e j z} = {z} := by
          ext y
          exact (π q e j).isOpenEmbedding.injective.eq_iff
        rw [← he]
        exact (hSc _ hz).preimage (π q e j).continuous
      exact exists_actualIntegralCurve_rationalPoint_outside_finite_closed rj hN hFin hClosed'
    choose extra hExtraGround hExtraOutside using hExtra
    let ex (j : Fin (n + 1)) := π q e j (extra j (IsLocalRing.closedPoint K))
    let T : Set (C (X := X)) := S ∪ Set.range ex
    have hTfin : T.Finite := hSfin.union (Set.finite_range _)
    let _ : Finite ↥T := hTfin.to_subtype
    have hTc (z : T) : IsClosed ({z.val} : Set (C (X := X))) := by
      rcases z.property with hz | ⟨j, hj⟩
      · exact hSc z.val hz
      · have hG : (extra j ≫ π q e j) ≫ r = 𝟙 _ := by
          rw [Category.assoc, hExtraGround]
        have hc := rationalPoint_isClosed r (extra j ≫ π q e j) hG
        rwa [Scheme.Hom.comp_apply, show π q e j (extra j (IsLocalRing.closedPoint K)) =
          z.val from hj] at hc
    let p (z : T) := pointOfClosedPoint r z.val (hTc z)
    have hp (z : T) : p z ≫ r = 𝟙 _ := pointOfClosedPoint_comp r z.val (hTc z)
    have hpa (z : T) : p z (IsLocalRing.closedPoint K) = z.val :=
      pointOfClosedPoint_apply r z.val (hTc z) _
    have hpinj : Function.Injective (fun z => p z (IsLocalRing.closedPoint K)) := by
      intro z w he
      exact Subtype.ext ((hpa z).symm.trans (he.trans (hpa w)))
    let j (z : T) := frame (f₀ z.val)
    have hpj (z : T) : ⊤ ≤ (p z) ⁻¹ᵁ ((⊤ : (C (X := X)).Opens) ⊓ Oₙ O (j z)) :=
      actualRationalPoint_top_le_preimage (p z) (by rw [hpa]; exact hframe (f₀ z.val))
    let w (z : T) : K := if z.val ∈ Set.range ex then 0 else if f₀ z.val = x then 1 else 0
    have hAffN (i : ι) : IsAffineOpen ((⊤ : (C (X := X)).Opens) ⊓ Oₙ O i) :=
      (hO i).preimage f₀
    have hOverlapN (i j : ι) :
        IsAffineOpen ((⊤ : (C (X := X)).Opens) ⊓ (Oₙ O i ⊓ Oₙ O j)) :=
      (hOverlap i j).preimage f₀
    have huN (i j : ι) : IsUnit (uₙ O u i j) :=
      (hu i j).map (f₀.app (O i ⊓ O j)).hom
    obtain ⟨d, hd, hVals⟩ := exists_actualLinePowerSection_simultaneousRationalInterpolation
      r (Oₙ O) (uₙ O u) hAffN hOverlapN huN p hp hpinj j hpj
      (fun z => by
        obtain ⟨d, hd, t, hMem, hAff⟩ := hNLocal z.val
        exact ⟨d, hd, t, hAff, (hpa z).symm ▸ hMem⟩)
    obtain ⟨s, hs⟩ := hVals w
    let jD (z : D q) := frame (g q z)
    let wD (z : D q) : K := if g q z = x then 1 else 0
    obtain ⟨t, ht⟩ := actualConductorLinePowerSection_exists_of_oneFrameBranchValues
      q f₀ (g q) (a q) (b q) H (actualNodalNormalizedConductor_sectionPullback q hNodal)
      O u s jD (fun z => hframe (g q z)) wD (by
        intro z
        dsimp only
        let zT : T := ⟨a q z, Or.inl (Or.inl ⟨z, rfl⟩)⟩
        let pB := finiteReducedScheme_rationalPoint qB z
        have he : pB ≫ a q = p zT := by
          apply ext_of_apply_closedPoint_eq r
          · calc
              _ = pB ≫ qB := by simp only [r, qB, Category.assoc]
              _ = _ := finiteReducedScheme_rationalPoint_ground qB z
          · exact hp zT
          · rw [Scheme.Hom.comp_apply, finiteReducedScheme_rationalPoint_apply, hpa]
        have hfg : f₀ (a q z) = g q (b q z) :=
          congrArg (fun m : B q ⟶ X => m z) H
        have hframeEq : jD (b q z) = j zT := congrArg frame hfg.symm
        have hzNot : (a q z) ∉ Set.range ex := by
          rintro ⟨k, hk⟩
          apply hExtraOutside k
          change ex k ∈ S
          rw [hk]
          exact Or.inl ⟨z, rfl⟩
        rw [frameEvaluation_congr (Oₙ O) (uₙ O u) he hframeEq _ (hpj zT), hs]
        simp only [w, wD, zT, hzNot, ite_false, hfg])
    let yT : T := ⟨y, Or.inl (Or.inr rfl)⟩
    have hyNot : y ∉ Set.range ex := by
      rintro ⟨k, hk⟩
      apply hExtraOutside k
      change ex k ∈ S
      rw [hk]
      exact Or.inr rfl
    have hyVal : actualLinePowerRationalFrameEvaluation (Oₙ O) (uₙ O u) (p yT) (hpj yT) s ≠ 0 := by
      rw [hs]
      have hfy : f₀ y = x := Set.mem_singleton_iff.mp hy
      change (if y ∈ Set.range ex then 0 else if f₀ y = x then 1 else 0) ≠ (0 : K)
      rw [ite_eq_right hyNot, ite_eq_left hfy]
      exact one_ne_zero
    have hyMem := (actualLinePowerRationalFrameEvaluation_ne_zero_iff
      (Oₙ O) (uₙ O u) (p yT) (hpj yT) huN s).mp hyVal
    have hxMem : x ∈ NV O u t := by
      rw [← ht, actualZariskiLinePowerSections_nonvanishing_pullback] at hyMem
      change (p yT) (IsLocalRing.closedPoint K) ∈ f₀ ⁻¹ᵁ NV O u t at hyMem
      rw [hpa] at hyMem
      have hfy : f₀ y = x := Set.mem_singleton_iff.mp hy
      change f₀ y ∈ NV O u t at hyMem
      rwa [hfy] at hyMem
    have hNormAff : IsAffineOpen (NV (Oₙ O) (uₙ O u) s) := by
      apply actualClopenPositivePowerCover_nonvanishing_isAffine (π q e) (Oₙ O) (uₙ O u)
        (actualNormalizationComponentι_iSup_opensRange q e)
        (actualNormalizationComponentι_pairwise_disjoint q e) s
      intro k
      let sk := actualZariskiLinePowerSections_pullback (Oₙ O) (uₙ O u) (π q e k) d s
      by_cases hz : sk = 0
      · change IsAffineOpen (NV (Oⱼ q e O k) (uⱼ q e O u k) sk)
        rw [hz, nonvanishing_zero]
        exact isAffineOpen_bot _
      · let zT : T := ⟨ex k, Or.inr ⟨k, rfl⟩⟩
        have hValue : actualLinePowerRationalFrameEvaluation (Oₙ O) (uₙ O u)
            (p zT) (hpj zT) s = 0 := by
          rw [hs]
          change (if zT.val ∈ Set.range ex then 0 else _) = (0 : K)
          rw [ite_eq_left (show zT.val ∈ Set.range ex from ⟨k, rfl⟩)]
        have hNot : p zT (IsLocalRing.closedPoint K) ∉ NV (Oₙ O) (uₙ O u) s := by
          rw [← actualLinePowerRationalFrameEvaluation_ne_zero_iff
            (Oₙ O) (uₙ O u) (p zT) (hpj zT) huN s, hValue]
          exact not_not.mpr rfl
        let i := actualReducedCurveComponentι (e k)
        have hI : Set.range i ∈ irreducibleComponents X := component_range_mem (e k)
        apply actualNodalNormalizedComponent_nonvanishing_isAffine_of_nonemptyZeros
          q hNodal i hI (Oⱼ q e O k) (uⱼ q e O u k) sk hz
        refine ⟨extra k (IsLocalRing.closedPoint K), ?_⟩
        change extra k (IsLocalRing.closedPoint K) ∉
          actualZariskiLinePowerSections_nonvanishing (Oⱼ q e O k) (uⱼ q e O u k) sk
        rw [show sk = actualZariskiLinePowerSections_pullback (Oₙ O) (uₙ O u) (π q e k) d s
              from rfl,
          actualZariskiLinePowerSections_nonvanishing_pullback]
        rw [hpa] at hNot
        exact hNot
    have hAff : IsAffineOpen (NV O u t) := by
      apply actualNodalLinePowerSection_nonvanishing_isAffine_of_normalization q hNodal hDim e O u t
      rwa [ht]
    exact Opens.mem_iSup.mpr ⟨⟨⟨d, t⟩, hd, hAff⟩, hxMem⟩
  intro x
  have hx : x ∈ V := by
    by_contra h
    obtain ⟨y, hy, hyC⟩ :=
      nonempty_inter_closedPoints (Z := (V : Set X)ᶜ) ⟨x, h⟩ V.isOpen.isClosed_compl.isLocallyClosed
    exact hy (hClosed y hyC)
  obtain ⟨⟨⟨d, s⟩, hd, hs⟩, hxs⟩ := Opens.mem_iSup.mp hx
  exact ⟨d, hd, s, hxs, hs⟩

end WP.AlgebraicGeometry.MarkedCurves
