import Papers.WP.Proof.AlgebraicGeometry.ActualNodalCurveFiniteProjectiveLineMap
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedCurveMatchingVanishingPowers
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedLineSectionFiniteZeroLocus
import Papers.WP.Proof.AlgebraicGeometry.ActualProperCurveReciprocalFiniteZero
import Papers.WP.Proof.AlgebraicGeometry.ActualOriginalLineSectionFrameNonvanishing
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionPoleCancellation

/-! A genuine nonzero framed positive power section with a zero there
can be modified to be nonvanishing at that original rational Cartier point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus
open scoped nonZeroDivisors

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}} [IsIntegral X]
  (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
  {ι : Type} (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

private abbrev rr {W Z : X.Opens} (h : W ≤ Z) := openCoefficientRestriction h
private abbrev line (d : ℕ) := actualZariskiGluedLine O (fun i j => u i j ^ d)
private abbrev nv {d : ℕ} := actualZariskiLinePowerSections_nonvanishing O u (d := d)

variable
  (diag : ∀ i, rr (show O i ≤ O i ⊓ O i from le_inf le_rfl le_rfl) (u i i) = 1)
  (cocycle : ∀ i j k,
    let T := O i ⊓ (O j ⊓ O k)
    rr (show T ≤ O i ⊓ O j from le_inf inf_le_left
      (inf_le_right.trans inf_le_left)) (u i j) *
      rr (show T ≤ O j ⊓ O k from inf_le_right) (u j k) =
      rr (show T ≤ O i ⊓ O k from le_inf inf_le_left
        (inf_le_right.trans inf_le_right)) (u i k))

include diag in
omit [IsIntegral X] in
private theorem diagPow (d : ℕ) (i : ι) :
    rr (show O i ≤ O i ⊓ O i from le_inf le_rfl le_rfl) (u i i ^ d) = 1 := by
  rw [map_pow, diag, one_pow]

include cocycle in
omit [IsIntegral X] in
private theorem cocyclePow (d : ℕ) (i j k : ι) :
    let T := O i ⊓ (O j ⊓ O k)
    rr (show T ≤ O i ⊓ O j from le_inf inf_le_left
      (inf_le_right.trans inf_le_left)) (u i j ^ d) *
      rr (show T ≤ O j ⊓ O k from inf_le_right) (u j k ^ d) =
      rr (show T ≤ O i ⊓ O k from le_inf inf_le_left
        (inf_le_right.trans inf_le_right)) (u i k ^ d) := by
  dsimp only
  rw [map_pow, map_pow, map_pow, ← mul_pow, cocycle]

private abbrev frame (d : ℕ) {V : X.Opens} {i : ι} (hV : V ≤ O i) :=
  actualZariskiGluedLine_sectionFrame O (fun i j => u i j ^ d)
    (diagPow O u diag d) (cocyclePow O u cocycle d) hV

include diag cocycle

set_option maxHeartbeats 3300000 in
-- Cancel a genuine pole by matching local vanishing orders in a true original affine chart.
/-- A nonzero original section of a positive power with a zero at a
prescribed rational Cartier point yields a section of a positive
power nonvanishing there and having at least one actual zero elsewhere. -/
theorem exists_actualIntegralCurve_positivePowerSectionAtZeroPoint
    [Module.Finite K (nativeStructureCohomology q 1)] (hDim : topologicalKrullDim X = 1)
    (hu : ∀ i j, IsUnit (u i j)) {i : ι} (U : X.Opens) (hU : IsAffineOpen U)
    [IsIntegrallyClosed Γ(X, U)] (hUi : U ≤ O i)
    (j : Spec (CommRingCat.of K) ⟶ U.toScheme) (hj : j ≫ U.ι ≫ q = 𝟙 _)
    (a : Γ(X, U)) (ha : RingHom.ker (U.topIso.inv ≫ j.appTop).hom = Ideal.span {a})
    {d : ℕ} (hd : 0 < d) (s : actualZariskiLinePowerSections O u d) (hs : s ≠ 0)
    (hsZero : (j ≫ U.ι) (IsLocalRing.closedPoint K) ∉ nv O u s) :
    ∃ (e : ℕ) (_ : 0 < e) (t : actualZariskiLinePowerSections O u e),
      t ≠ 0 ∧ (j ≫ U.ι) (IsLocalRing.closedPoint K) ∈ nv O u t ∧
        ((nv O u t : Set X)ᶜ).Nonempty := by
  let _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  let _ : CompactSpace ↥X := QuasiCompact.compactSpace_of_compactSpace q
  let _ : IsNoetherian X := ⟨⟩
  let p := j ≫ U.ι
  let x := p (IsLocalRing.closedPoint K)
  let _ : IsClosedImmersion p := isClosedImmersion_of_comp_eq_id q p hj
  let P : X.Opens := ⟨(Set.range p)ᶜ, p.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hRange : Set.range p = {x} := by
    rw [Set.range_eq_singleton]
    intro v
    rw [show v = IsLocalRing.closedPoint K from Subsingleton.elim _ _]
  have hxP : x ∉ P := fun h ↦ h (Set.mem_range_self _)
  have hPN : (P : Set X).Nonempty := by
    by_contra h
    have hAll (y : X) : y = x := by
      by_contra hy
      apply h
      refine ⟨y, ?_⟩
      change y ∉ Set.range p
      simpa only [hRange, Set.mem_singleton_iff] using hy
    let _ : Subsingleton ↥X := ⟨fun a b => (hAll a).trans (hAll b).symm⟩
    have hz := topologicalKrullDim_zero_of_discreteTopology ↥X
    rw [hDim] at hz
    norm_num at hz
  obtain ⟨V, b, f, hV, hVU, ⟨v, hv⟩, hCover, hb, hInv'⟩ :=
    exists_actualPrincipalPoleOnAffineNeighbourhood q U hU j hj a ha P rfl
  have hxV : x ∈ V := by
    have hn : x ∈ P ⊔ V := (sup_comm P V ▸ hCover).symm ▸ Opens.mem_top x
    exact hn.resolve_left hxP
  have hVN : (V : Set X).Nonempty := ⟨x, hxV⟩
  have hOverlap : (P ⊓ V : Set X).Nonempty :=
    nonempty_preirreducible_inter P.isOpen V.isOpen hPN hVN
  have hxb : x ∉ X.basicOpen b := by
    rw [hb]
    exact fun h => hxP h.2
  have hb₀ : b ≠ 0 := by
    intro h0
    rw [h0, X.basicOpen_zero] at hb
    obtain ⟨y, hy⟩ := hOverlap
    have h : y ∈ V ⊓ P := ⟨hy.2, hy.1⟩
    rw [← hb] at h
    exact h
  have hNormal : IsIntegrallyClosed Γ(X, V) := by
    let _ : Nonempty U := ⟨j (IsLocalRing.closedPoint K)⟩
    let _ : IsDomain Γ(X, U) := inferInstanceAs (IsDomain Γ(X, U))
    have hv₀ : v ≠ 0 := by
      intro h0
      rw [hv, h0, X.basicOpen_zero] at hxV
      exact hxV
    let _ : Algebra Γ(X, U) Γ(X, V) := (rr hVU).toAlgebra
    let _ : IsLocalization.Away v Γ(X, V) :=
      hU.isLocalization_of_eq_basicOpen v (homOfLE hVU) hv
    exact isIntegrallyClosed_of_isLocalization Γ(X, V) (Submonoid.powers v)
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr hv₀))
  let hVi := hVU.trans hUi
  let c : Γ(X, V) := frame O u diag cocycle d hVi
    (openModuleRestriction (line O u d) le_top s)
  have hcOpen : X.basicOpen c = V ⊓ nv O u s :=
    (actualZariskiLinePowerSections_nonvanishing_restrict_frame O u
      (diagPow O u diag d) (cocyclePow O u cocycle d) hu hVi s).symm
  have hsNonempty : (nv O u s : Set X).Nonempty :=
    actualZariskiLinePowerSections_nonvanishing_nonempty_of_nonzero O u s
      (fun _ => NoetherianSpace.isCompact _) hs
  have hc₀ : c ≠ 0 := by
    intro h0
    have h : (V ⊓ nv O u s : Set X).Nonempty :=
      nonempty_preirreducible_inter V.isOpen (nv O u s).isOpen hVN hsNonempty
    obtain ⟨y, hy⟩ := h
    change y ∈ V ⊓ nv O u s at hy
    rw [← hcOpen, h0, X.basicOpen_zero] at hy
    exact hy
  obtain ⟨xV, hxEq⟩ : x ∈ Set.range hV.fromSpec := by
    rw [hV.range_fromSpec]
    exact hxV
  have hprime (r : Γ(X, V)) (hr : x ∉ X.basicOpen r) : r ∈ xV.asIdeal := by
    have H : xV ∉ hV.fromSpec ⁻¹ᵁ X.basicOpen r := fun h ↦ hr (hxEq ▸ h)
    rw [hV.fromSpec_preimage_basicOpen] at H
    exact not_not.mp H
  have hcPrime : c ∈ xV.asIdeal := hprime c (by
    rw [hcOpen]
    exact fun h => hsZero h.2)
  let _ : IsIntegrallyClosed Γ(X, V) := hNormal
  obtain ⟨B, hBV, m, n, w, hxB, hm, hn, hEq⟩ :=
    actualNormalCurve_matchingVanishingPowers_on_affineOpen q hDim.le
      ⟨V, hV⟩ xV hc₀ hb₀ hcPrime (hprime b hxb)
  rw [hxEq] at hxB
  have hBCov : P ⊔ B.val = ⊤ := by
    apply top_unique
    intro y _
    by_cases hy : y ∈ P
    · exact Or.inl hy
    · right
      have hy' : y = x := by simpa only [P, Opens.mem_mk, Set.mem_compl_iff, hRange,
        Set.mem_singleton_iff, not_not] using hy
      exact hy' ▸ hxB
  have hInv : rr (inf_le_left : P ⊓ V ≤ P) f * rr (inf_le_right : P ⊓ V ≤ V) b = 1 := by
    have h := congrArg (rr (inf_comm (a := P) (b := V)).le) hInv'
    rw [map_mul, map_one, ← RingHom.comp_apply, ← RingHom.comp_apply,
      ← openCoefficientRestriction_trans, ← openCoefficientRestriction_trans, mul_comm] at h
    exact h
  have hInvB : rr (inf_le_left : P ⊓ B.val ≤ P) f *
      rr (inf_le_right : P ⊓ B.val ≤ B.val) (rr hBV b) = 1 := by
    have h := congrArg (rr (inf_le_inf_left P hBV)) hInv
    rw [map_mul, map_one, ← RingHom.comp_apply, ← RingHom.comp_apply,
      ← openCoefficientRestriction_trans, ← openCoefficientRestriction_trans] at h
    rw [← RingHom.comp_apply, ← openCoefficientRestriction_trans]
    exact h
  have hFrame : frame O u diag cocycle d (hBV.trans hVi)
      (openModuleRestriction (line O u d) le_top s) = rr hBV c := by
    rw [openModuleRestriction_trans (line O u d) (le_top : V ≤ ⊤) hBV]
    exact actualZariskiGluedLine_sectionFrame_restrict O (fun i j => u i j ^ d)
      (diagPow O u diag d) (cocyclePow O u cocycle d) hVi hBV _
  obtain ⟨t, htP, htB⟩ := exists_actualZariskiLinePowerSection_of_localPoleCancellation
    O u diag cocycle q hBCov (hBV.trans hVi) m n s f (rr hBV b) w hInvB
    (hFrame.symm ▸ hEq)
  have hxT : x ∈ nv O u t := by
    have h : X.basicOpen (w : Γ(X, B.val)) = B.val ⊓ nv O u t := by
      rw [← htB]
      exact (actualZariskiLinePowerSections_nonvanishing_restrict_frame O u
        (diagPow O u diag (d * m)) (cocyclePow O u cocycle (d * m)) hu (hBV.trans hVi) t).symm
    rw [X.basicOpen_of_isUnit w.isUnit] at h
    exact (h ▸ hxB).2
  have ht₀ : t ≠ 0 := by
    intro h0
    rw [h0, map_zero, map_zero] at htB
    let _ : Nonempty B.val := ⟨⟨x, hxB⟩⟩
    exact w.ne_zero htB.symm
  obtain ⟨y, hyP, hy⟩ :=
    actualProperCurve_reciprocalRegularCoefficient_hasZero q (sup_comm P V ▸ hCover)
      f b hInv hOverlap hxV hxb
  refine ⟨d * m, Nat.mul_pos hd hm, t, ht₀, hxT, ⟨y, ?_⟩⟩
  intro hyT
  exact hy (actualZariskiLinePowerSections_nonvanishing_le_of_scaledRestriction O u
    (diagPow O u diag (d * m)) (cocyclePow O u cocycle (d * m)) hu _ t f hn htP ⟨hyP, hyT⟩)

end WP.AlgebraicGeometry.MarkedCurves
