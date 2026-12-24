import Papers.WP.Proof.AlgebraicGeometry.ActualIntegralCurvePositiveSectionAtZeroPoint
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedFiniteSupportAffineComplement
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedPrescribedCartierPoint

/-! A single genuine positive section with a zero on an original
normalized component gives a genuine affine positive cover of it. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev rr {X : Scheme.{0}} {U V : X.Opens} (h : V ≤ U) := openCoefficientRestriction h

set_option maxHeartbeats 2200000 in
-- Check every original closed point and use the true geometric Jacobson topology.
/-- A genuine nonzero framed positive power section on a normalized
original component, with a nonempty zero locus, gives an affine
nonvanishing cover of that original component by true positive sections. -/
theorem actualNodalNormalizedComponent_affinePositiveCover_of_sectionWithZero
    {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X A : Scheme.{0}} [IsNoetherian X]
    [IsReduced X] [IsReduced A] (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
    (hNodal : AtWorstNodal q) (i : A ⟶ X) [IsClosedImmersion i]
    (hI : Set.range i ∈ irreducibleComponents X) :
    let _ : IsIntegral A := actualReducedClosedComponent_isIntegral i hI
    let N := actualIntegralSchemeNormalization A
    ∀ {ι : Type} (O : ι → N.Opens) (u : ∀ a b, Γ(N, O a ⊓ O b)),
      iSup O = ⊤ → (∀ a b, IsUnit (u a b)) →
      (∀ a, rr (show O a ≤ O a ⊓ O a from le_inf le_rfl le_rfl) (u a a) = 1) →
      (∀ a b c,
        let T := O a ⊓ (O b ⊓ O c)
        rr (show T ≤ O a ⊓ O b from le_inf inf_le_left
          (inf_le_right.trans inf_le_left)) (u a b) *
          rr (show T ≤ O b ⊓ O c from inf_le_right) (u b c) =
          rr (show T ≤ O a ⊓ O c from le_inf inf_le_left
            (inf_le_right.trans inf_le_right)) (u a c)) →
      ∀ {d : ℕ}, 0 < d → ∀ (s : actualZariskiLinePowerSections O u d), s ≠ 0 →
      ((actualZariskiLinePowerSections_nonvanishing O u s : Set N)ᶜ).Nonempty →
      ∀ x : N, ∃ (e : ℕ) (_ : 0 < e) (t : actualZariskiLinePowerSections O u e),
        x ∈ actualZariskiLinePowerSections_nonvanishing O u t ∧
          IsAffineOpen (actualZariskiLinePowerSections_nonvanishing O u t) := by
  intro hA N ι O u hO hu hdg hc d hd s hs hZ x
  let _ : IsIntegral A := hA
  let ν := actualIntegralSchemeNormalizationMap A
  let r := ν ≫ i ≫ q
  let _ : IsFinite ν := actualIntegralSchemeNormalizationMap_finite (i ≫ q)
  let _ : IsProper r := inferInstanceAs (IsProper (ν ≫ (i ≫ q)))
  let _ : JacobsonSpace ↥N := LocallyOfFiniteType.jacobsonSpace r
  have hAd := actualNodal_closedComponent_dimension_eq_one q hNodal i hI
  have hNd := actualIntegralCurveNormalization_dimension_eq_one (i ≫ q) hAd
  let _ : Module.Finite K (nativeStructureCohomology r 1) :=
    actualProperIntegralCurve_nativeH1_finite r hNd
  let NV {e : ℕ} := actualZariskiLinePowerSections_nonvanishing O u (d := e)
  let D := {z : (e : ℕ) × actualZariskiLinePowerSections O u e //
    0 < z.1 ∧ IsAffineOpen (NV z.2)}
  let V : N.Opens := ⨆ z : D, NV z.val.2
  have hClosed (y : N) (hy : IsClosed ({y} : Set N)) : y ∈ V := by
    by_cases hyS : y ∈ NV s
    · have hAffine :=
        actualNodalNormalizedComponent_nonvanishing_isAffine_of_nonemptyZeros
          q hNodal i hI O u s hs hZ
      exact Opens.mem_iSup.mpr ⟨⟨⟨d, s⟩, hd, hAffine⟩, hyS⟩
    · let p := pointOfClosedPoint r y hy
      have hp : p ≫ r = 𝟙 _ := pointOfClosedPoint_comp r y hy
      have hyP : p (IsLocalRing.closedPoint K) = y := pointOfClosedPoint_apply r y hy _
      obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (hO.symm ▸ Opens.mem_top y)
      have hPoint : p (IsLocalRing.closedPoint K) ∈ O j := hyP.symm ▸ hj
      obtain ⟨W, hW, pW, a, hWj, hNormal, hpW, ha⟩ :=
        actualIntegralCurveNormalization_prescribed_principalRationalPoint_subopen
          (i ≫ q) hAd p hp (O j) hPoint
      let _ : IsIntegrallyClosed Γ(N, W) := hNormal
      have hpWr : pW ≫ W.ι ≫ r = 𝟙 _ := by rw [← Category.assoc, hpW, hp]
      have hPointWr : (pW ≫ W.ι) (IsLocalRing.closedPoint K) = y := by rw [hpW, hyP]
      obtain ⟨e, he, t, ht, hyt, hZero⟩ :=
        exists_actualIntegralCurve_positivePowerSectionAtZeroPoint
          r O u hdg hc hNd hu W hW hWj pW hpWr a ha hd s hs (hPointWr.symm ▸ hyS)
      have hAffine :=
        actualNodalNormalizedComponent_nonvanishing_isAffine_of_nonemptyZeros
          q hNodal i hI O u t ht hZero
      exact Opens.mem_iSup.mpr ⟨⟨⟨e, t⟩, he, hAffine⟩, hPointWr ▸ hyt⟩
  have hxV : x ∈ V := by
    by_contra h
    obtain ⟨y, hyV, hy⟩ :=
      nonempty_inter_closedPoints (Z := (V : Set N)ᶜ)
        ⟨x, h⟩ V.isOpen.isClosed_compl.isLocallyClosed
    exact hyV (hClosed y hy)
  obtain ⟨⟨⟨e, t⟩, he, hAffine⟩, hMem⟩ := Opens.mem_iSup.mp hxV
  exact ⟨e, he, t, hMem, hAffine⟩

end WP.AlgebraicGeometry.MarkedCurves
