import Papers.WP.Proof.AlgebraicGeometry.ActualNodalPositivePowerCoverFromNormalization
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedPositiveAffineCoverFromSectionWithZero
import Papers.WP.Proof.AlgebraicGeometry.ActualFramedDegreeOneSectionConversion
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionRingTotalIso

/-! Nonzero original line sections with a genuine zero on each
normalized component suffice for actual positivity on the nodal curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
  {X : Scheme.{0}} [IsNoetherian X] [X.IsSeparated] [IsReduced X]
  (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
  (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1)
  {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X)
  {ι : Type} [Finite ι] (M : X.Modules) (O : ι → X.Opens)
  (F : ∀ i, M.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))

private abbrev f := (actualGenericStalkCoproductMap X).fromNormalization
private abbrev p (j : Fin (n + 1)) := actualNormalizationComponentι q e j ≫ f (X := X)
private abbrev u (i j : ι) : Γ(X, O i ⊓ O j) := actualOpenFrameTransition O F i j
private abbrev W (j : Fin (n + 1)) (i : ι) := p q e j ⁻¹ᵁ O i
private abbrev unit (Y : Scheme.{0}) := SheafOfModules.unit Y.ringCatSheaf

/-- The actual module pulled back to each true normalized component
has a nonzero section with a genuine rational zero. -/
def ActualNormalizedFramedModuleHasZeroSections : Prop :=
  ∀ j : Fin (n + 1), ∃ (y : Spec (CommRingCat.of K) ⟶
        actualIntegralSchemeNormalization (actualReducedCurveComponent (e j)))
      (s : unit _ ⟶ (Scheme.Modules.pullback (p q e j)).obj M),
    s ≠ 0 ∧ (Scheme.Modules.pullback y).map s = 0

include hNodal hDim

set_option maxHeartbeats 3600000 in
-- Use the actual pulled-back frames to convert the module sections and preserve their genuine zero.
/-- An original framed nodal line has an affine positive power cover
when its exact normalized pullbacks have genuine sections with a zero. -/
theorem actualNodalFramedLine_affinePositiveCover_of_normalizedZeroSections
    (hCover : iSup O = ⊤) (hO : ∀ i, IsAffineOpen ((⊤ : X.Opens) ⊓ O i))
    (hOverlap : ∀ i j, IsAffineOpen ((⊤ : X.Opens) ⊓ (O i ⊓ O j)))
    (hZero : ActualNormalizedFramedModuleHasZeroSections q e M) :
    ∀ x : X, ∃ (d : ℕ) (_ : 0 < d) (s : actualZariskiLinePowerSections O (u M O F) d),
      x ∈ actualZariskiLinePowerSections_nonvanishing O (u M O F) s ∧
        IsAffineOpen (actualZariskiLinePowerSections_nonvanishing O (u M O F) s) := by
  apply actualNodalLinePower_affinePositiveCover_of_normalizedComponents q hNodal hDim e
    O (u M O F) hCover hO hOverlap (fun i j => (actualOpenFrameTransition O F i j).isUnit)
  intro j
  let N := actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))
  let Mj := (Scheme.Modules.pullback (p q e j)).obj M
  let A := W q e O j
  let G := actualRankOneFrame_pullback O F (p q e j) (Iso.refl Mj) hCover
  have hA : iSup A = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp
      (hCover.symm ▸ Opens.mem_top (p q e j x))
    exact Opens.mem_iSup.mpr ⟨i, hi⟩
  let v (i k : ι) : Γ(N, A i ⊓ A k) := actualOpenFrameTransition A G i k
  let v' : ∀ i k, Γ(N, A i ⊓ A k) :=
    actualZariskiGluedLine_restrictTransition (fun i => f (X := X) ⁻¹ᵁ O i)
      (actualZariskiGluedLine_restrictTransition O (u M O F) (f (X := X)))
      (actualNormalizationComponentι q e j)
  have hG : v = v' := by
    exact actualRankOneFrame_pullback_transition O F (p q e j) (Iso.refl Mj) hCover
  have h (x : N) : ∃ (d : ℕ) (_ : 0 < d)
      (s : actualZariskiLinePowerSections A v d),
      x ∈ actualZariskiLinePowerSections_nonvanishing A v s ∧
        IsAffineOpen (actualZariskiLinePowerSections_nonvanishing A v s) := by
    let i := actualReducedCurveComponentι (e j)
    have hI : Set.range i ∈ irreducibleComponents X := by
      rw [show i = actualReducedCurveComponentι (e j) from rfl,
        actualReducedCurveComponentι, Scheme.IdealSheafData.range_subschemeι]
      exact (e j).property
    obtain ⟨y, t, ht, hy⟩ := hZero j
    let s := actualFramedDegreeOneSection Mj A G hA t
    have hs : s ≠ 0 := actualFramedDegreeOneSection_nonzero Mj A G hA t ht
    have hAt : ((actualZariskiLinePowerSections_nonvanishing A v s :
        Set N)ᶜ).Nonempty := ⟨y (IsLocalRing.closedPoint K),
      actualFramedDegreeOneSection_not_mem_nonvanishing_of_pullback_zero Mj A G hA y t hy _⟩
    exact actualNodalNormalizedComponent_affinePositiveCover_of_sectionWithZero
      q hNodal i hI A v hA
      (fun i j => (actualOpenFrameTransition A G i j).isUnit)
      (actualOpenFrameTransition_diagonal A G)
      (fun i j k => actualOpenFrameTransition_cocycle A G i j k inf_le_left
        (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right)) Nat.one_pos s hs hAt x
  change ∀ x : N, ∃ (d : ℕ) (_ : 0 < d) (s : actualZariskiLinePowerSections A v' d),
    x ∈ actualZariskiLinePowerSections_nonvanishing A v' s ∧
      IsAffineOpen (actualZariskiLinePowerSections_nonvanishing A v' s)
  rw [← hG]
  exact h

end WP.AlgebraicGeometry.MarkedCurves
