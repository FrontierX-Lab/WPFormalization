import Papers.WP.Proof.AlgebraicGeometry.ActualPositiveGradedPrimeAvoidance
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalSingularLocusFinite
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjAffineSubcover

/-! Positive pencil neighbourhoods from the original homogeneous opens. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K B A : Type} [Field K] [Infinite K] [CommRing B] [CommRing A] [Algebra B A]
    (φ : K →+* B) (G : ℕ → Submodule B A) [GradedRing G]

private theorem positiveAt (x : Proj G) :
    ∃ d : ℕ, 0 < d ∧ ∃ a ∈ G d, a ∉ x.asHomogeneousIdeal.toIdeal := by
  let U := Proj.affineOpenCover G
  let i : Σ m : PNat, G m := U.idx x
  have hx := U.covers x
  change x ∈ (Proj.awayι G i.2.val i.2.2 i.1.2).opensRange at hx
  rw [Proj.opensRange_awayι] at hx
  exact ⟨i.1, i.1.2, i.2, i.2.2, hx⟩

include φ in
/-- Both homogeneous elements belong to the original graded algebra. They are chosen
before any localization or extension of the ground field of the given fibre. -/
theorem exists_actualNodalFibreTwoPositiveOpens {L : Type} [Field L]
    {X : Scheme.{0}} [NoetherianSpace X] (q : X ⟶ Spec (CommRingCat.of L))
    (nodal : AtWorstNodal q) (j : X ⟶ Proj G) :
    ∃ (d : ℕ) (_ : 0 < d), ∃ a ∈ G d, ∃ b ∈ G d,
      ∀ x : X, j x ∈ Proj.basicOpen G a ∨ j x ∈ Proj.basicOpen G b := by
  classical
  let P (x : X) := (j x).asHomogeneousIdeal.toIdeal
  have avoid := exists_actualPositiveGradedPrimeAvoidance φ G P
    (fun x => (j x).isPrime) (fun x => positiveAt G (j x))
  let gen (Z : ↥(irreducibleComponents X)) := Z.property.1.genericPoint
  have hgen : (Set.range gen).Finite := by
    let : Finite ↥(irreducibleComponents X) :=
      (NoetherianSpace.finite_irreducibleComponents (α := ↥X)).to_subtype
    exact Set.finite_range gen
  obtain ⟨d, hd, a, ha, h₁⟩ := avoid _ hgen
  let U := j ⁻¹ᵁ Proj.basicOpen G a
  have hU : ((U : Set X)ᶜ).Finite := actualNodalCurve_outsideGenericOpen_finite
    q nodal U (fun Z hZ => h₁ _ ⟨⟨Z, hZ⟩, rfl⟩)
  obtain ⟨e, he, b, hb, h₂⟩ := avoid _ hU
  refine ⟨e * d, Nat.mul_pos he hd, a ^ e, ?_, b ^ d, ?_, ?_⟩
  · simpa only [Nat.nsmul_eq_mul] using SetLike.pow_mem_graded e ha
  · simpa only [Nat.nsmul_eq_mul, Nat.mul_comm d e] using SetLike.pow_mem_graded d hb
  · intro x
    rw [Proj.basicOpen_pow G a e he, Proj.basicOpen_pow G b d hd]
    exact or_iff_not_imp_left.mpr (fun h => h₂ x h)

end WP.AlgebraicGeometry.MarkedCurves

end

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] {X : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of R)) [IsProper q] (z : Spec (CommRingCat.of R))

private theorem shrink (U : X.Opens) (h : ∀ x : q.fiber z, q.fiberι z x ∈ U) :
    ∃ r : R, r ∉ z.asIdeal ∧ q ⁻¹ᵁ PrimeSpectrum.basicOpen r ≤ U := by
  let bad := q '' ((U : Set X)ᶜ)
  have hclosed : IsClosed bad := q.isClosedMap _ U.2.isClosed_compl
  have hz : z ∈ badᶜ := by
    rintro ⟨x, hx, e⟩
    have hy : x ∈ Set.range (q.fiberι z) := by
      rw [q.range_fiberι]
      exact e
    obtain ⟨y, rfl⟩ := hy
    exact hx (h y)
  obtain ⟨_, ⟨r, rfl⟩, hr, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hz hclosed.isOpen_compl
  refine ⟨r, hr, ?_⟩
  intro x hx
  by_contra hu
  exact hsub (show q x ∈ PrimeSpectrum.basicOpen r from hx) ⟨x, hu, rfl⟩

variable {ι : Type} [Finite ι] (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))
    (hO : ∀ i, IsAffineOpen ((⊤ : X.Opens) ⊓ O i))
    (hJ : ∀ i j, IsAffineOpen ((⊤ : X.Opens) ⊓ (O i ⊓ O j)))
    (hu : ∀ i j, IsUnit (u i j))

local notation "G" => actualZariskiLineSectionRing_grade O u
local notation "L" => actualZariskiLinePowerSections O u
local notation "W" => actualZariskiLinePowerSections_nonvanishing O u

include hO hJ hu in
/-- The two sections already live on the original curve. Restrict only the ground
to remove their common zero locus. The resulting neighbourhood contains the selected prime. -/
theorem exists_actualPositivePowerPencilNeighbourhood {K : Type} [Field K] [Infinite K]
    (φ : K →+* R) [NoetherianSpace (q.fiber z)]
    (hn : AtWorstNodal (q.fiberToSpecResidueField z))
    (cover : ∀ x : X, ∃ (d : ℕ) (_ : 0 < d) (s : L d), IsAffineOpen (W s) ∧ x ∈ W s) :
    ∃ r : R, r ∉ z.asIdeal ∧ ∃ (d : ℕ) (_ : 0 < d) (s t : L d),
      IsAffineOpen (W s) ∧ IsAffineOpen (W t) ∧
      q ⁻¹ᵁ PrimeSpectrum.basicOpen r ≤ W s ⊔ W t := by
  have hc : actualZariskiLineSectionProj_hasPositiveCover O u := by
    intro x
    obtain ⟨d, hd, s, _, hx⟩ := cover x
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    exact ⟨d, hd, s, i, hi⟩
  let j := actualZariskiLineSectionProj_comparison O u hu hc
  let ψ := (affineGroundConstantsTop q).hom.comp φ
  obtain ⟨d, hd, _, ⟨s, rfl⟩, _, ⟨t, rfl⟩, hp⟩ :=
    exists_actualNodalFibreTwoPositiveOpens ψ G (q.fiberToSpecResidueField z)
      hn (q.fiberι z ≫ j)
  have h : ∀ x : q.fiber z, q.fiberι z x ∈ W s ⊔ W t := by
    intro x
    rw [← actualZariskiLineSectionProj_comparison_preimage O u s hd hu hc,
      ← actualZariskiLineSectionProj_comparison_preimage O u t hd hu hc]
    exact hp x
  obtain ⟨r, hr, hsub⟩ := shrink q z _ h
  have ha := actualZariskiLineSectionProj_isAffineOpen_nonvanishing_of_affinePositiveSubcover
    O u hO hJ hu q cover (d := d)
  exact ⟨r, hr, d, hd, s, t, ha s hd, ha t hd, hsub⟩

end WP.AlgebraicGeometry.MarkedCurves

end
