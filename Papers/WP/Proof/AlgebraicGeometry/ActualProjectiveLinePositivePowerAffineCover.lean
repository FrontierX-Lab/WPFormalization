import Papers.WP.Proof.AlgebraicGeometry.ActualProjectiveLinePositivePowerBasicOpens
import Papers.WP.Proof.AlgebraicGeometry.ActualProjectiveLinePositivePowerGeneration

/-! The true nonvanishing loci of the two original chart-unit global sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveLineSpecialPoints
open WP.Geometry.NonzeroProjectiveLine
open scoped WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine

namespace WP.AlgebraicGeometry.ProjectiveH1

variable (K : Type) [Field K]

private abbrev X := projectiveLine K
private abbrev O (i : Bool) := (linePolynomialChart K i).opensRange
private abbrev W := (lineOverlap K).opensRange
private abbrev M (d : ℕ) := actualProjectiveLinePositivePower K d

private abbrev chartCoefficient {d : ℕ} (s : Γ(M K d, (⊤ : (X K).Opens))) (i : Bool) :
    Γ(X K, O K i) :=
  actualOpenFrameSections (actualProjectiveLinePositivePower_chartFrame K d i) le_rfl
    (((M K d).val.map (homOfLE le_top).op).hom s)

/-- The nonvanishing open of a global section, read through the actual unit
frames of the original geometry. -/
def actualProjectiveLinePositivePower_nonvanishing {d : ℕ}
    (s : Γ(M K d, (⊤ : (X K).Opens))) : (X K).Opens :=
  ⨆ i, (X K).basicOpen (chartCoefficient K s i)

private theorem hW (i : Bool) : W K ≤ O K i := by
  change (lineOverlap K).opensRange ≤ O K i
  rw [lineOverlap_range]
  cases i
  · exact inf_le_left
  · exact inf_le_right

private abbrev res (i : Bool) : Γ(X K, O K i) →+* Γ(X K, W K) :=
  ((X K).presheaf.map (homOfLE (hW K i)).op).hom

private abbrev a (d : ℕ) (i b : Bool) : Γ(X K, O K b) :=
  if i = b then 1 else linePositivePowerChartCoordinate K b ^ d

private theorem matching (d : ℕ) (i : Bool) :
    res K true (a K d i true) =
      linePositivePowerTransition K d * res K false (a K d i false) := by
  obtain ⟨h₀,h₁⟩ := linePositivePower_chartUnit_pairs K d
  cases i
  · exact h₀
  · exact h₁

/-- Each original affine chart is precisely the nonvanishing locus of an
actual section of each strictly positive standard power line. -/
theorem actualProjectiveLinePositivePower_exists_chartNonvanishing {d : ℕ}
    (hd : 0 < d) (i : Bool) :
    ∃ s : Γ(M K d, (⊤ : (X K).Opens)),
      actualProjectiveLinePositivePower_nonvanishing K s = O K i := by
  obtain ⟨s, hs⟩ := actualProjectiveLinePositivePower_exists_globalSection K d
    (a K d i) (matching K d i)
  have hCoeff (b : Bool) : chartCoefficient K s b = a K d i b := hs b
  refine ⟨s, ?_⟩
  unfold actualProjectiveLinePositivePower_nonvanishing
  simp_rw [hCoeff]
  apply le_antisymm
  · apply iSup_le
    intro b
    by_cases hb : i = b
    · subst b
      simp [a]
    · simp only [a, ite_eq_right hb, linePositivePowerChartCoordinate_basicOpen K b hd]
      exact hW K i
  · calc
      O K i = (X K).basicOpen (a K d i i) := by simp [a]
      _ ≤ ⨆ b, (X K).basicOpen (a K d i b) :=
        le_iSup (fun b => (X K).basicOpen (a K d i b)) i

/-- Every original point has an affine nonvanishing neighborhood of a
global section of every strictly positive standard power line. -/
theorem actualProjectiveLinePositivePower_hasAffinePositiveCover {d : ℕ} (hd : 0 < d)
    (x : X K) :
    ∃ s : Γ(M K d, (⊤ : (X K).Opens)),
      IsAffineOpen (actualProjectiveLinePositivePower_nonvanishing K s) ∧
        x ∈ actualProjectiveLinePositivePower_nonvanishing K s := by
  have hCover : iSup (O K) = ⊤ := (lineTwoChartCover K).iSup_opensRange
  have hx : x ∈ iSup (O K) := hCover.symm ▸ Opens.mem_top x
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx
  obtain ⟨s,hs⟩ := actualProjectiveLinePositivePower_exists_chartNonvanishing K hd i
  exact ⟨s, hs ▸ isAffineOpen_opensRange (linePolynomialChart K i), hs ▸ hi⟩

end WP.AlgebraicGeometry.ProjectiveH1
