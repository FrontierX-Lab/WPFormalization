import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedIntegralSheets

/-! Reverse summation using the same comparison scheme, with each point counted exactly once. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

local notation "ground" => Spec (CommRingCat.of ℂ)
variable {g n d : ℕ} {ι : Type}
variable {Y : ι → Family g n}

namespace Pieces

variable {P : Pieces Y d}

variable (R : P.Pairs) (u : Cutoff P) (j : Index Y) {y : Model d}

def incoming (y : Model d) : Set (Values R u.target j) := {a | a.1 ∈ u.support ∧
  a.2 ≫ (R u.target j).span.left = (P u.target).coordinates.point a.1 ∧
  a.2 ≫ (R u.target j).span.right = (P j).coordinates.point y}

variable (hy : y ∈ (P j).coordinates.domain)

def reverseValue (a : P.Sheets j u.target y u.support) :=
  (realizes_iso R (u.inside a.1.property) hy (inv a.2)).exists.choose

theorem reverse_spec (a : P.Sheets j u.target y u.support) :
    (P.comparisonOfIso (u.inside a.1.property) hy (inv a.2)).Factors (R u.target j).span
      (reverseValue R u j hy a) :=
  (realizes_iso R (u.inside a.1.property) hy (inv a.2)).exists.choose_spec

def reverseSheet (a : P.Sheets j u.target y u.support) : incoming R u j y :=
  ⟨(a.1.val,reverseValue R u j hy a),a.1.property,
    (reverse_spec R u j hy a).1,(reverse_spec R u j hy a).2.1⟩

theorem reverse_bijective : Function.Bijective (reverseSheet R u j hy) := by
  constructor
  · rintro ⟨x,a⟩ ⟨z,b⟩ he
    have h : x = z := Subtype.ext (congrArg (fun v => v.val.1) he)
    subst z
    have e : reverseValue R u j hy ⟨x,a⟩ = reverseValue R u j hy ⟨x,b⟩ :=
      congrArg (fun v => v.val.2) he
    have h₁ := reverse_spec R u j hy ⟨x,a⟩
    rw [e] at h₁
    have h₂ := reverse_spec R u j hy ⟨x,b⟩
    have hab : inv a = inv b := unique_iso_of_point (u.inside x.property) hy h₁ h₂
    have heq : a = b := by simpa using congrArg (fun t => inv t) hab
    rw [heq]
  · intro v
    obtain ⟨a,ha⟩ := exists_iso_of_point (u.inside v.property.1) hy v.property.2.1 v.property.2.2
    let z : P.Sheets j u.target y u.support := ⟨⟨v.val.1,v.property.1⟩,inv a⟩
    refine ⟨z, Subtype.ext (Prod.ext rfl ?_)⟩
    have h : inv z.2 = a := by simp [z]
    have hz := reverse_spec R u j hy z
    rw [h] at hz
    exact (realizes_iso R (u.inside v.property.1) hy a).unique hz ha

include hy in
theorem incoming_finite : Finite (incoming R u j y) := by
  let _ := fibre_finite R hy u.compact u.inside
  let _ := Finite.of_equiv _ (sheetEquiv R hy u.inside).symm
  exact Finite.of_surjective _ (reverse_bijective R u j hy).surjective

def back (S : Set (RealModel d)) (z : RealModel d) : ℝ :=
  ∑ᶠ a : incoming R u j (complexify d z), S.indicator u.realWeight ((complexify d).symm a.val.1)

theorem back_full {z : RealModel d} (hz : complexify d z ∈ (P j).coordinates.domain) :
    back R u j u.realSupport z = realMass R j u z := by
  rw [realMass, mass_sheets R u hz, back]
  symm
  apply finsum_eq_of_bijective (reverseSheet R u j hz) (reverse_bijective R u j hz)
  intro a
  have h : (complexify d).symm a.1.val ∈ u.realSupport := by
    change complexify d ((complexify d).symm a.1.val) ∈ u.support
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact a.1.property
  change _ = u.realSupport.indicator u.realWeight ((complexify d).symm a.1.val)
  rw [Set.indicator_of_mem h]
  exact (congrArg u.weight ((complexify d).apply_symm_apply a.1.val)).symm

end Pieces

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
