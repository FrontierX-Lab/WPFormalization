import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedPointEquivalence

/-! The sheet set of the supported trace, indexed by actual isomorphisms
of marked fibres, with every automorphism counted separately. -/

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

variable {R : P.Pairs} {i j : Index Y} {x : Model d} {K : Set (Model d)}

abbrev Sheets (P : Pieces Y d) (i j : Index Y) (x : Model d) (K : Set (Model d)) :=
  Σ y : K, P.curve i x ⟶ P.curve j y.val

variable (R) (hx : x ∈ (P i).coordinates.domain) (hK : K ⊆ (P j).coordinates.domain)

def valueOf (v : P.Sheets i j x K) :
    Point (R i j).W := (realizes_iso R hx (hK v.1.property) v.2).exists.choose

theorem valueOf_spec (v : P.Sheets i j x K) :
    (P.comparisonOfIso hx (hK v.1.property) v.2).Factors (R i j).span
      (valueOf R hx hK v) :=
  (realizes_iso R hx (hK v.1.property) v.2).exists.choose_spec

def toFibre (v : P.Sheets i j x K) : Fibre R i j x K :=
  ⟨(v.1.val, valueOf R hx hK v), v.1.property, (valueOf_spec R hx hK v).1,
    (valueOf_spec R hx hK v).2.1⟩

theorem toFibre_bijective : Function.Bijective (toFibre R hx hK) := by
  constructor
  · rintro ⟨y, a⟩ ⟨z, b⟩ he
    have h : y = z := Subtype.ext (congrArg (fun v => v.val.1) he)
    subst z
    have e : valueOf R hx hK ⟨y, a⟩ = valueOf R hx hK ⟨y, b⟩ :=
      congrArg (fun v => v.val.2) he
    have h₁ := valueOf_spec R hx hK ⟨y, a⟩
    rw [e] at h₁
    have h₂ := valueOf_spec R hx hK ⟨y, b⟩
    have hab : a = b := unique_iso_of_point hx (hK y.property) h₁ h₂
    rw [hab]
  · intro v
    obtain ⟨a, ha⟩ := exists_iso_of_point hx (hK v.property.1) v.property.2.1 v.property.2.2
    let z : P.Sheets i j x K := ⟨⟨v.val.1, v.property.1⟩, a⟩
    refine ⟨z, Subtype.ext (Prod.ext rfl ?_)⟩
    exact (realizes_iso R hx (hK v.property.1) a).unique (valueOf_spec R hx hK z) ha

def sheetEquiv : P.Sheets i j x K ≃ Fibre R i j x K :=
  Equiv.ofBijective _ (toFibre_bijective R hx hK)

theorem sheet_scalar (v : P.Sheets i j x K) (k : Fin n) :
    factor R i j k (sheetEquiv R hx hK v).val.2 = scalarOf (P := P) v.2 k :=
  factor_point hx (hK v.1.property) v.2 (valueOf_spec R hx hK v) k

end Pieces

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
