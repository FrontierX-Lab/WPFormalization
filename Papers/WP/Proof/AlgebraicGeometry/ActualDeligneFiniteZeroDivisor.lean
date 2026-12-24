import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFiniteZeroRegular

/-! Recover the actual split divisor from the finite reduced zero
scheme, without choosing any order on nearby zeros in the family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.GroundSections WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split

local notation:max "pt " K:max => Spec (CommRingCat.of K)

open ArbitraryLogarithmic WP.Geometry.Prestable

variable {X Y Z : Scheme.{0}} {ι : Type}

namespace Vanishing

variable {R : Type} [Field R] {g n d : ℕ}
    (F : StableMarkedCurveFamily (pt R) g n)
local notation "A" => actualStableLogarithmicFiniteFrames_arbitraryBase F
local notation "q" => F.prestable.projection
local notation "X₀" => F.prestable.curve


attribute [local instance] immersion Divisor.finite Divisor.reduced Divisor.closed

variable (v : actualStablePowerPiece F d)
local notation "Z₀" => Scheme.IdealSheafData.subscheme (ideal F v)
local notation "t₀" => readSection F v

theorem avoids [Finite ↥Z₀] (C : Set X₀) (hC : C ∈ irreducibleComponents X₀) :
    hC.1.genericPoint ∉ Set.range (ideal F v).subschemeι := by
  let _ := stable_noetherian F
  let _ : IsProper q := F.prestable.proper
  exact misses q _ (stable_fibre F).dimension (stable_fibre F).constants.surjective C hC

theorem equation [Finite ↥Z₀] :
    Equation (charts F) (coeff F) (ideal F v).subschemeι t₀ := by
  let _ := stable_noetherian F
  let _ := stable_reduced F
  apply zero_equation (charts F) (coeff F) t₀ (affine F)
  intro i
  apply regular
  intro C hC h
  have he : (ideal F v).ideal ⟨W (charts F) i,affine F i⟩ = Ideal.span {(t₀).val i} :=
    zero_ideal (charts F) (coeff F) t₀ (affine F) i
  have hh := avoids F v C hC
  rw [Scheme.IdealSheafData.range_subschemeι] at hh
  exact not_not.mp ((local_support (ideal F v) (affine F i) _ he h).not.mp hh)

def divisor [Finite ↥Z₀] [IsReduced Z₀] : Divisor F d where
  Z := Z₀
  finite := inferInstance
  reduced := inferInstance
  f := (ideal F v).subschemeι
  closed := inferInstance
  lft := by
    let _ : IsProper q := F.prestable.proper
    infer_instance
  sectionValue := t₀
  equation := equation F v
  meets C hC := outside (opens F) (units F) t₀ (unit F) (frame_affine F)
    (ideal F v).subschemeι (A).covers (equation F v) (avoids F v C hC)

theorem divisor_eqn [IsAlgClosed R] [Finite ↥Z₀] [IsReduced Z₀] :
    (divisor F v).toCut.eqn = v.val := section_eq F v

theorem ideal_of_divisor [IsAlgClosed R] (D : Divisor F d) (h : D.toCut.eqn = v.val) :
    ideal F v = D.f.ker :=
  ideal_eq F (v := v) (t := D.sectionValue) h D.f D.equation

theorem finite_of_divisor [IsAlgClosed R] (D : Divisor F d) (h : D.toCut.eqn = v.val) :
    Finite ↥Z₀ ∧ IsReduced Z₀ := by
  rw [ideal_of_divisor F v D h]
  let e : D.Z ≅ D.f.ker.subscheme := asIso D.f.toImage
  exact ⟨Finite.of_injective e.inv e.inv.isOpenEmbedding.injective,
    isReduced_of_isOpenImmersion e.inv⟩

end Vanishing

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
