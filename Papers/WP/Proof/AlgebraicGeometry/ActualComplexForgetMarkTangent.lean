import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneMarkTestInclusion
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskTangent
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchEvaluation
/-! A jet confined to one fibre of the original marked curve cannot move inside a mark. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

open Metric

open Deligne.MarkTest
local notation:max "pt " R:max => Spec (CommRingCat.of R)
variable {R : Type} [CommRing R] (G : StableMarkedCurveFamily (pt R) g n)
local notation "X" => G.prestable.curve
local notation "π₁" => G.prestable.projection

theorem coefficient_jet (U : (X).affineOpens) (t : Γ(X, U.val))
    (ht : (actualStableMarkingDivisorIdeal G).ideal U = Ideal.span {t})
    (a : Jet.D ⟶ X) (ha : ⊤ ≤ a ⁻¹ᵁ U.val) (w : Point (pt R))
    (hw : a ≫ π₁ = Jet.base ≫ w) (hn : a ≠ Jet.base ≫ Jet.red ≫ a) :
    actualMarkedOpenEvaluation a U.val ha t ≠ 0 := by
  let _ := Deligne.Adjunction.separated G
  intro he
  obtain ⟨i, hi⟩ := (test G a U ha t ht).mp he
  rw [hw] at hi
  apply hn
  rw [hi, Category.assoc, ← Category.assoc Jet.red, Jet.section_eq, Category.id_comp]

theorem coefficient_tangent (U : (X).affineOpens) (t : Γ(X, U.val))
    (ht : (actualStableMarkingDivisorIdeal G).ideal U = Ideal.span {t})
    {z : Model 1} [IsAffine U.val] {b : Model 1 → Point U.val}
    (hb : AnalyticPoints b z) (v : Model 1) (w : Point (pt R))
    (hw : (Jet.point hb v ≫ U.val.ι) ≫ π₁ = Jet.base ≫ w)
    (hn : Jet.point hb v ≠ Jet.point hb 0) :
    Jet.read (Jet.point hb v) (U.val.topIso.inv t) ≠ 0 := by
  let a := Jet.point hb v ≫ U.val.ι
  have ha : ⊤ ≤ a ⁻¹ᵁ U.val := by
    rw [show a = Jet.point hb v ≫ U.val.ι from rfl, Scheme.Hom.comp_preimage]
    simp
  have h : a ≠ Jet.base ≫ Jet.red ≫ a := by
    intro he
    apply hn
    apply (cancel_mono U.val.ι).mp
    unfold a at he
    rwa [← Category.assoc Jet.red, Jet.point_red, ← Category.assoc, ← Jet.point_zero hb] at he
  have h₀ := coefficient_jet G U t ht a ha w hw h
  rw [actualMarkedOpenEvaluation_factorization a U.val ha (Jet.point hb v) rfl] at h₀
  exact h₀

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
