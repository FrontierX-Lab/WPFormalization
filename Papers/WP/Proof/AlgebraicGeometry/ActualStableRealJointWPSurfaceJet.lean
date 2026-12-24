import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreOldJet
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskMeromorphic

/-! The local canonical section has a well-defined analytic coefficient in each disk. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open WP.Geometry.Prestable WP.Geometry.SectionConormal
open WP.Geometry.IntrinsicConormalMatching.Coherence
open WP.AlgebraicGeometry.CurveGenus Deligne Deligne.Retained Deligne.Retained.Valuation

local notation "K₀" => Spec (CommRingCat.of ℂ)
namespace Surface
namespace Genus
open Vertical Deligne.Sections Deligne.Graph

variable {X : Scheme.{0}} [X.IsSeparated] {p : X ⟶ K₀}
  (D : Disk p) (A : ∀ q : X, ActualRelativeCanonicalModuleFrame p q) (q : X)

def jet (t : Γ(X, (A q).originalOpen)) : Γ(X, (A q).originalOpen) :=
  actualCanonicalModuleAtlasLine_sectionFrame A (le_refl _)
    (actualValuationAtlasDerivative A (A q).originalOpen_isAffine le_rfl t)

def Scale (z c : ℂ) : Prop :=
  ∀ t : Γ(X, (A q).originalOpen), deriv (D.readOn t) z = D.readOn (jet A q t) z * c


variable {g n : ℕ} {F : StableMarkedCurveFamily K₀ g (n + 1)}
    (B : AtMark F) [F.prestable.curve.IsSeparated]
    (M : ∀ y : F.prestable.curve, ActualRelativeCanonicalModuleFrame F.prestable.projection y)
    (i j : F.prestable.curve) (a : conormal (F.prestable.marks 0) ≅
      (Scheme.Modules.pullback (F.prestable.marks 0)).obj (actualCanonicalModuleAtlasLine M))
    (ha : Adjunction.Along M (F.prestable.marks 0) a.hom)
local notation "m" => F.prestable.marks 0
local notation "e₀" => Iso.hom (Scheme.ΓSpecIso (CommRingCat.of ℂ))

include ha in
theorem scale_pointed (hi : ⊤ ≤ m ⁻¹ᵁ (M i).originalOpen)
    (hj : ⊤ ≤ m ⁻¹ᵁ (M j).originalOpen) :
    ∃ c, Scale B.D M i 0 c ∧ Scale B.D M j 0 (B.D.ratio M i j 0 * c) := by
  let U := (M i).originalOpen ⊓ (M j).originalOpen
  have hu : ⊤ ≤ m ⁻¹ᵁ U := le_inf hi hj
  obtain ⟨x, hx⟩ := Retained.Chart.inside F 0 U (top_unique hu)
  let r : unit K₀ ≅ markedCotangent F 0 := (a ≪≫ Omega.frame M i m hi).symm
  let b := a.inv ≫ r.inv
  let c := e₀ (Omega.read M i m hi b) * B.frameValue x r
  have hl (q : F.prestable.curve) (h : ⊤ ≤ m ⁻¹ᵁ (M q).originalOpen)
      (l : U ≤ (M q).originalOpen) :
      Scale B.D M q 0 (e₀ (Omega.read M q m h b) * B.frameValue x r) := by
    intro t
    have hs : ⊤ ≤ B.D.point 0 ⁻¹ᵁ (M q).originalOpen := by rw [B.center]; exact h
    rw [open_jet B x r M q a ha h (hx.trans l), B.D.readOn_eq _ hs, mul_assoc]
    revert hs
    rw [B.center]
    exact fun _ => rfl
  refine ⟨c, hl i hi inf_le_left, ?_⟩
  have he : e₀ (Omega.read M j m hj b) * B.frameValue x r = B.D.ratio M i j 0 * c := by
    have hs : ⊤ ≤ B.D.point 0 ⁻¹ᵁ U := by rw [B.center]; exact hu
    rw [Omega.transition M i m j hi hj b hu, map_mul (e₀).hom, mul_assoc,
      B.D.read_ratio M i j inf_le_left inf_le_right hs]
    revert hs
    rw [B.center]
    exact fun _ => rfl
  rw [← he]
  exact hl j hj inf_le_right

end Genus
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
