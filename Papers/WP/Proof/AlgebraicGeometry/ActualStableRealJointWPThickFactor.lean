import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickScalar

/-! Analytic reading of the differential of the trinion projection. -/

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



namespace Tail


open SepTree.Cutting
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
local notation "P" => Scheme.Modules.pullback


variable (C : StableMarkedCurveFamily k 0 3) (A : Family 0 (n + 1))
    [IsAffine A.base] [IsReduced A.base] (x : Point A.base)

open WP.Geometry.SectionConormal.BaseChange WP.Geometry.IntrinsicConormalMatching.Coherence
open WP.Geometry.ModuleHomSheaf.Pullback
open Fibre.MarkDisk StableReal.Joint StableReal.Joint.Surface
open Deligne Deligne.Sections Deligne.Retained Deligne.Retained.Valuation

variable (X : StableMarkedCurveFamily k g (n + 1)) (Z : AtMark X)
    (u : X.prestable.curve ⟶ C.prestable.curve)
    (h : X.prestable.marks 0 ≫ u = 𝟙 k ≫ C.prestable.marks 0)
    (a : Retained.Chart C 0) (b : Retained.Chart X 0)
    (s : unit k ≅ markedCotangent C 0) (r : unit k ≅ markedCotangent X 0)

local notation "σ" => C.prestable.marks 0
local notation "τ" => X.prestable.marks 0
local notation "e₀" => Iso.hom (Scheme.ΓSpecIso (CommRingCat.of ℂ))

local notation "F" => Derivative.image (σ) (τ) s u (𝟙 k) h

theorem apply_scalar (v : Γ(k, ⊤)) (l : unit k ⟶ unit k) :
    (e₀) (l.app ⊤ v) = (e₀) v * (e₀) (unitCoefficient l) := by
  have ht : l.app ⊤ v = v • l.app ⊤ (1 : Γ(k, ⊤)) := by
    change l.app ⊤ v = v • (l.val.app (Opposite.op ⊤)).hom (1 : Γ(k, ⊤))
    rw [← map_smul]
    change l.app ⊤ v = l.app ⊤ (show Γ(k, ⊤) from v * 1)
    rw [mul_one]
  rw [ht]
  exact map_mul (e₀).hom v (unitCoefficient l)

theorem read_scalar (l : b.U.val ≤ u ⁻¹ᵁ a.U.val) :
    deriv (Z.D.readOn (u.appLE _ _ l a.t)) 0 * (a.psiUnit s : ℂ) =
      e₀ (unitCoefficient ((F) ≫ r.inv)) * Z.frameValue b r := by
  let w := send u (WP.Geometry.SectionConormal.Comparison.beta (σ) (τ) u (𝟙 k) h)
    l a.generator
  have hw : (show Γ(X.prestable.curve, b.U.val) from (inclusion (τ)).app _ w) =
      u.appLE _ _ l a.t :=
    (ideal_value (σ) (τ) u (𝟙 k) h l a.generator).trans
      (congrArg (u.appLE _ _ l) a.generator_value)
  have he : send (τ) (𝟙 _) b.contains.ge w =
      (F).app ⊤ (s.inv.app ⊤ (a.psiRead.symm 1)) := by
    rw [← conormal_restrict (σ) (τ) u (𝟙 k) h l a.generator a.contains.ge
      (show ⊤ ≤ (𝟙 k) ⁻¹ᵁ ⊤ from le_rfl) b.contains.ge, send_frame (𝟙 k) _ s]
    rw [a.generator_read,show ((𝟙 k) : k ⟶ k).appLE ⊤ ⊤ le_rfl = 𝟙 _ from
      Scheme.Hom.id_appTop]
    rfl
  have ha := frame_applied a s (a.psiRead.symm 1)
  rw [Equiv.apply_symm_apply] at ha
  rw [← hw,ideal_jet,← frame_applied b r,he,AtMark.frameValue]
  erw [← schemeHom_comp_apply (F) r.inv,apply_scalar]
  linear_combination (e₀ (unitCoefficient ((F) ≫ r.inv)) * (b.psiUnit r : ℂ) *
    deriv (Z.D.readOn b.t) 0) * ha

end Tail
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
