import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodySmoothLimit
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalFreshParameterDimension
import Papers.WP.Proof.AlgebraicGeometry.StableOpenCoverLocalProperties

/-! Limits of analytic disks on stable marked families. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody

local notation:max "pt " K:max => Spec (CommRingCat.of K)
local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {X : Scheme.{0}} {g n : ℕ}

open Filter _root_.Topology

variable {Y W : Scheme.{0}} {a : ℂ → Point X}
local notation "o" => IsLocalRing.closedPoint ℂ
open Sheet Metric
variable {I : Type} {L : Filter I} {F : I → ℂ → Point X} {P : Point X → Prop}
    {z : ℂ}

variable (C : StableMarkedCurveFamily Y g n)
local notation "π₀" => C.prestable.projection
local notation "T₀" => C.prestable.curve
local notation "σ₀" => C.prestable.marks

attribute [local instance] PointedPrestableFamily.proper PointedPrestableFamily.lfp

variable {D : I → ℂ → Point C.prestable.curve} {u : ℂ → Point C.prestable.curve}
    [L.NeBot] (h : Approaches (Ordinary C) D L u) {v : Point Y}
    (hv : ∀ w, u w ≫ C.prestable.projection = v)
include h hv

theorem no_bubble [IsAffine Y] [IsLocallyNoetherian Y] [IsClosedImmersion v]
    (hr : 2 < 2 * g + n) : False := by
  let b (z : ℂ) : Point (pullback (π₀) v) := pullback.lift (u z) (𝟙 k₀)
    (show u z ≫ (π₀) = 𝟙 _ ≫ v by rw [hv,Category.id_comp])
  let j := pullback.fst (π₀) v
  let p := pullback.snd (π₀) v
  let E := cartesianStableFamily C v
  have hj (z : ℂ) : b z ≫ j = u z := pullback.lift_fst _ _ _
  have hb (z : ℂ) : Plot b z := Plot.fibre (π₀) v (h.analytic z) hv
  have he (z : ℂ) : b z ≫ p = 𝟙 _ := pullback.lift_snd _ _ _
  have ho (z : ℂ) : SmoothAt p (b z (o)) := by
    let i := (π₀).smoothLocus.ι
    let _ : Smooth (i ≫ (π₀)) := smoothLocus_openRestriction_smooth _
    let _ := RationalGluing.smooth_open_dimension C i
    have h₁ : j (b z (o)) ∈ (π₀).smoothLocus := by
      change (b z ≫ j) (o) ∈ _
      rw [hj]
      exact smooth_limit C h hv z
    let x : (π₀).smoothLocus := ⟨_,h₁⟩
    have H := IsPullback.of_hasPullback i j
    obtain ⟨w,_,hw⟩ := Scheme.exists_preimage_of_isPullback H x (b z (o)) rfl
    exact ⟨_,pullback.snd i j,inferInstance,w,hw,
      MorphismProperty.of_isPullback (H.paste_vert (IsPullback.of_hasPullback (π₀) v))
        (inferInstanceAs (SmoothOfRelativeDimension 1 (i ≫ (π₀))))⟩
  let _ : (T₀).IsSeparated := ⟨by rw [← terminal.comp_from (π₀)]; infer_instance⟩
  have hm (z : ℂ) (i : Fin n) : b z ≠ E.prestable.marks i := by
    intro h₁
    apply unmarked C h hv z i
    rw [← hj,h₁]
    exact cartesianMarks_fst (π₀) v (σ₀) C.prestable.section_eq i
  obtain ⟨z,hz⟩ := h.varies
  have h' : b z = b 0 := central_plane hr E b hb he ho hm z
  exact hz (by rw [← hj,← hj 0,h'])

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody
