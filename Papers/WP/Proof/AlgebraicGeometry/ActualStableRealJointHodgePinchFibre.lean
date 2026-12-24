import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealFiniteAtlas
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgePinchNatural

/-! Each pinching is a singular point of a fibre of the original stable atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.AlgebraicGeometry.UniversalSmoothing.GRR

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

variable {K B : Type} [Field K] [CommRing B] [Algebra K B]
local notation "k" => Spec (CommRingCat.of K)
local notation:max "pt " A:max => Spec (CommRingCat.of A)

open ComplexEtale StableReal
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ

variable {g n : ℕ} (r : 2 < 2 * (g + 1) + n)
    (C : StableMarkedCurveFamily (S₀) g (n + 2)) (P : Pinch.Pair C)
local notation "F" i:max => StableMarkedFamilyOver.family (families r i)
local notation "q" i:max => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (F i))

theorem lift_to_fibre :
    ∃ (i : Charts r) (s : (S₀) ⟶ (families r i).base),
      s ≫ (families r i).ground = 𝟙 _ ∧
      Nonempty (Pinch.family C P ⟶ cartesianStableFamily (F i) s) := by
  let _ : ∀ i, Smooth (families r i).ground :=
    (PencilSlice.countable_atlas r).choose_spec.choose_spec.2.2.1
  have hc := ((StableMarkedFamilyOver.atlas_iff_complex_and_etale (Y := families r) r).mp
    (PencilSlice.countable_atlas r).choose_spec.choose_spec.2.2.2).1
  obtain ⟨i,L,hL⟩ := PencilSlice.complex_point r hc (Pinch.family C P)
  have hl : L.left = 𝟙 _ := (Category.comp_id _).symm.trans (L.comm.trans hL)
  have b := L.onCartesianFamilies
  rw [hl] at b
  exact ⟨i,L.right,hL,⟨(cartesianStableFamilyIdentity.app _).inv ≫ b⟩⟩

theorem singular_image {U : Scheme.{0}} (p : U ⟶ (S₀)) (u : P.Y ≅ U)
    (e : u.hom ≫ p = P.d) : ¬ SmoothAt p ((P.base ≫ u.hom) o) := by
  let _ := C.prestable.proper
  have h : P.base o = P.origin := by
    have H : C.prestable.marks 0 ≫ P.m = P.base := P.identify_first
    rw [← H,Scheme.Hom.comp_apply,P.first]
  rw [Scheme.Hom.comp_apply,h]
  intro hs
  have H := actualSmoothAt_etaleLift p u.hom hs
  rw [e] at H
  exact P.singular H

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
