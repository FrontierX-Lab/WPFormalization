import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLineAttachment

/-! The attaching point of a contracted line avoids every smooth marking. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract

open WP.Geometry.Prestable StableMarkedFamilyOver

local notation:max "pt " R:max => Spec (CommRingCat.of R)
local notation "M" => StableMarkedFamilyOver (pt ℂ)

variable {S T X Y U V : Scheme.{0}} {g n : ℕ}

open WP.Geometry WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveLineSpecialPoints

variable {K : Type} [Field K] {W Z : Scheme.{0}}
local notation "L" => projectiveLine K
local notation "π" => NonzeroProjectiveLine.lineStructureMorphism K


open TopologicalSpace WP.Geometry.ComponentStability WP.AlgebraicGeometry.CurveGenus
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange

local notation "P" => Scheme.Modules.pullback

open SepTree.Cutting

theorem avoids_attachment [IsAlgClosed K] [CharZero K]
    (G : StableMarkedCurveFamily (pt K) g n) [IsReduced G.prestable.curve]
    [IsNoetherian G.prestable.curve] (hD : topologicalKrullDim G.prestable.curve = 1)
    (j : L ⟶ G.prestable.curve) [IsClosedImmersion j] (hne : ¬ (Set.range j).Subsingleton)
    (i : Y ⟶ G.prestable.curve)
    (s : pt K ⟶ Y) (b : pt K ⟶ L) (H : IsPullback s b i j)
    (hd : Dense (Set.range s)ᶜ) (t : Fin n)
    (v : pt K ⟶ L) (hv : v ≫ j = G.prestable.marks t) : v ≠ b := by
  obtain ⟨B,hB,hm⟩ := marked_line_open G t j hD hne v hv
  intro he
  let w := IsLocalRing.closedPoint K
  have hw : s w ∈ i ⁻¹ᵁ B := by
    change (s ≫ i) w ∈ B
    rw [H.w, ← he, hv]
    exact hm w
  obtain ⟨y,hy,hn⟩ := dense_iff_inter_open.mp hd _ (i ⁻¹ᵁ B).2 ⟨s w,hw⟩
  obtain ⟨z,hz⟩ := (j ∣_ B).surjective (⟨i y,hy⟩ : B.toScheme)
  have hz' : j z.val = i y := by
    change ((j ⁻¹ᵁ B).ι ≫ j) z = _
    rw [← morphismRestrict_ι, Scheme.Hom.comp_apply, hz]
    rfl
  obtain ⟨w',hw',_⟩ := Scheme.exists_preimage_of_isPullback H y z.val hz'.symm
  exact hn ⟨w',hw'⟩

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract
