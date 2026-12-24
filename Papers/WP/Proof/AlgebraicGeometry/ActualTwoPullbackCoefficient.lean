import Papers.WP.Proof.AlgebraicGeometry.ActualReframedPowerComparison

/-! Comparison of coefficients pulled from two different schemes to a single test. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.ValuedPower

variable {X Y Z : Scheme.{0}} {M : X.Modules} {N : Y.Modules} {L : Z.Modules}
    {ι κ : Type} {d : ℕ}
    (O : ι → X.Opens) (I : Atlas M O) (f : Z ⟶ X)
    (b : (Scheme.Modules.pullback f).obj M ≅ L) (hO : iSup O = ⊤)
    (P : κ → Y.Opens) (J : Atlas N P) (g : Z ⟶ Y)
    (c : (Scheme.Modules.pullback g).obj N ≅ L) (hP : iSup P = ⊤)

local notation "A" => inverseChart O f
local notation "B" => inverseChart P g
local notation "E" => inherited O I f b hO
local notation "H" => inherited P J g c hP
local notation "ha" => inverseCover O f hO
local notation "hb" => inverseCover P g hP

abbrev topValue (x : powerAt O I d) (i : ι) (hi : ⊤ ≤ f ⁻¹ᵁ O i) : Γ(Z, ⊤) :=
  Z.presheaf.map (homOfLE (show ⊤ ≤ f ⁻¹ᵁ (⊤ ⊓ O i) from le_inf le_top hi)).op
    (f.app (⊤ ⊓ O i) (x.val i))

theorem compare_at_test (x : powerAt O I d) (y : powerAt P J d) (r : Γ(Z, ⊤))
    (he : actualRankOneSectionRing_pullbackToFrames O I f b hO B H hb (component x) =
      scalar B H r *
        actualRankOneSectionRing_pullbackToFrames P J g c hP B H hb (component y))
    (i : ι) (j : κ) (hi : ⊤ ≤ f ⁻¹ᵁ O i) (hj : ⊤ ≤ g ⁻¹ᵁ P j) :
    topValue O I f x i hi =
      (actualOpenFrameSections (E i) hi ((actualOpenFrameSections (H j) hj).symm 1)) ^ d *
        (r * topValue P J g y j hj) := by
  obtain ⟨u,hu,hu'⟩ := inherit_component O I f b hO x
  obtain ⟨v,hv,hv'⟩ := inherit_component P J g c hP y
  change reframe A E B H ha hb
      (actualRankOneSectionRing_pullbackInFrames O I f b hO (component x)) =
    scalar B H r * reframe B H B H hb hb
      (actualRankOneSectionRing_pullbackInFrames P J g c hP (component y)) at he
  rw [hu, hv, reframe_id] at he
  have ht := value_comparison A E B H ha hb u v r he i j hi hj
  unfold value at ht
  rw [hu' i, hv' j] at ht
  exact ht

end WP.AlgebraicGeometry.MarkedCurves.ValuedPower
