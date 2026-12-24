import Papers.WP.Proof.AlgebraicGeometry.ActualValuationPowerValue

/-! An integral change of frames cannot turn a section divisible by a nonunit
into a unit at a valuation test of the special fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.ValuedPower

open IsLocalRing

variable {V B L : Type} [CommRing V] [IsLocalRing V] [CommRing B] [Field L]
    [Algebra V B] [IsLocalHom (algebraMap V B)] [Algebra B L]

private theorem unit_contradiction
    (inj : Function.Injective (algebraMap B L)) {a : V} (ha : a ∈ maximalIdeal V)
    {w : B} (hw : IsUnit w) (v t : B) (d : ℕ)
    (h : algebraMap B L w = algebraMap B L t ^ d *
      (algebraMap B L (algebraMap V B a) * algebraMap B L v)) : False := by
  have he : w = t ^ d * (algebraMap V B a * v) := inj (by
    rw [h, map_mul, map_mul, map_pow])
  rw [he] at hw
  have hu := isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_right hw)
  exact (notMem_maximalIdeal.mpr ((isUnit_map_iff _ _).mp hu)) ha

local notation "S" => Spec (CommRingCat.of L)
local notation "φ" => Scheme.ΓSpecIso (CommRingCat.of L)

variable {X Y : Scheme.{0}} {M : X.Modules} {N : Y.Modules}
    {D : (Spec (CommRingCat.of L)).Modules} {ι κ : Type} {d : ℕ}
    (O : ι → X.Opens) (I : Atlas M O) (f : Spec (CommRingCat.of L) ⟶ X)
    (b : (Scheme.Modules.pullback f).obj M ≅ D) (hO : iSup O = ⊤)
    (P : κ → Y.Opens) (J : Atlas N P) (g : Spec (CommRingCat.of L) ⟶ Y)
    (c : (Scheme.Modules.pullback g).obj N ≅ D) (hP : iSup P = ⊤)

local notation "E" => inherited O I f b hO
local notation "H" => inherited P J g c hP
local notation "Q" => inverseChart P g
local notation "hQ" => inverseCover P g hP

theorem impossible_at_unit
    (x : powerAt O I d) (y : powerAt P J d) (r : Γ(S, ⊤))
    (he : actualRankOneSectionRing_pullbackToFrames O I f b hO Q H hQ (component x) =
      scalar Q H r *
        actualRankOneSectionRing_pullbackToFrames P J g c hP Q H hQ (component y))
    (i : ι) (j : κ) (hi : ⊤ ≤ f ⁻¹ᵁ O i) (hj : ⊤ ≤ g ⁻¹ᵁ P j)
    (hoi : IsAffineOpen (O i)) (hpj : IsAffineOpen (P j))
    (u : Spec (CommRingCat.of B) ⟶ X) (v : Spec (CommRingCat.of B) ⟶ Y)
    (hf : Spec.algebraMap B L ≫ u = f) (hg : Spec.algebraMap B L ≫ v = g)
    (hu : u ⁻¹ᵁ (⊤ ⊓ O i) = ⊤) (hv : v ⁻¹ᵁ (⊤ ⊓ P j) = ⊤)
    (hx : IsUnit (affineTargetSectionMap u hu (x.val i)))
    (ht : (φ).hom
      (actualOpenFrameSections (E i) hi ((actualOpenFrameSections (H j) hj).symm 1)) ∈
      (algebraMap B L).range)
    (inj : Function.Injective (algebraMap B L))
    {a : V} (ha : a ∈ maximalIdeal V)
    (hr : (φ).hom r = algebraMap B L (algebraMap V B a)) : False := by
  obtain ⟨t,ht⟩ := ht
  have h := congrArg (φ).hom.hom (compare_at_test O I f b hO P J g c hP x y r he i j hi hj)
  rw [map_mul, map_mul, map_pow] at h
  have h₁ := topValue_image O I x u f hf i hoi hu hi
  have h₂ := topValue_image P J y v g hg j hpj hv hj
  rw [h₁, h₂, ← ht, hr] at h
  exact unit_contradiction inj ha hx (affineTargetSectionMap v hv (y.val j)) t d h

end WP.AlgebraicGeometry.MarkedCurves.ValuedPower
