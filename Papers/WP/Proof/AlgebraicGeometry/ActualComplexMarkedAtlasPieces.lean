import Papers.WP.Proof.AlgebraicGeometry.ActualComplexSmoothFramedChart
import Papers.WP.Proof.AlgebraicGeometry.ActualStableExpansionChartAtlas
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedChartLiteralRestriction
import Papers.WP.Proof.AlgebraicGeometry.ActualStableFiniteDiagonal

/-! Affine framed coordinate pieces of an actual smooth atlas. Over each
pair the original marked isomorphism sheaf gives an affine comparison,
finite over the product and étale over both individual schemes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

local notation "ground" => Spec (CommRingCat.of ℂ)
variable {g n d : ℕ} {ι : Type}

abbrev Family (g n : ℕ) := StableMarkedFamilyOver ground g n

variable {Y : ι → Family g n}

def Index (Y : ι → Family g n) :=
  Σ i : ι, {s : Point (Y i).base // s ≫ (Y i).ground = 𝟙 _}

abbrev Pieces (Y : ι → Family g n) (d : ℕ) :=
  ∀ i : Index Y, FramedChart (Y i.1).ground (Y i.1).family d i.2.val

def pieces (Y : ι → Family g n) (d : ℕ) [∀ i, SmoothOfRelativeDimension d (Y i).ground] :
    Pieces Y d := fun i => (exists_framed_chart (d := d) _ _ i.2.property).some

namespace Pieces

variable (P : Pieces Y d)

def family (i : Index Y) : Family g n where
  base := (P i).B
  noetherian := by
    let _ := (P i).immersion
    exact LocallyOfFiniteType.isLocallyNoetherian (P i).j
  «ground» := (P i).j ≫ (Y i.1).ground
  family := cartesianStableFamily (Y i.1).family (P i).j

instance affine (i : Index Y) : IsAffine (P.family i).base := (P i).affine

instance finiteType [∀ i, LocallyOfFiniteType (Y i).ground] (i : Index Y) :
    LocallyOfFiniteType (P.family i).ground := by
  let _ := (P i).immersion
  change LocallyOfFiniteType ((P i).j ≫ (Y i.1).ground)
  infer_instance

theorem etale (hY : StableMarkedFamilyOver.chartAtlas Y) (X : Family g n) (j : Index Y)
    {W : Scheme.{0}} (E : MarkedChartSpan X.ground (P.family j).ground X.family
      (P.family j).family W) (he : E.Universal) : Etale E.left := by
  obtain ⟨Z, C, hu, ht, _⟩ := hY X
  let _ := (P j).immersion
  let _ := ht j.1
  let D := (C j.1).restrictRight (P j).j
  have hd : D.Universal := (C j.1).restrictRight_universal _ (hu j.1)
  obtain ⟨e, hl, _⟩ := E.exists_iso D he hd
  have hl' : Etale D.left := by
    change Etale (pullback.fst (C j.1).right (P j).j ≫ (C j.1).left)
    infer_instance
  rw [← hl]
  infer_instance

abbrev Span (i j : Index Y) (W : Scheme.{0}) :=
  MarkedChartSpan (P.family i).ground (P.family j).ground
    (P.family i).family (P.family j).family W

structure Pair (i j : Index Y) where
  W : Scheme.{0}
  affine : IsAffine W
  span : P.Span i j W
  universal : span.Universal
  finite : IsFinite span.overPair.hom
  left : Etale span.left
  right : Etale span.right

theorem exists_pair (hY : StableMarkedFamilyOver.chartAtlas Y) (hr : 2 < 2 * g + n)
    (i j : Index Y) : Nonempty (P.Pair i j) := by
  let s := (P.family i).ground
  let t := (P.family j).ground
  obtain ⟨Q, ⟨e⟩, _, hfin, _, _⟩ := exists_actualStableFiniteDiagonal
    (cartesianStableFamily (P.family i).family (pullback.fst s t))
    (cartesianStableFamily (P.family j).family (pullback.snd s t))
    (pullback.fst s t ≫ s) hr
  let C : P.Span i j Q.left := MarkedChartSpan.represented e
  have hc : C.Universal := MarkedChartSpan.represented_universal e
  have h : C.overPair.hom = Q.hom := by
    apply pullback.hom_ext
    · exact C.over_left
    · exact C.over_right
  exact ⟨⟨Q.left, isAffine_of_isAffineHom Q.hom, C, hc, h.symm ▸ hfin,
    P.etale hY _ j C hc, P.etale hY _ i C.flip (C.universal_flip hc)⟩⟩

end Pieces

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
