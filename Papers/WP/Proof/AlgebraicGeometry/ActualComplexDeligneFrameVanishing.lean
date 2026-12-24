import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFrameReading

/-! A coefficient vanishes precisely on the support of the actual zero
scheme, also after specialization to a different complex fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.Cohomology
open Filter
open scoped _root_.Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split.Vanishing

open ArbitraryLogarithmic ComplexEtale
local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {R : Type} [CommRing R] {g n d : ℕ}
    {G : StableMarkedCurveFamily (pt R) g n}
local notation "A" => actualStableLogarithmicFiniteFrames_arbitraryBase G
local notation "O" => charts G
variable {i j : Fin (actualStableLogarithmicFiniteFrames_arbitraryBase G).size}
    {t : Point G.prestable.curve}

open TopologicalSpace WP.Geometry.GroundSections
local notation "o" => IsLocalRing.closedPoint ℂ

attribute [local instance] immersion

theorem reading_zero (v : actualStablePowerPiece G d) (hi : inFrame G t i) :
    reading G v i t = 0 ↔ t o ∈ (ideal G v).support := by
  let M := ideal G v
  let a := readSection G v
  have hz (j) : M.ideal ⟨W O j, affine G j⟩ = Ideal.span {a.val j} :=
    zero_ideal O (coeff G) a (affine G) j
  have hu : ∀ i j, IsUnit (coeff G i j) := fun i j =>
    (actualOpenFrameTransition O (A).frame i j).isUnit
  have hn : reading G v i t ≠ 0 ↔
      t o ∈ actualZariskiLinePowerSections_nonvanishing O (coeff G) a := by
    rw [reading,Forget.Fibre.Patch.reading_eq _ hi.inside]
    exact actualLinePowerRationalFrameEvaluation_ne_zero_iff O (coeff G) t hi.inside hu a
  constructor
  · intro h
    have hm : t o ∈ W O i := hi.inside (Opens.mem_top _)
    apply (local_support M (affine G i) _ (hz i) hm).mpr
    intro hx
    exact hn.mpr (Opens.mem_iSup.mpr ⟨i,hx⟩) h
  · intro h
    by_contra he
    obtain ⟨j,hj⟩ := Opens.mem_iSup.mp (hn.mp he)
    have hm : t o ∈ W O j := G.prestable.curve.basicOpen_le (a.val j) hj
    exact (local_support M (affine G j) _ (hz j) hm).mp h hj

theorem reading_pull {B : Type} [CommRing B] {H : StableMarkedCurveFamily (pt B) g n}
    (v : actualStablePowerPiece G d) (w : actualStablePowerPiece H d)
    (m : H.prestable.curve ⟶ G.prestable.curve)
    (h : (ideal G v).comap m = ideal H w)
    {y : Point H.prestable.curve} (ht : y ≫ m = t) (hi : inFrame G t i) :
    reading G v i t = 0 ↔ y o ∈ (ideal H w).support := by
  rw [reading_zero v hi,← h,Scheme.IdealSheafData.support_comap,← ht]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split.Vanishing
