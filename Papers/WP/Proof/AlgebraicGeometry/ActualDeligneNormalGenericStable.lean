import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetSubmersionOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneNormalGaugeSection
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDenseOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedDenseExtension

/-! The contraction is an isomorphism at every generic point of a comparison chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

open ComplexEtale ComplexEtale.Forget SmoothingDensity Clutch.Contract
open WP.Geometry.Prestable Retained.Valuation SepTree.Cutting
local notation:max "pt " R:max => Spec (CommRingCat.of R)
namespace Normal
variable {S T : Scheme.{0}} {g n : ℕ} {R L : Type} [CommRing R] [IsDomain R]
    [Field L] [Algebra R L] [IsFractionRing R L]
theorem in_open (q : pt R ⟶ S) [Etale q] (U : S.Opens)
    (hU : Dense (U : Set S)) (x : pt L) : (Spec.algebraMap R L ≫ q) x ∈ U := by
  have hd : Dense (q ⁻¹ᵁ U : Set (pt R)) := hU.preimage q.isOpenMap
  obtain ⟨_,hz,y,rfl⟩ := (dominant_fractionSpec R L).denseRange.inter_open_nonempty _
    (q ⁻¹ᵁ U).isOpen hd.nonempty
  rw [Subsingleton.elim x y]
  exact hz

variable (hr : 2 < 2 * g + n) (A : Family g (n + 1))

include hr in
theorem kept_generic (q : pt R ⟶ A.base) [Etale q]
    (h : Dense (good A.family : Set A.base)) (x : pt L) :
    Keeps A.family.prestable ((Spec.algebraMap R L ≫ q) x) :=
  Submersion.keeps (A := A) hr (good A.family).ι (good_smooth A.family)
    ⟨_, in_open q _ h x⟩

variable {B : StableMarkedCurveFamily S g (n + 1)} (D : Drop B)
    {K : Type} [CommRing K] (u : pt K ⟶ S)

def Safe := ∀ x : pt K, Keeps B.prestable (u x)

theorem retained_stable (hu : Safe (B := B) u) :
    HasFiniteGeometricAutomorphisms (Relative.retained (cartesianStableFamily B u) 0) := by
  intro E _ _ y
  apply (SelectedChart.at_pullback_iff Submersion.keep B u y).mpr
  exact hu (y (IsLocalRing.closedPoint E)) E (y ≫ u) rfl

def forward (hu : Safe (B := B) u) :
    kept (cartesianStableFamily B u) 0 (retained_stable u hu) ⟶
      cartesianStableFamily D.old u where
  iso := by
    let _ := D.isIsoOn u hu
    exact asIso (fibreMap u D.c D.over_base)
  hom_over := fibreMap_snd u D.c D.over_base
  marks t := by
    change cartesianMarks B.prestable.projection u B.prestable.marks
      B.prestable.section_eq t.succ ≫ fibreMap u D.c D.over_base =
      cartesianMarks D.old.prestable.projection u D.old.prestable.marks
        D.old.prestable.section_eq t
    apply pullback.hom_ext
    · rw [Category.assoc, fibreMap_fst,← Category.assoc,cartesianMarks_fst,Category.assoc,
        D.marks,cartesianMarks_fst]
    rw [Category.assoc, fibreMap_snd,cartesianMarks_snd,cartesianMarks_snd]

end Normal

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
