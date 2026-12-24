import Papers.WP.Proof.AlgebraicGeometry.ActualComplexUltrafilterIrreducible
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexOrbitApproximation

/-! Chart limits for arbitrary ultrafilter families supported on the smooth open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open WP.Geometry.Prestable TopologicalSpace
open scoped TensorProduct Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal

open StableMarkedFamilyOver
local notation "K" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ}

open ComplexEtale WP.Geometry.Cohomology
variable (hr : 2 < 2 * g + n)

open Filter ComplexEtale.Ultra
local notation:max "pt " R:max => Spec (CommRingCat.of R)


variable {I : Type} (l : Ultrafilter I)
local notation "V" => (Ultra.finite l : Type)
local notation "L" => FieldOf l

theorem smooth_chart_limit (h : 2 ≤ g → Extension g 0 V L) (i : Charts hr)
    (a : I → Rational (families hr i).ground)
    (U : (families hr i).base.Opens) [CompactSpace U.toScheme]
    (ha : ∀ x, (a x).val (IsLocalRing.closedPoint ℂ) ∈ U)
    (hs : Smooth (cartesianStableFamily (families hr i).family U.ι).prestable.projection) :
    ∃ (j : Charts hr) (b : I → Rational (families hr j).ground)
      (s : Rational (families hr j).ground),
      PointLimit (fun x => (b x).val) (l : Filter I) s.val ∧
      ∀ᶠ x in (l : Filter I), Nonempty (cartesianStableFamily (families hr i).family (a x).val ⟶
        cartesianStableFamily (families hr j).family (b x).val) := by
  let _ : ∀ i, Smooth (families hr i).ground :=
    (PencilSlice.countable_atlas hr).choose_spec.choose_spec.2.2.1
  let v := generic l (families hr i).ground a
  obtain ⟨B, ⟨e₀⟩⟩ := generic_model l (families hr i).ground hr
    (families hr i).family a U ha hs h
  obtain ⟨j, s, hs, ⟨e₁⟩⟩ := AtlasAt.valuation_model L (covers hr (Spec.algebraMap ℂ V) B)
  let w := e₀ ≫ (cartesianStableFamilyFunctor (inclusion l)).map e₁ ≫
    ((cartesianStableFamilyComposition s (inclusion l)).app (families hr j).family).hom
  have e : (inclusion l ≫ s) ≫ (families hr j).ground = Spec.algebraMap ℂ L := by
    rw [Category.assoc, hs, inclusion_ground]
  obtain ⟨c,b,hc,hb,hw⟩ :=
    represent_arrow l hr v _ (generic_ground l (families hr i).ground a) e w
  have ha : c =ᶠ[(l : Filter I)] a := by
    apply sample_injective
    rw [hc]
    exact read_write _
  refine ⟨j,b,special l _ s hs,specializes l _ s hs b hb,?_⟩
  filter_upwards [ha] with x hx
  rw [← hx]
  exact hw x


end WP.AlgebraicGeometry.MarkedCurves.StableReal
