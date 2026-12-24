import Papers.WP.Proof.AlgebraicGeometry.ActualComplexUltrafilterArrow
import Papers.WP.Proof.AlgebraicGeometry.ActualValuationStableAtlasLift
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealOrbitCompactness

/-! Translate stable reduction over the ring of convergent germs into a chart change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open WP.Geometry.Prestable TopologicalSpace
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal

open StableMarkedFamilyOver
local notation "K" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ}

open ComplexEtale WP.Geometry.Cohomology
variable (hr : 2 < 2 * g + n)

open Filter ComplexEtale.Ultra
local notation:max "pt " R:max => Spec (CommRingCat.of R)


def Extension (g n : ℕ) (V L : Type) [CommRing V] [Field L] [Algebra V L] : Prop :=
  ∀ D : StableMarkedCurveFamily (pt L) g n,
    ∃ B : StableMarkedCurveFamily (pt V) g n,
      Nonempty (D ⟶ cartesianStableFamily B (Spec.algebraMap V L))

variable {I : Type} (l : Ultrafilter I)
local notation "V" => (Ultra.finite l : Type)
local notation "L" => FieldOf l

theorem chart_of_extension (h : Extension g n V L) (D : StableMarkedCurveFamily (pt L) g n) :
    ∃ (j : Charts hr) (s : pt V ⟶ (families hr j).base),
      s ≫ (families hr j).ground = Spec.algebraMap ℂ V ∧
      Nonempty (D ⟶ cartesianStableFamily (families hr j).family (inclusion l ≫ s)) := by
  obtain ⟨B,⟨a⟩⟩ := h D
  obtain ⟨j,s,hs,⟨b⟩⟩ := AtlasAt.valuation_model L (covers hr (Spec.algebraMap ℂ V) B)
  exact ⟨j,s,hs,⟨a ≫ (cartesianStableFamilyFunctor (inclusion l)).map b ≫
    ((cartesianStableFamilyComposition s (inclusion l)).app (families hr j).family).hom⟩⟩

theorem converges_after_change (h : Extension g n V L) (i : Charts hr)
    (a : I → Rational (families hr i).ground) :
    ∃ (j : Charts hr) (b : I → Rational (families hr j).ground)
      (s : Rational (families hr j).ground),
      PointLimit (fun x => (b x).val) (l : Filter I) s.val ∧
      ∀ᶠ x in (l : Filter I), Nonempty (cartesianStableFamily (families hr i).family (a x).val ⟶
        cartesianStableFamily (families hr j).family (b x).val) := by
  let _ : ∀ i, Smooth (families hr i).ground :=
    (PencilSlice.countable_atlas hr).choose_spec.choose_spec.2.2.1
  let v := generic l (families hr i).ground a
  obtain ⟨j,s,hs,⟨w⟩⟩ := chart_of_extension hr l h
    (cartesianStableFamily (families hr i).family v)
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
