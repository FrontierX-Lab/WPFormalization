import Papers.WP.Proof.Topology.ActualMarkedCutFiberStability

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology BigOperators
open Set Metric _root_.Topology MeasureTheory

namespace WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut

open PrimitiveAxisBridge ConvexDomain GlobalFactory IntrinsicBoundary RegionCompletion
open WP.External WP.External.ShortFillingGeometry WP.Geometry.HyperbolicCusps

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

theorem cutTrace_closed (F : Finset (Classes.Primitive Δ)) : IsClosed (cutTrace Δ F) := by
  rw [← (OrbitSurface.isOpenQuotientMap_projection Δ).isQuotientMap.isClosed_preimage]
  exact upstairsCut_closed Δ F

/-- Nullity uses the full upstairs preimage, not injectivity of the projected axes. -/
theorem cutTrace_area_zero (F : Finset (Classes.Primitive Δ)) :
    OrbitSurface.area Δ (cutTrace Δ F) = 0 := by
  rw [OrbitSurface.area_apply Δ (cutTrace_closed Δ F).measurableSet]
  exact measure_mono_null inter_subset_left (upstairsCut_volume_zero Δ F)

variable {k n : ℕ} (κ : Fin k → Classes.Primitive Δ) (hi : Function.Injective κ)
variable (hs : ∀ e, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ e)).axis)
  (Ico 0 (Classes.length Δ (κ e))))
variable (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ)
local notation "F" => orderedCut Δ κ
local notation "hS" => orderedCut_simple Δ κ hs
local notation "hD" => orderedCut_disjoint Δ κ hd
local notation "α" => componentIndex Δ F hf hS hD
local notation "D" => cutData Δ κ hi hs hd hf β
local notation "B" a:max => bordered Δ F hf hS hD (Equiv.symm α a)
local notation "Ω" a:max => componentImage Δ F (Equiv.symm α a)
local notation "SΔ" => CompleteFiniteType.completeBorderedGeometry Δ hf

theorem numbered_component_cover : (⋃ a : Fin (D).components, Ω a) = complement Δ F := by
  rw [← componentImages_cover Δ F]
  ext p
  simp only [mem_iUnion]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨(α).symm a, ha⟩
  · rintro ⟨v, hv⟩
    exact ⟨α v, by simpa only [(α).symm_apply_apply] using hv⟩

/-- The canonical ambient area is the sum of the same actual bordered piece areas. -/
theorem area_partition : (SΔ).surface.area univ =
    ∑ a : Fin (D).components, (B a).surface.area univ := by
  have hcomp : OrbitSurface.area Δ (complement Δ F) = OrbitSurface.area Δ univ :=
    measure_of_measure_compl_eq_zero (by
      simpa only [complement, compl_compl] using cutTrace_area_zero Δ F)
  change OrbitSurface.area Δ univ = _
  calc
    _ = OrbitSurface.area Δ (⋃ a : Fin (D).components, Ω a) := by
      rw [numbered_component_cover, hcomp]
    _ = ∑' a : Fin (D).components, OrbitSurface.area Δ (Ω a) := by
      apply measure_iUnion
      · intro a b hab
        exact componentImages_disjoint Δ F ((α).symm.injective.ne hab)
      · intro a
        exact (componentImage_open Δ F _).measurableSet
    _ = ∑ a : Fin (D).components, OrbitSurface.area Δ (Ω a) := tsum_fintype _
    _ = _ := Finset.sum_congr rfl fun a _ =>
      canonical_area_interior Δ F (GlobalFactory.lift Δ F ((α).symm a)) (lift_mem Δ F _)

theorem sum_negativeEuler : (∑ a : Fin (D).components, (B a).negativeEuler) =
    (SΔ).negativeEuler := by
  have h := area_partition Δ κ hi hs hd hf β
  rw [(SΔ).gauss_bonnet] at h
  have hgb (a : Fin (D).components) : (B a).surface.area univ =
      ENNReal.ofReal (2 * Real.pi * ((B a).negativeEuler : ℝ)) := (B a).gauss_bonnet
  simp_rw [hgb] at h
  have hr := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)] at hr
  have hto (a : Fin (D).components) :
      (ENNReal.ofReal (2 * Real.pi * ((B a).negativeEuler : ℝ))).toReal =
        2 * Real.pi * ((B a).negativeEuler : ℝ) := ENNReal.toReal_ofReal (by positivity)
  simp_rw [hto] at hr
  rw [← Finset.mul_sum] at hr
  have hc := mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) hr
  exact_mod_cast hc.symm

/-- The original natural cut Euler equation is derived from canonical area and true labels. -/
theorem cut_euler : (∑ a : Fin (D).components, (D).genus a) + k + 1 =
    (SΔ).genus + (D).components := by
  have he : (∑ a : Fin (D).components, (B a).negativeEuler) + 2 * (D).components =
      2 * (∑ a : Fin (D).components, (D).genus a) + n + 2 * k := by
    calc
      _ = ∑ a : Fin (D).components, ((B a).negativeEuler + 2) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, Nat.mul_comm]
      _ = ∑ a : Fin (D).components, (2 * (B a).genus + (B a).cusps + (B a).boundaries) :=
        Finset.sum_congr rfl fun a _ => (B a).euler_eq
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
          sum_model_cusps Δ κ hi hs hd hf β, sum_model_boundaries Δ κ hi hs hd hf β]
        rfl
  rw [sum_negativeEuler Δ κ hi hs hd hf β] at he
  have ha := (SΔ).euler_eq
  rw [ambient_cusps_eq Δ hf β, CompleteFiniteType.completeBorderedGeometry_boundaries_zero] at ha
  omega

end WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut
