import Papers.WP.Proof.AlgebraicGeometry.RelativeAdicCompletionMap
import Papers.WP.Proof.AlgebraicGeometry.RelativeCompleteLocalCoordinates
import Papers.WP.Proof.AlgebraicGeometry.RelativeNoetherianLocalCompletion
import Papers.WP.Proof.AlgebraicGeometry.RelativeSplitNodeLocalCoordinates

/-! The actual affine node at its origin has completed local ring `K[[x,y]]/(xy)`. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AdicCompletion IsLocalRing WP.Geometry.NodeAlgebra

namespace WP.AlgebraicGeometry

variable (K : Type*) [Field K]

local instance relativeSplitNodeOriginCompletionCommRing (K : Type*) [Field K] :
    CommRing (CoordinateRing K) := Ideal.Quotient.commRing (nodeIdeal K)

local notation "P" => MvPowerSeries (Fin 2) K
local notation "A" => CoordinateRing K
local notation "Q" => SplitNodeOriginLocalRing K
local notation "B" => AdicCompletion (maximalIdeal Q) Q
local notation "N" => SplitNodeFormalRing K
local notation "xyIdeal" => Ideal.span ({MvPowerSeries.X 0 * MvPowerSeries.X 1} : Set P)

/-- The complete local ring of the original affine split node is its binary power-series quotient, with its two original coordinates. -/
theorem affineNodeOriginCompletion_presentation :
    letI : Algebra K B := ((algebraMap Q B).comp ((algebraMap A Q).comp (algebraMap K A))).toAlgebra
    ∃ e : N ≃ₐ[K] B, e (Ideal.Quotient.mk xyIdeal (MvPowerSeries.X 0)) =
        algebraMap Q B (algebraMap A Q (xClass K)) ∧
      e (Ideal.Quotient.mk xyIdeal (MvPowerSeries.X 1)) = algebraMap Q B (algebraMap A Q (yClass K)) := by
  let : Algebra K B := ((algebraMap Q B).comp ((algebraMap A Q).comp (algebraMap K A))).toAlgebra
  let baseQ : K →+* Q := (algebraMap A Q).comp (algebraMap K A)
  let q := affineNodeOriginLocalToFormal K
  let : IsLocalHom q := affineNodeOriginLocalToFormal_isLocalHom K
  let : IsLocalHom (algebraMap K B) := ⟨fun a ha => isUnit_iff_ne_zero.mpr (by
    intro h
    subst a
    have hz : IsUnit (0 : B) := by
      rw [_root_.map_zero] at ha
      exact ha
    exact (not_isUnit_zero : ¬ IsUnit (0 : B)) hz)⟩
  let : IsAdicComplete (maximalIdeal K) K := by rw [maximalIdeal_eq_bot]; infer_instance
  let qRes : Q →+* K := (splitNodeFormalResidue K).toRingHom.comp q
  have hqCoeff (a : K) : q (baseQ a) = algebraMap K N a := by
    change q (algebraMap A Q (algebraMap K A a)) = _
    rw [affineNodeOriginLocalToFormal_coefficient, (affineNodeToFormal K).commutes]
  have hResCoeff (a : K) : qRes (baseQ a) = a := by
    change splitNodeFormalResidue K (q (baseQ a)) = a
    rw [hqCoeff, (splitNodeFormalResidue K).commutes]
    rfl
  let : IsLocalHom (splitNodeFormalResidue K).toRingHom := .of_surjective _ (fun a =>
    ⟨algebraMap K N a, (splitNodeFormalResidue K).commutes a⟩)
  let : IsLocalHom qRes := RingHom.isLocalHom_comp _ _
  have hResKer : RingHom.ker qRes = maximalIdeal Q := by
    rw [RingHom.ker_eq_comap_bot, ← IsLocalRing.maximalIdeal_comap qRes, maximalIdeal_eq_bot]
  have hres : Function.Surjective ((residue B).comp (algebraMap K B)) := by
    intro z
    obtain ⟨z, hz⟩ := (AdicCompletion.residueField_map_bijective Q).2 z
    obtain ⟨b, rfl⟩ := residue_surjective z
    refine ⟨qRes b, ?_⟩
    have hqb : residue Q (baseQ (qRes b)) = residue Q b := by
      apply Ideal.Quotient.eq.mpr
      rw [← hResKer]
      change qRes (baseQ (qRes b) - b) = 0
      rw [map_sub, hResCoeff, sub_self]
    change residue B (algebraMap Q B (baseQ (qRes b))) = z
    rw [← ResidueField.map_residue, hqb]
    exact hz
  let w : Fin 2 → B := ![algebraMap Q B (algebraMap A Q (xClass K)), algebraMap Q B (algebraMap A Q (yClass K))]
  have hwR : Set.range w = {w 0, w 1} := by
    ext b
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · intro h
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  have hmax : maximalIdeal B = Ideal.span (Set.range w) := by
    calc
      maximalIdeal B = (maximalIdeal Q).map (algebraMap Q B) := AdicCompletion.maximalIdeal_eq_map
      _ = _ := by
        have h := congrArg (Ideal.map (algebraMap Q B)) (affineNodeOriginLocal_maximalIdeal K)
        rw [Ideal.map_span] at h
        rw [hwR]
        simpa [w] using h
  have hw (i : Fin 2) : w i ∈ maximalIdeal B := hmax.symm ▸ Ideal.subset_span (Set.mem_range_self _)
  let : IsNoetherianRing B := noetherianLocalCompletion_of_noetherian Q
  obtain ⟨F, hF, hFX⟩ := completeLocalPowerSeriesCoordinates w hw hres (by rw [hmax]; exact le_sup_right)
  let G : B →+* N := (AdicCompletion.ofAlgEquiv (maximalIdeal N)).symm.toRingHom.comp
    (adicCompletionMap_of_map_le q (maximalIdeal Q) (maximalIdeal N) (map_maximalIdeal_le q))
  have hG (a : Q) : G (algebraMap Q B a) = q a := by
    change (AdicCompletion.ofAlgEquiv (maximalIdeal N)).symm
      (adicCompletionMap_of_map_le q (maximalIdeal Q) (maximalIdeal N) (map_maximalIdeal_le q) (algebraMap Q B a)) = _
    rw [show adicCompletionMap_of_map_le q (maximalIdeal Q) (maximalIdeal N) (map_maximalIdeal_le q)
      (algebraMap Q B a) = algebraMap N (AdicCompletion (maximalIdeal N) N) (q a) from
        RingHom.congr_fun (adicCompletionMap_of_map_le_comp_algebraMap q _ _ _) a]
    exact (AdicCompletion.ofAlgEquiv (maximalIdeal N)).symm_apply_apply (q a)
  have hCompare : Ideal.Quotient.mk xyIdeal = G.comp F.toRingHom := by
    apply binaryPowerSeries_hom_ext_of_adic (maximalIdeal N)
    · intro a
      change algebraMap K N a = G (F (algebraMap K P a))
      rw [F.commutes]
      exact ((hG (baseQ a)).trans (hqCoeff a)).symm
    · intro i
      fin_cases i
      · change _ = G (F (MvPowerSeries.X 0))
        rw [hFX]
        exact ((hG _).trans ((affineNodeOriginLocalToFormal_coefficient K _).trans (affineNodeToFormal_coordinates K).1)).symm
      · change _ = G (F (MvPowerSeries.X 1))
        rw [hFX]
        exact ((hG _).trans ((affineNodeOriginLocalToFormal_coefficient K _).trans (affineNodeToFormal_coordinates K).2)).symm
    · intro i
      rw [← splitNodeFormalResidue_kernel, RingHom.mem_ker]
      exact MvPowerSeries.constantCoeff_X _
  have hxy : xClass K * yClass K = 0 := by
    rw [xClass, yClass, ← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hKernel : RingHom.ker F.toRingHom = xyIdeal := by
    refine le_antisymm (fun s hs => Ideal.Quotient.eq_zero_iff_mem.mp ?_) (Ideal.span_le.mpr ?_)
    · rw [hCompare]
      change G (F s) = 0
      rw [show F s = 0 from hs, _root_.map_zero]
    · rintro s ⟨⟩
      change F (MvPowerSeries.X 0 * MvPowerSeries.X 1) = 0
      rw [map_mul, hFX, hFX]
      change algebraMap Q B (algebraMap A Q (xClass K)) * algebraMap Q B (algebraMap A Q (yClass K)) = 0
      rw [← map_mul, ← map_mul, hxy, _root_.map_zero, _root_.map_zero]
  refine ⟨(Ideal.quotientEquivAlgOfEq K hKernel.symm).trans (Ideal.quotientKerAlgEquivOfSurjective hF), ?_, ?_⟩
  · exact hFX 0
  · exact hFX 1

end WP.AlgebraicGeometry
