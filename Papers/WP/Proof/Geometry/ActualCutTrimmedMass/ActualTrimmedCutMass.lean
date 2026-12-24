import Papers.WP.Proof.Geometry.ActualCutTrimmedMass.ActualFiniteTrimmedArea
import Papers.WP.Proof.Geometry.ActualCutRestrictionH1.ActualClosedCutArea

/-! The trimmed mass is measured on the genuine closed cut pieces, using
their canonical areas. The same actual finite-component partition produces
the total remaining mass; no selected-side or retained-mass field is used. -/

noncomputable section

open Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

namespace WP.V5.Stage1.FermiCollar

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain GlobalFactory

variable (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]

theorem actual_trimmed_component_area_partition
    (F : Finset (Classes.Primitive Gamma)) (b : ℝ)
    (hb : ∀ c ∈ F, Classes.length Gamma c < b)
    {k : ℕ} (e : Components Gamma F ≃ Fin k) :
    (∑ a : Fin k,
      canonicalArea (pieceGroup Gamma F (lift Gamma F (e.symm a)))
        (pieceDomain Gamma F (lift Gamma F (e.symm a)))
        ((closedPieceAmbientMap Gamma F (lift Gamma F (e.symm a))) ⁻¹'
          actualTrimmedAmbient Gamma F b)) =
      OrbitSurface.area Gamma (actualTrimmedAmbient Gamma F b) := by
  let K := actualTrimmedAmbient Gamma F b
  let Omega (a : Fin k) := componentImage Gamma F (e.symm a) ∩ K
  have hK : MeasurableSet K := actualTrimmedAmbient_measurable Gamma F b
  have hm (a : Fin k) :
      canonicalArea (pieceGroup Gamma F (lift Gamma F (e.symm a)))
        (pieceDomain Gamma F (lift Gamma F (e.symm a)))
        ((closedPieceAmbientMap Gamma F (lift Gamma F (e.symm a))) ⁻¹' K) =
      OrbitSurface.area Gamma (Omega a) := by
    rw [(actual_closed_cut_measurePreserving Gamma F _ (lift_mem Gamma F _)).measure_preimage
      hK.nullMeasurableSet,
      Measure.restrict_apply hK]
    exact congrArg (OrbitSurface.area Gamma) (inter_comm _ _)
  have hcover : (⋃ a : Fin k, Omega a) = K := by
    apply Subset.antisymm
    · intro p hp
      obtain ⟨a, ha⟩ := mem_iUnion.mp hp
      exact ha.2
    · intro p hp
      have hc := actual_trimmed_ambient_subset_cut_complement Gamma F b hb hp
      rw [← componentImages_cover Gamma F] at hc
      obtain ⟨v, hv⟩ := mem_iUnion.mp hc
      apply mem_iUnion.mpr
      refine ⟨e v, ?_, hp⟩
      simpa only [e.symm_apply_apply] using hv
  have hd : Pairwise (fun a d => Disjoint (Omega a) (Omega d)) := by
    intro a d had
    exact (componentImages_disjoint Gamma F (e.symm.injective.ne had)).mono
      inter_subset_left inter_subset_left
  have hmeas (a : Fin k) : MeasurableSet (Omega a) :=
    (componentImage_open Gamma F _).measurableSet.inter hK
  calc
    _ = ∑ a : Fin k, OrbitSurface.area Gamma (Omega a) :=
      Finset.sum_congr rfl fun a _ => hm a
    _ = ∑' a : Fin k, OrbitSurface.area Gamma (Omega a) := (tsum_fintype _).symm
    _ = OrbitSurface.area Gamma (⋃ a : Fin k, Omega a) := (measure_iUnion hd hmeas).symm
    _ = _ := congrArg (OrbitSurface.area Gamma) hcover

theorem actual_cut_trimmed_total_mass
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (hf : OrbitSurface.area Gamma univ ≠ ⊤) (b : ℝ)
    (hb : ∀ c ∈ F, Classes.length Gamma c < b) (hsmall : b ≤ (2 * Real.exp 1)⁻¹) :
    let e := componentIndex Gamma F hf hs hd
    OrbitSurface.area Gamma univ ≤
      (∑ a : Fin (Nat.card (Components Gamma F)),
        canonicalArea (pieceGroup Gamma F (lift Gamma F (e.symm a)))
          (pieceDomain Gamma F (lift Gamma F (e.symm a)))
          ((closedPieceAmbientMap Gamma F (lift Gamma F (e.symm a))) ⁻¹'
            actualTrimmedAmbient Gamma F b)) +
      (F.card : ℝ≥0∞) * ENNReal.ofReal (2 * b) := by
  dsimp only
  rw [actual_trimmed_component_area_partition Gamma F b hb]
  exact actual_trimmed_total_mass_lower Gamma F hs b hb hsmall

end WP.V5.Stage1.FermiCollar
