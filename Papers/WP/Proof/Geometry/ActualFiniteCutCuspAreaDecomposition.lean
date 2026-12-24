import Papers.WP.Proof.Geometry.ActualFiniteCutCuspArea

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology ENNReal
open Set Metric MeasureTheory _root_.Topology

namespace WP.Geometry.HyperbolicModel.FiniteCut
open PrimitiveAxisBridge ConvexDomain WP.Geometry.HyperbolicCusps

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)
variable (hf : OrbitSurface.area Δ univ ≠ ⊤)
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))

/-- These are the actual disjoint original cusp subsets of this same Q. -/
theorem finiteCutAreaCusps_pairwiseDisjoint :
    Pairwise (fun c d : ParabolicCuspClass (pieceGroup Δ F z) => Disjoint
      (finiteCutAreaCusp Δ F z hz hf hs hd c) (finiteCutAreaCusp Δ F z hz hf hs hd d)) := by
  intro c d hcd
  exact Disjoint.preimage Subtype.val
    ((cuspClassClosedTails_pairwiseDisjoint (pieceGroup Δ F z) (finiteCutCoreDepth Δ F z hz)
      (finiteCutCoreDepth_pos Δ F z hz) (finiteCutCoreDepth_lt_quarter Δ F z hz) hcd).mono
        subset_closure subset_closure)

/-- Finite actual cusp classes give the exact area removed from the original K. -/
theorem finiteCut_core_complement_area :
    (finiteCutQuotientSurface Δ hf F hs hd z hz).area (finiteCutCompactCore Δ F z hz)ᶜ =
      (Nat.card (ParabolicCuspClass (pieceGroup Δ F z)) : ℝ≥0∞) *
        ENNReal.ofReal (2 * Real.sinh (finiteCutCoreDepth Δ F z hz)) := by
  classical
  let := finite_finiteCutCuspClasses Δ F z hz hf
  let := Fintype.ofFinite (ParabolicCuspClass (pieceGroup Δ F z))
  rw [finiteCutCompactCore_cusp_complement]
  change (finiteCutQuotientSurface Δ hf F hs hd z hz).area
    (⋃ c, finiteCutAreaCusp Δ F z hz hf hs hd c) = _
  rw [measure_iUnion (finiteCutAreaCusps_pairwiseDisjoint Δ F z hz hf hs hd)
    (finiteCutAreaCusp_measurable Δ F z hz hf hs hd)]
  simp_rw [finiteCutAreaCusp_area Δ F z hz hf hs hd]
  simp [tsum_fintype, Nat.card_eq_fintype_card, nsmul_eq_mul]

/-- Original canonical area is core area plus genuine signed cusp-cylinder compensation. -/
theorem finiteCut_core_area_decomposition :
    (finiteCutQuotientSurface Δ hf F hs hd z hz).area univ =
      (finiteCutQuotientSurface Δ hf F hs hd z hz).area (finiteCutCompactCore Δ F z hz) +
        (Nat.card (ParabolicCuspClass (pieceGroup Δ F z)) : ℝ≥0∞) *
          ENNReal.ofReal (2 * Real.sinh (finiteCutCoreDepth Δ F z hz)) := by
  have hm : MeasurableSet (finiteCutCompactCore Δ F z hz :
      Set (finiteCutQuotientSurface Δ hf F hs hd z hz).Point) :=
    (finiteCutCompactCore_compact Δ F z hz hf hs hd).isClosed.measurableSet
  have he := (measure_add_measure_compl
    (μ := (finiteCutQuotientSurface Δ hf F hs hd z hz).area) hm).symm
  rw [finiteCut_core_complement_area Δ F z hz hf hs hd] at he
  exact he

/-- All terms are finite for the original Q, not for the whole orbit of Gamma_U. -/
theorem finiteCut_core_area_decomposition_toReal :
    ((finiteCutQuotientSurface Δ hf F hs hd z hz).area univ).toReal =
      ((finiteCutQuotientSurface Δ hf F hs hd z hz).area
        (finiteCutCompactCore Δ F z hz)).toReal +
          (Nat.card (ParabolicCuspClass (pieceGroup Δ F z)) : ℝ) *
            (2 * Real.sinh (finiteCutCoreDepth Δ F z hz)) := by
  have hK : (finiteCutQuotientSurface Δ hf F hs hd z hz).area
      (finiteCutCompactCore Δ F z hz) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (subset_univ _))
      (lt_top_iff_ne_top.mpr (finiteCutQuotientSurface Δ hf F hs hd z hz).finite_area)).ne
  have hC : (Nat.card (ParabolicCuspClass (pieceGroup Δ F z)) : ℝ≥0∞) *
      ENNReal.ofReal (2 * Real.sinh (finiteCutCoreDepth Δ F z hz)) ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
  have hpos : 0 ≤ 2 * Real.sinh (finiteCutCoreDepth Δ F z hz) :=
    (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr (finiteCutCoreDepth_pos Δ F z hz))).le
  have he := congrArg ENNReal.toReal (finiteCut_core_area_decomposition Δ F z hz hf hs hd)
  rw [ENNReal.toReal_add hK hC, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal hpos] at he
  exact he

end WP.Geometry.HyperbolicModel.FiniteCut
