import Papers.WP.Proof.Geometry.ActualFiniteCutCoreDeformation

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology unitInterval

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain WP.Geometry.HyperbolicCusps

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)
variable (hf : OrbitSurface.area Δ univ ≠ ⊤)

/-- The endpoint lies in precisely the previously constructed compact-core subset. -/
def finiteCutCoreRetraction :
    C(Space (pieceGroup Δ F z) (pieceDomain Δ F z), finiteCutCompactCore Δ F z hz) where
  toFun p := ⟨finiteCutCoreDeformation Δ F z hz hf (1, p),
    finiteCutCoreDeformation_one_mem Δ F z hz hf p⟩
  continuous_toFun := ((finiteCutCoreDeformation Δ F z hz hf).continuous.comp
    (continuous_const.prodMk continuous_id)).subtype_mk _

/-- Its inverse is the literal original core inclusion, including every physical boundary point. -/
def finiteCutCoreInclusion :
    C(finiteCutCompactCore Δ F z hz, Space (pieceGroup Δ F z) (pieceDomain Δ F z)) :=
  ⟨Subtype.val, continuous_subtype_val⟩

@[simp] theorem finiteCutCoreRetraction_fixed (p : finiteCutCompactCore Δ F z hz) :
    finiteCutCoreRetraction Δ F z hz hf p.val = p := by
  apply Subtype.ext
  exact finiteCutCoreDeformation_fixed Δ F z hz hf 1 p.val p.property

theorem finiteCutCoreRetraction_surjective :
    Function.Surjective (finiteCutCoreRetraction Δ F z hz hf) := by
  intro p
  exact ⟨p.val, finiteCutCoreRetraction_fixed Δ F z hz hf p⟩

/-- The whole deformation fixes the same core pointwise at every time. -/
def finiteCutCoreStrongDeformation :
    (ContinuousMap.id (Space (pieceGroup Δ F z) (pieceDomain Δ F z))).HomotopyRel
      ((finiteCutCoreInclusion Δ F z hz).comp (finiteCutCoreRetraction Δ F z hz hf))
      (finiteCutCompactCore Δ F z hz) where
  toContinuousMap := finiteCutCoreDeformation Δ F z hz hf
  map_zero_left := finiteCutCoreDeformation_zero Δ F z hz hf
  map_one_left _ := rfl
  prop' t p hp := finiteCutCoreDeformation_fixed Δ F z hz hf t p hp

/-- A B-free equivalence from this exact core to the same closed intrinsic piece. -/
def finiteCutCoreHomotopyEquiv :
    ContinuousMap.HomotopyEquiv (finiteCutCompactCore Δ F z hz)
      (Space (pieceGroup Δ F z) (pieceDomain Δ F z)) where
  toFun := finiteCutCoreInclusion Δ F z hz
  invFun := finiteCutCoreRetraction Δ F z hz hf
  left_inv := by
    have heq : (finiteCutCoreRetraction Δ F z hz hf).comp (finiteCutCoreInclusion Δ F z hz) =
        ContinuousMap.id (finiteCutCompactCore Δ F z hz) := by
      apply ContinuousMap.ext
      intro p
      exact finiteCutCoreRetraction_fixed Δ F z hz hf p
    rw [heq]
  right_inv := ⟨(finiteCutCoreStrongDeformation Δ F z hz hf).toHomotopy.symm⟩

@[simp] theorem finiteCutCoreHomotopyEquiv_apply (p : finiteCutCompactCore Δ F z hz) :
    finiteCutCoreHomotopyEquiv Δ F z hz hf p = p.val := rfl

@[simp] theorem finiteCutCoreHomotopyEquiv_symm_apply
    (p : Space (pieceGroup Δ F z) (pieceDomain Δ F z)) :
    (finiteCutCoreHomotopyEquiv Δ F z hz hf).symm p =
      finiteCutCoreRetraction Δ F z hz hf p := rfl

variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))

/-- The same equivalence lands in the Point of the original Area3 QuotientSurface. -/
def finiteCutQuotientCoreHomotopyEquiv :
    ContinuousMap.HomotopyEquiv (finiteCutCompactCore Δ F z hz)
      (finiteCutQuotientSurface Δ hf F hs hd z hz).Point :=
  finiteCutCoreHomotopyEquiv Δ F z hz hf

@[simp] theorem finiteCutQuotientCoreHomotopyEquiv_apply
    (p : finiteCutCompactCore Δ F z hz) :
    finiteCutQuotientCoreHomotopyEquiv Δ F z hz hf hs hd p = p.val := rfl

/-- Compactness and the actual inclusion equivalence refer to one literal core K and Q. -/
theorem finiteCut_sameCompactCore_homotopy :
    IsCompact (finiteCutCompactCore Δ F z hz) ∧
      Nonempty (ContinuousMap.HomotopyEquiv (finiteCutCompactCore Δ F z hz)
        (finiteCutQuotientSurface Δ hf F hs hd z hz).Point) :=
  ⟨finiteCutCompactCore_compact Δ F z hz hf hs hd,
    ⟨finiteCutQuotientCoreHomotopyEquiv Δ F z hz hf hs hd⟩⟩

end WP.Geometry.HyperbolicModel.FiniteCut
