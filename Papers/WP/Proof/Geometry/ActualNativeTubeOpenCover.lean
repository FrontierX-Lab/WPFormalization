import Papers.WP.Proof.Geometry.OriginalClosedDoubleSides
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
universe u
open Set Metric _root_.Topology

namespace WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open Classification
variable (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|)
variable [DiscreteTopology (Subgroup.zpowers A)]

/-- The SAME native signed slope, with no choice of a new normal projection. -/
def nativeTubeHeight (w : ℝ) (p : cyclicTube A hA w) : ℝ :=
  ((cyclicTubeProduct A hA w p).1 : ℝ)

theorem nativeTubeHeight_continuous (w : ℝ) : Continuous (nativeTubeHeight A hA w) := by
  exact continuous_subtype_val.comp (continuous_fst.comp (cyclicTubeProduct A hA w).continuous)

/-- Both actual signed half-cylinders are preconnected in the existing cyclic metric tube. -/
theorem nativeTube_halves_preconnected (w : ℝ) (hw : 0 < w) :
    IsPreconnected {p : cyclicTube A hA w | 0 < nativeTubeHeight A hA w p} ∧
      IsPreconnected {p : cyclicTube A hA w | nativeTubeHeight A hA w p < 0} := by
  let e := cyclicTubeProduct A hA w
  let z₀ : Ioo (-Real.sinh w) (Real.sinh w) :=
    ⟨0, neg_neg_of_pos (Real.sinh_pos_iff.mpr hw), Real.sinh_pos_iff.mpr hw⟩
  have ha : 0 < Real.sinh w := Real.sinh_pos_iff.mpr hw
  have hpI : IsPreconnected (Ioi z₀) := by
    have hr : Ioo (0 : ℝ) (Real.sinh w) ⊆
        range (Subtype.val : Ioo (-Real.sinh w) (Real.sinh w) → ℝ) := by
      intro x hx
      exact ⟨⟨x, by constructor <;> linarith [hx.1, hx.2]⟩, rfl⟩
    have H := (isPreconnected_Ioo : IsPreconnected (Ioo (0 : ℝ) (Real.sinh w)))
      |>.preimage_of_isOpenMap Subtype.val_injective isOpen_Ioo.isOpenMap_subtype_val hr
    have heq : (Subtype.val : Ioo (-Real.sinh w) (Real.sinh w) → ℝ) ⁻¹'
        Ioo (0 : ℝ) (Real.sinh w) = Ioi z₀ := by
      ext x
      exact ⟨fun h => h.1, fun h => ⟨h, x.property.2⟩⟩
    exact heq ▸ H
  have hnI : IsPreconnected (Iio z₀) := by
    have hr : Ioo (-Real.sinh w) (0 : ℝ) ⊆
        range (Subtype.val : Ioo (-Real.sinh w) (Real.sinh w) → ℝ) := by
      intro x hx
      exact ⟨⟨x, by constructor <;> linarith [hx.1, hx.2]⟩, rfl⟩
    have H := (isPreconnected_Ioo : IsPreconnected (Ioo (-Real.sinh w) (0 : ℝ)))
      |>.preimage_of_isOpenMap Subtype.val_injective isOpen_Ioo.isOpenMap_subtype_val hr
    have heq : (Subtype.val : Ioo (-Real.sinh w) (Real.sinh w) → ℝ) ⁻¹'
        Ioo (-Real.sinh w) (0 : ℝ) = Iio z₀ := by
      ext x
      exact ⟨fun h => h.2, fun h => ⟨x.property.1, h⟩⟩
    exact heq ▸ H
  have hp := hpI.prod (isPreconnected_univ :
    IsPreconnected (univ : Set (AddCircle (translationLength A))))
  have hn := hnI.prod (isPreconnected_univ :
    IsPreconnected (univ : Set (AddCircle (translationLength A))))
  have heP : {p : cyclicTube A hA w | 0 < nativeTubeHeight A hA w p} =
      e.symm '' (Ioi z₀ ×ˢ (univ : Set (AddCircle (translationLength A)))) := by
    rw [e.symm.image_eq_preimage_symm]
    ext p
    change (0 < nativeTubeHeight A hA w p) ↔ (0 < nativeTubeHeight A hA w p ∧ True)
    simp only [and_true]
  have heN : {p : cyclicTube A hA w | nativeTubeHeight A hA w p < 0} =
      e.symm '' (Iio z₀ ×ˢ (univ : Set (AddCircle (translationLength A)))) := by
    rw [e.symm.image_eq_preimage_symm]
    ext p
    change (nativeTubeHeight A hA w p < 0) ↔ (nativeTubeHeight A hA w p < 0 ∧ True)
    simp only [and_true]
  exact ⟨heP ▸ hp.image _ e.symm.continuous.continuousOn,
    heN ▸ hn.image _ e.symm.continuous.continuousOn⟩

/-- A genuine native zero-section point supplies the actual two-copy neighborhood witness. -/
def nativeTubeZero (w : ℝ) (hw : 0 < w) : cyclicTube A hA w :=
  (cyclicTubeProduct A hA w).symm
    (⟨0, neg_neg_of_pos (Real.sinh_pos_iff.mpr hw), Real.sinh_pos_iff.mpr hw⟩, 0)

theorem nativeTubeZero_height (w : ℝ) (hw : 0 < w) :
    nativeTubeHeight A hA w (nativeTubeZero A hA w hw) = 0 := by
  change (((cyclicTubeProduct A hA w) ((cyclicTubeProduct A hA w).symm _)).1 : ℝ) = 0
  rw [(cyclicTubeProduct A hA w).apply_symm_apply]

/-- The actual native homotopy never changes its component and multiplies slope by 1-s. -/
theorem nativeTubeContraction_height (w : ℝ) (hw : 0 < w)
    (s : unitInterval) (p : cyclicTube A hA w) :
    nativeTubeHeight A hA w (cyclicTubeContraction A hA w hw (s, p)) =
      (1 - (s : ℝ)) * nativeTubeHeight A hA w p := by
  change (((cyclicTubeProduct A hA w) ((cyclicTubeProduct A hA w).symm _)).1 : ℝ) = _
  rw [(cyclicTubeProduct A hA w).apply_symm_apply]
  rfl

end WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates

namespace WP.Geometry.HyperbolicModel.NativeFamily
open Axial.CyclicCoordinates
variable {ι : Type u} (A : ι → SL(2, ℝ)) (hA : ∀ k, 2 < |Matrix.trace (A k).val|)
variable [∀ k, DiscreteTopology (Subgroup.zpowers (A k))]
variable (w : ι → ℝ) (hw : ∀ k, 0 < w k)
local notation "Y" => (Σ k, cyclicTube (A k) (hA k) (w k))

/-- The actual native contractions glued by the TRUE disjoint-sum topology, retaining each k. -/
def contraction : C(unitInterval × Y, Y) where
  toFun p := ⟨p.2.1, cyclicTubeContraction (A p.2.1) (hA p.2.1) (w p.2.1)
    (hw p.2.1) (p.1, p.2.2)⟩
  continuous_toFun := by
    let e : unitInterval × Y ≃ₜ Σ k, cyclicTube (A k) (hA k) (w k) × unitInterval :=
      (Homeomorph.prodComm unitInterval Y).trans Homeomorph.sigmaProdDistrib
    have H : Continuous (fun q : (Σ k, cyclicTube (A k) (hA k) (w k) × unitInterval) =>
        (⟨q.1, cyclicTubeContraction (A q.1) (hA q.1) (w q.1) (hw q.1)
          (q.2.2, q.2.1)⟩ : Y)) := by
      apply continuous_sigma
      intro k
      exact continuous_sigmaMk.comp
        ((cyclicTubeContraction (A k) (hA k) (w k) (hw k)).continuous.comp
          (continuous_snd.prodMk continuous_fst))
    exact H.comp e.continuous

theorem contraction_zero (p : Y) : contraction A hA w hw (0, p) = p := by
  cases p with
  | mk k p =>
    exact congrArg (fun q : cyclicTube (A k) (hA k) (w k) => (⟨k, q⟩ : Y))
      ((cyclicTubeContraction (A k) (hA k) (w k) (hw k)).map_zero_left p)

theorem contraction_height (s : unitInterval) (p : Y) :
    nativeTubeHeight (A p.1) (hA p.1) (w p.1) (contraction A hA w hw (s, p)).2 =
      (1 - (s : ℝ)) * nativeTubeHeight (A p.1) (hA p.1) (w p.1) p.2 :=
  nativeTubeContraction_height (A p.1) (hA p.1) (w p.1) (hw p.1) s p.2

theorem contraction_one_height (p : Y) :
    nativeTubeHeight (A p.1) (hA p.1) (w p.1) (contraction A hA w hw (1, p)).2 = 0 := by
  rw [contraction_height]
  simp

theorem contraction_fixed (s : unitInterval) (p : Y)
    (hp : nativeTubeHeight (A p.1) (hA p.1) (w p.1) p.2 = 0) :
    contraction A hA w hw (s, p) = p := by
  cases p with
  | mk k p =>
    change (⟨k, _⟩ : Y) = (⟨k, p⟩ : Y)
    congr 1
    exact cyclicTubeContraction_fixed (A k) (hA k) (w k) (hw k) p
      ((cyclicTubeProduct_zero_iff (A k) (hA k) (w k) p).mpr hp) s

end WP.Geometry.HyperbolicModel.NativeFamily

namespace WP.Geometry.HyperbolicModel.FiniteCut
open ConvexDomain PrimitiveAxisBridge Axial.CyclicCoordinates
open WP.External.HyperbolicPacking
variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable (z : ℍ) (hz : z ∈ cutOpen Δ F)
local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "B" => boundary Γ C
local notation "J" => ConnectedComponents B
local notation "E" => finiteCutEvenGroup Δ F z hz
local notation "S" => finiteCutEvenComplete Δ hf F hs hd z hz
local notation "a" => finiteCutEvenBoundaryAxis Δ F hs hd z hz

/-- TRUE signed native tubes and TRUE U/V interior cover, all on the SAME original double. -/
theorem exists_actual_finiteCut_signed_native_cover (hB : (B).Nonempty) :
    letI := finiteCutEven_discrete Δ F hs hd z hz
    letI := finiteCutEven_free Δ F hs hd z hz
    ∃ γ : J → E, ∃ hγ : ∀ k, 2 < |Matrix.trace (γ k : SL(2, ℝ)).val|,
      letI : ∀ k, DiscreteTopology (Subgroup.zpowers (γ k : SL(2, ℝ))) :=
        fun k => cyclic_discreteTopology (γ k) (hγ k)
      letI : ∀ k, IsCancelSMul (Subgroup.zpowers (γ k : SL(2, ℝ))) ℍ :=
        fun k => cyclic_isCancelSMul (γ k) (hγ k)
      let W := fun k => Real.arsinh (1 / Real.sinh ((a k).period / 2))
      let L := finiteCutDoubleLeft Δ F z hB
      let R := finiteCutDoubleRight Δ F z hB
      ∃ κ : (Σ k, cyclicTube (γ k) (hγ k) (W k)) → finiteCutMetricDouble Δ F z hB,
      ∃ σ : J → Bool,
        IsOpenEmbedding κ ∧ (∀ k, 0 < W k) ∧
        κ '' {p | nativeTubeHeight (γ p.1) (hγ p.1) (W p.1) p.2 = 0} = L '' B ∧
        (∀ k, if σ k then
          ((∀ p, 0 < nativeTubeHeight (γ k) (hγ k) (W k) p → κ ⟨k, p⟩ ∈ range L) ∧
            (∀ p, nativeTubeHeight (γ k) (hγ k) (W k) p < 0 → κ ⟨k, p⟩ ∈ range R)) else
          ((∀ p, 0 < nativeTubeHeight (γ k) (hγ k) (W k) p → κ ⟨k, p⟩ ∈ range R) ∧
            (∀ p, nativeTubeHeight (γ k) (hγ k) (W k) p < 0 → κ ⟨k, p⟩ ∈ range L))) ∧
        IsOpen (range L ∪ range κ) ∧ IsOpen (range R ∪ range κ) ∧
        (range L ∪ range κ) ∪ (range R ∪ range κ) = univ ∧
        (range L ∪ range κ) ∩ (range R ∪ range κ) = range κ ∧
        ∃ e : finiteCutMetricDouble Δ F z hB ≃ᵢ (S).Point,
          ∀ p, e (κ p) = WP.Geometry.HyperbolicCollar.cyclicInclusion E (γ p.1) p.2.val := by
  classical
  let := finiteCutEven_discrete Δ F hs hd z hz
  let := finiteCutEven_free Δ F hs hd z hz
  obtain ⟨γ, hγ, κ, hκ, hzero, e, he⟩ :=
    exists_actual_finiteCut_double_boundary_collars Δ hf F hs hd z hz hB
  refine ⟨γ, hγ, ?_⟩
  let (k : J) : DiscreteTopology (Subgroup.zpowers (γ k : SL(2, ℝ))) :=
    cyclic_discreteTopology (γ k) (hγ k)
  let (k : J) : IsCancelSMul (Subgroup.zpowers (γ k : SL(2, ℝ))) ℍ :=
    cyclic_isCancelSMul (γ k) (hγ k)
  let W := fun k => Real.arsinh (1 / Real.sinh ((a k).period / 2))
  let L := finiteCutDoubleLeft Δ F z hB
  let R := finiteCutDoubleRight Δ F z hB
  have hw (k : J) : 0 < W k := Real.arsinh_pos_iff.mpr
    (div_pos zero_lt_one (Real.sinh_pos_iff.mpr (div_pos (a k).period_pos (by norm_num))))
  change κ '' {p | nativeTubeHeight (γ p.1) (hγ p.1) (W p.1) p.2 = 0} = L '' B at hzero
  have hz0 (p : Σ k, cyclicTube (γ k) (hγ k) (W k)) :
      κ p ∈ L '' B ↔ nativeTubeHeight (γ p.1) (hγ p.1) (W p.1) p.2 = 0 := by
    constructor
    · intro hp
      rw [← hzero] at hp
      obtain ⟨q, hq, hqp⟩ := hp
      exact (hκ.injective hqp) ▸ hq
    · intro hp
      rw [← hzero]
      exact ⟨p, hp, rfl⟩
  let : Nonempty B := hB.to_subtype
  have hclosed := finiteCut_physicalBoundary_closed Δ F z
  have hdense := finiteCutBoundary_dense_compl Δ F z hz
  have hsigned (k : J) :
      ((∀ p, 0 < nativeTubeHeight (γ k) (hγ k) (W k) p → κ ⟨k, p⟩ ∈ range L) ∧
        (∀ p, nativeTubeHeight (γ k) (hγ k) (W k) p < 0 → κ ⟨k, p⟩ ∈ range R)) ∨
      ((∀ p, 0 < nativeTubeHeight (γ k) (hγ k) (W k) p → κ ⟨k, p⟩ ∈ range R) ∧
        (∀ p, nativeTubeHeight (γ k) (hγ k) (W k) p < 0 → κ ⟨k, p⟩ ∈ range L)) := by
    have halves := nativeTube_halves_preconnected (γ k) (hγ k) (W k) (hw k)
    exact WP.Geometry.MetricDouble.open_chart_signed_halves B hclosed hdense
      (fun p => κ ⟨k, p⟩) (hκ.comp IsOpenEmbedding.sigmaMk)
      (nativeTubeHeight (γ k) (hγ k) (W k)) (fun p => hz0 ⟨k, p⟩)
      halves.1 halves.2 (nativeTubeZero (γ k) (hγ k) (W k) (hw k))
      (nativeTubeZero_height (γ k) (hγ k) (W k) (hw k))
  have chooseSign (k : J) : ∃ b : Bool, if b then
      ((∀ p, 0 < nativeTubeHeight (γ k) (hγ k) (W k) p → κ ⟨k, p⟩ ∈ range L) ∧
        (∀ p, nativeTubeHeight (γ k) (hγ k) (W k) p < 0 → κ ⟨k, p⟩ ∈ range R)) else
      ((∀ p, 0 < nativeTubeHeight (γ k) (hγ k) (W k) p → κ ⟨k, p⟩ ∈ range R) ∧
        (∀ p, nativeTubeHeight (γ k) (hγ k) (W k) p < 0 → κ ⟨k, p⟩ ∈ range L)) := by
    rcases hsigned k with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  let σ : J → Bool := fun k => Classical.choose (chooseSign k)
  have hσ (k : J) := Classical.choose_spec (chooseSign k)
  have hseam : L '' B ⊆ range κ := by
    rw [← hzero]
    exact image_subset_range _ _
  have hcover := WP.Geometry.MetricDouble.thickening_open_cover B hclosed
    (range κ) hκ.isOpen_range hseam
  exact ⟨κ, σ, hκ, hw, hzero, hσ, hcover.1, hcover.2.1,
    hcover.2.2.1, hcover.2.2.2, e, he⟩
end WP.Geometry.HyperbolicModel.FiniteCut
