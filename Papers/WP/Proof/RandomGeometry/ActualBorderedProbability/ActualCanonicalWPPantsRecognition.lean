import Papers.WP.Proof.Local.MarkedReference.ActualPantsComponentEuler
import Papers.WP.Proof.Local.GenuineCutModuli.ActualChamberPantsInterior
import Papers.WP.Proof.Critical.PantsClusterDomain
import Papers.WP.Proof.Critical.PantsClusterBoundaryCard
import Papers.WP.Proof.Critical.ActualRecording.FiniteCutPantsTopology
import Papers.WP.Proof.Spectral.CriticalMatching.NativePantsEnds.NativeGenusCusps
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualNativeWPOrderedCutPieces

/-! Boundary-aware recognition on a genuine marked finite cut. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.GenuineChildCut

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.PantsCluster WP.Geometry.HyperbolicCusps WP.Critical.PantsCluster
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut

/-- The numerical type is equivalent to the existence of a boundary-preserving
homeomorphism of the whole surface onto the twice-punctured closed disk. -/
def RecognizesPants (B : BorderedGeometry.{0, 0}) : Prop :=
  HasPantsTopology B ↔ B.genus = 0 ∧ B.cusps = 2 ∧ B.boundaries = 1

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

theorem finite_cut_recognizes_pants
    (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)
    (hf : OrbitSurface.area Δ univ ≠ ⊤)
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d)) :
    RecognizesPants (OriginalBD.borderedGeometry Δ F z hz hf hs hd) := by
  let B := OriginalBD.borderedGeometry Δ F z hz hf hs hd
  constructor
  · intro hp
    have hb : B.boundaries = 1 := actual_pants_boundaries_eq_one B hp
      (IntrinsicBoundary.boundaryRealization Δ F z hz hf hs hd)
    have hEuler : B.negativeEuler = 1 := by
      obtain ⟨e, he⟩ := hp
      let E : intrinsicInterior B ≃ₜ {z : TwicePuncturedDisk // ‖z.val‖ < 1} :=
        e.subtype (fun p => by
          change p ∈ intrinsicInterior B ↔ _
          rw [intrinsic_interior_eq_compl_boundary, mem_compl_iff, he]
          exact ⟨lt_of_le_of_ne (e p).property.1, ne_of_lt⟩)
      exact Local.MarkedReference.actual_pants_component_negativeEuler Δ F z hz hf hs hd
        (E.trans twicePuncturedOpenDiskHomeomorph)
    have ha : B.surface.area univ = ENNReal.ofReal (2 * Real.pi) := by
      rw [B.gauss_bonnet, hEuler, Nat.cast_one, mul_one]
    obtain ⟨hg, hn⟩ := Stage1.NativePantsEnds.native_genus_zero_two_cusps
      Δ F z hz hf hs hd hp hb ha
    exact ⟨hg, hn, hb⟩
  · rintro ⟨hg, hn, hb⟩
    exact Stage1.NonPantsTypes.actual_finitecut_hasPantsTopology Δ F z hz hf hs hd hg hn hb

theorem native_actual_cut_recognizes_pants (hf : OrbitSurface.area Δ univ ≠ ⊤)
    {n r : ℕ} (β : Fin n ≃ ParabolicCuspClass Δ)
    (κ : Fin r → Classes.Primitive Δ) (hi : Injective κ)
    (hs : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ i)).axis)
      (Ico 0 (Classes.length Δ (κ i))))
    (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
    (E : MulticurveCutData n r) (iso : (cutData Δ κ hi hs hd hf β).Isomorphism E)
    (c : Fin E.components) :
    RecognizesPants ((nativeActualCutPieces Δ hf β κ hi hs hd E iso).piece c).model := by
  let F := orderedCut Δ κ
  let v := (componentEquiv Δ κ hi hs hd hf β).symm (iso.vertexEquiv.symm c)
  exact finite_cut_recognizes_pants Δ F (GlobalFactory.lift Δ F v) (GlobalFactory.lift_mem Δ F v)
    hf (orderedCut_simple Δ κ hs) (orderedCut_disjoint Δ κ hd)

end WP.V5.GenuineChildCut
