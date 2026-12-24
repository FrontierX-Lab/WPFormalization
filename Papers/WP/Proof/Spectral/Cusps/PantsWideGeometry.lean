import Papers.WP.Proof.Geometry.ActualFiniteCutOriginalBordered
import Papers.WP.Proof.Geometry.ActualCutRestrictionH1.ActualClosedCutArea
import Papers.WP.Proof.Geometry.ActualGraphTrialMinmax.ActualCuspGraphCount
import Papers.WP.Proof.Topology.ActualFiniteCutSameImageCusps
import Papers.WP.Proof.Topology.ActualFiniteCutSideCatalogEquivalence
import Papers.WP.Proof.Spectral.Cusps.ShortPantsActualSingleWaist

/-! Boundary count and area of each of the same disjoint pants components. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Spectral.ShortPantsResidual

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open GlobalFactory MarkedCut RegionCompletion
open WP.Geometry.HyperbolicCusps WP.V5.Stage1.CoreDoubleSeam
open WP.V5.Stage1.FermiCollar

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))

include hs hd hf in
/-- Re-express a disjoint nonempty collection of type (0,2,1) components using
the chosen component lifts without changing the boundary count or area. -/
theorem pants_wide_geometry {k : ℕ} (hk : 0 < k)
    (z : Fin k → ℍ) (hz : ∀ i, z i ∈ cutOpen Δ F)
    (hType : ∀ i, let Q := OriginalBD.borderedGeometry Δ F (z i) (hz i) hf hs hd
      Q.genus = 0 ∧ Q.cusps = 2 ∧ Q.boundaries = 1)
    (hDisj : Pairwise (Disjoint on fun i => ambientComponentImage Δ F (z i))) :
    ¬ IsCompact (univ : Set (OrbitSurface Δ)) ∧
    ∃ v : Fin k → Components Δ F, Injective v ∧
      (∀ i, Nat.card (ConnectedComponents (boundary (groupAt Δ F (v i))
        (pieceDomain Δ F (GlobalFactory.lift Δ F (v i))))) = 1) ∧
      ∀ i, OrbitSurface.area Δ (componentImage Δ F (v i)) = ENNReal.ofReal (2 * Real.pi) := by
  classical
  let i₀ : Fin k := ⟨0, hk⟩
  have hcusps : Nat.card (ParabolicCuspClass (pieceGroup Δ F (z i₀))) = 2 :=
    (hType i₀).2.1
  have hExists : Nonempty (ParabolicCuspClass (pieceGroup Δ F (z i₀))) := by
    by_contra hn
    let : IsEmpty (ParabolicCuspClass (pieceGroup Δ F (z i₀))) := not_nonempty_iff.mp hn
    simp at hcusps
  let p := finiteCutCuspClassMap Δ F (z i₀) (hz i₀) hExists.some
  have hnc := actual_surface_noncompact_of_cusp_class Δ p
  let v (i : Fin k) := factoryVertex Δ F (z i) (hz i)
  have hInj : Function.Injective v := by
    intro i j hij
    by_contra hne
    have heq : ambientComponentImage Δ F (z i) = ambientComponentImage Δ F (z j) := by
      rw [factory_image_eq Δ F (z i) (hz i), factory_image_eq Δ F (z j) (hz j)]
      exact congrArg (componentImage Δ F) hij
    have hpi : OrbitSurface.projection Δ (z i) ∈ ambientComponentImage Δ F (z i) :=
      ⟨z i, mem_cutComponent Δ F (z i) (hz i), rfl⟩
    have hpj : OrbitSurface.projection Δ (z i) ∈ ambientComponentImage Δ F (z j) := heq ▸ hpi
    exact Set.disjoint_left.mp (hDisj hne) hpi hpj
  refine ⟨hnc, v, hInj, ?_, ?_⟩
  · intro i
    let e := (factoryPointTransport Δ F (z i) (hz i)).toHomeomorph.subtype
      (factoryPointTransport_boundary Δ F (z i) (hz i))
    exact (Nat.card_congr (WP.Topology.FiniteCircleComponents.homeomorphComponents e)).symm.trans
      (hType i).2.2
  · intro i
    rw [show componentImage Δ F (v i) = ambientComponentImage Δ F (z i) from
      (factory_image_eq Δ F (z i) (hz i)).symm]
    have hBound : Nat.card (ConnectedComponents (boundary (pieceGroup Δ F (z i))
        (pieceDomain Δ F (z i)))) = 1 := (hType i).2.2
    have hEuler : finiteCutBettiEuler Δ hf F hs hd (z i) (hz i) = -1 := by
      have h := OriginalBD.geometricGenus_euler Δ F (z i) (hz i) hf hs hd
      have hg : OriginalBD.geometricGenus Δ F (z i) (hz i) hf hs hd = 0 := (hType i).1
      have hc : Nat.card (ParabolicCuspClass (pieceGroup Δ F (z i))) = 2 :=
        (hType i).2.1
      rw [hg, hc, hBound] at h
      norm_num at h
      exact h
    have hMP := actual_closed_cut_measurePreserving Δ F (z i) (hz i)
    have h := congrArg (fun ν => ν univ) hMP.map_eq
    rw [Measure.map_apply hMP.measurable MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ] at h
    have hArea := finiteCut_area_betti_euler Δ hf F hs hd (z i) (hz i)
    rw [hEuler] at hArea
    change canonicalArea (pieceGroup Δ F (z i)) (pieceDomain Δ F (z i)) univ = _ at hArea
    change OrbitSurface.area Δ (ambientComponentImage Δ F (z i)) = _
    rw [← h]
    convert hArea using 1
    norm_num

end WP.V5.Spectral.ShortPantsResidual
