import Papers.WP.Proof.Local.GenuineCutModuli.Objects
import Papers.WP.Proof.Local.WeilPetersson.Classical.FrickeCoreCalibration
import Papers.WP.Proof.Local.FullWordCut.AxisSets
import Papers.WP.Proof.Geometry.CoherentSL.Lift

/-! Read all actual frontier points in the positive labels of the
original marked Fricke source. The existing complete boundary system
provides the trace, then the same PSL quotient recovers its physical lift. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BorderedWP WP.V5.Local.CoreCover
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.GenuineChildCut
open WP.V5.Local.BasedCarrier WP.V5.Local.CoreMarking WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel.ConvexDomain

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {A : HyperbolicCurveGeometry.{u,v,w} G} {B : AmbientRealization A}
  {hc : CompleteAmbient B} {S : SourceBundle B hc}

/-- Every frontier point belongs to a deck translate of an original
positive peripheral axis, for the same represented piece and the same
physical quotient. Conjugating or inverting the primitive representative
preserves the original positive label. -/
theorem original_marked_cuff_frontier_of_lift {g n : ℕ} {hs : Stable g n}
    (T : ClassicalWPTypeSource S g n hs) (L : Fin n → ℝ)
    (ρ : MarkedRepresentation T.referencePeripheral L)
    (l : SL2Lift (Deck (markedImage ρ))) :
    let Γ := markedImage ρ
    LocallyGeodesicBoundary (coreDomain (Deck Γ)) ∧
      ∀ z ∈ frontier (coreDomain (Deck Γ)),
        ∃ i : {i : Fin n // 0 < L i}, ∃ a : Deck Γ,
          ∃ y ∈ axisSet (ρ.val.hom (T.referencePeripheral.generator i.val)), (a : PSL2) • y = z := by
  let Γ := markedImage ρ
  let : DiscreteTopology (Deck Γ) := Γ.property.1
  let : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) Γ.property.2
  obtain ⟨hFG,hNC,hData⟩ :=
    WP.V5.Local.WeilPetersson.Classical.labelled_fricke_core_metric T L ρ
  refine ⟨(FGCore.Classical.finitelyGenerated_core_geometry (Deck Γ) l hFG hNC).2.1,?_⟩
  change ∀ z ∈ frontier (coreDomain (Deck Γ)),
    ∃ i : {i : Fin n // 0 < L i}, ∃ a : Deck Γ,
      ∃ y ∈ axisSet (ρ.val.hom (T.referencePeripheral.generator i.val)), (a : PSL2) • y = z
  intro z hz
  obtain ⟨β,labels,hLabel⟩ := (hData l).2
  let p : CoreBoundary Γ := ⟨projection Γ z,z,hz,rfl⟩
  obtain ⟨j,w,hw,hProj⟩ := β.trace_cover p
  obtain ⟨i,rfl⟩ := labels.surjective j
  have hEq : projection Γ w = projection Γ z := hProj
  obtain ⟨a,ha⟩ := (projection_eq_iff Γ w z).mp hEq
  let ax := β.axis (labels i)
  have hAxis : w ∈ axisSet (ax.deck : PSL2) := by
    rw [axisSet_eq_range (ax.deck : PSL2) ax.axis ax.isometry ax.period ax.period_pos ax.translates]
    exact hw
  obtain ⟨b,hMatch⟩ := (hLabel i).2
  let g₀ := ρ.val.hom (T.referencePeripheral.generator i.val)
  have hImage : w ∈ (fun y : ℍ => (b : PSL2) • y) '' axisSet g₀ := by
    rcases hMatch with h | h
    · change (ax.deck : PSL2) = (b : PSL2) * g₀ * (b : PSL2)⁻¹ at h
      simpa only [h,WP.V5.Local.FullWordCut.axisSet_conjugate] using hAxis
    · change (ax.deck : PSL2) = (b : PSL2) * g₀⁻¹ * (b : PSL2)⁻¹ at h
      simpa only [h,WP.V5.Local.FullWordCut.axisSet_conjugate,WP.V5.Local.FullWordCut.axisSet_inv] using hAxis
  obtain ⟨y,hy,rfl⟩ := hImage
  refine ⟨i,a*b,y,hy,?_⟩
  change ((a : PSL2) * (b : PSL2)) • y = z
  rw [mul_smul]
  exact ha

namespace PrescribedGraphFrames

variable {W₀ : ClassicalWPSource S} {n r : ℕ} {D : MulticurveCutData n r}
  {st : ∀ c, Stable (D.genus c) (D.boundaryCount c)} {x : PositiveLengths r}
  (ρ : ∀ c, PieceRepresentation W₀ D st x.val c)

/-- The actual original children supply their own cuff atlas. The zero
slots remain the original cusps while the atlas enumerates precisely the
positive slots and covers every boundary lift. -/
theorem original_prescribed_child_cuff_atlas (c : Fin D.components) :
    LocallyGeodesicBoundary (coreDomain (ρ c).val.hom.range) ∧
      ∀ z ∈ frontier (coreDomain (ρ c).val.hom.range),
        ∃ i : {i : Fin (D.boundaryCount c) // 0 < D.boundaryLengths x.val c i},
          ∃ a : (ρ c).val.hom.range,
            ∃ y ∈ axisSet ((ρ c).val.hom ((pieceReference W₀ D st c).generator i.val)),
              (a : PSL2) • y = z := by
  let Γ := markedImage (ρ c)
  let : DiscreteTopology (Deck Γ) := Γ.property.1
  let l := classicalLift (Deck Γ) Γ.property.2
  exact original_marked_cuff_frontier_of_lift
    (W₀.typeData (D.genus c) (D.boundaryCount c) (st c))
    (D.boundaryLengths x.val c) (ρ c) l

end PrescribedGraphFrames
end WP.V5.Stage1.DisjointCarriers
