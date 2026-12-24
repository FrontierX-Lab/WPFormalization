import Papers.WP.Proof.Spectral.CriticalMatching.ReferenceCutModel.LiftedConjugacy
import Papers.WP.Proof.Topology.ActualFiniteCutSideCatalogEquivalence
import Papers.WP.Proof.Topology.ActualFiniteCutCanonicalRegion

/-! Actual genus comparison along the complete PSL conjugacy of ordered
cut windows and their given coherent real-matrix lifts. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.DisjointCarriers

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Stage1.ReferenceCutModel
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut
open WP.Geometry.HyperbolicModel.FiniteCut.GlobalFactory
open WP.Geometry.HyperbolicModel.FiniteCut.RegionCompletion
open WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut

private theorem original_factory_area_of_point
    (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ))
    (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area Δ univ ≠ ⊤)
    (hs : ∀ c ∈ F, InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ ∘
      (Classes.representative Δ c).axis) (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (z : ℍ) (hz : z ∈ cutOpen Δ F) :
    (bordered Δ F hf hs hd (factoryVertex Δ F z hz)).surface.area univ =
      WP.Geometry.HyperbolicModel.OrbitSurface.area Δ (ambientComponentImage Δ F z) := by
  let v := factoryVertex Δ F z hz
  let z' := GlobalFactory.lift Δ F v
  have hz' : z' ∈ cutOpen Δ F := lift_mem Δ F v
  have hImage : ambientComponentImage Δ F z = ambientComponentImage Δ F z' :=
    factory_image_eq Δ F z hz
  exact (canonical_area_interior Δ F z' hz').symm.trans
    (congrArg (WP.Geometry.HyperbolicModel.OrbitSurface.area Δ) hImage.symm)

variable (Γ Λ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (m : SL2Lift (Deck Λ))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  [DiscreteTopology m.group] [IsCancelSMul m.group ℍ]
  (C : PSL2) (hDeck :
    (Deck Γ).map (MulAut.conj C).toMonoidHom = Deck Λ)
  (F : Finset (Classes.Primitive l.group)) (J : Finset (Classes.Primitive m.group))
  (hOpen : (fun z : ℍ => C • z) '' cutOpen l.group F = cutOpen m.group J)

include hOpen in
private theorem transported_ambient_component_image (z : ℍ) (hz : z ∈ cutOpen l.group F) :
    completeLiftedConjugacy Γ Λ l m C hDeck '' ambientComponentImage l.group F z =
      ambientComponentImage m.group J (C • z) := by
  let T : ℍ ≃ₜ ℍ := Homeomorph.smul C
  have hComp : T '' cutComponent l.group F z = cutComponent m.group J (C • z) := by
    have h := T.image_connectedComponentIn hz
    change T '' cutComponent l.group F z = connectedComponentIn (T '' cutOpen l.group F) (C • z) at h
    rw [show T '' cutOpen l.group F = cutOpen m.group J from hOpen] at h
    exact h
  unfold ambientComponentImage
  rw [Set.image_image,← hComp,Set.image_image]
  exact image_congr fun w _ => completeLiftedConjugacy_projection Γ Λ l m C hDeck w

variable (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ ≠ ⊤)
  (hf' : WP.Geometry.HyperbolicModel.OrbitSurface.area m.group univ ≠ ⊤)
  (hs : ∀ c ∈ F, InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ∘
    (Classes.representative l.group c).axis) (Ico 0 (Classes.length l.group c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
  (hs' : ∀ c ∈ J, InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection m.group ∘
    (Classes.representative m.group c).axis) (Ico 0 (Classes.length m.group c)))
  (hd' : ∀ c ∈ J, ∀ d ∈ J, c ≠ d → Disjoint (Classes.trace m.group c) (Classes.trace m.group d))

include hDeck in
/-- Both raw factory areas refer to the same transported open region
in the complete original quotients. -/
theorem original_lifted_raw_factory_area_eq (z : ℍ) (hz : z ∈ cutOpen l.group F) :
    let hz' : C • z ∈ cutOpen m.group J := hOpen ▸ mem_image_of_mem (fun w : ℍ => C • w) hz
    (bordered l.group F hf hs hd (factoryVertex l.group F z hz)).surface.area univ =
      (bordered m.group J hf' hs' hd' (factoryVertex m.group J (C • z) hz')).surface.area univ := by
  let hz' : C • z ∈ cutOpen m.group J := hOpen ▸ mem_image_of_mem (fun w : ℍ => C • w) hz
  let Q := completeLiftedConjugacy Γ Λ l m C hDeck
  have hImage : Q '' ambientComponentImage l.group F z = ambientComponentImage m.group J (C • z) :=
    transported_ambient_component_image Γ Λ l m C hDeck F J hOpen z hz
  have hPre : Q ⁻¹' ambientComponentImage m.group J (C • z) = ambientComponentImage l.group F z := by
    rw [← hImage,Set.preimage_image_eq _ Q.injective]
  have h := (completeLiftedConjugacy_measurePreserving Γ Λ l m C hDeck).measure_preimage
    (ambientComponentImage_open m.group J (C • z)).measurableSet.nullMeasurableSet
  rw [hPre] at h
  calc
    _ = _ := original_factory_area_of_point l.group F hf hs hd z hz
    _ = _ := h
    _ = _ := (original_factory_area_of_point m.group J hf' hs' hd' (C • z) hz').symm

include hDeck in
/-- The raw geometric genus survives the exact complete conjugacy once
the already identified cusp and boundary counts are passed to both
original Gauss–Bonnet formulas. -/
theorem original_lifted_raw_factory_genus_eq (z : ℍ) (hz : z ∈ cutOpen l.group F) :
    let hz' : C • z ∈ cutOpen m.group J := hOpen ▸ mem_image_of_mem (fun w : ℍ => C • w) hz
    let B := bordered l.group F hf hs hd (factoryVertex l.group F z hz)
    let B' := bordered m.group J hf' hs' hd' (factoryVertex m.group J (C • z) hz')
    B.cusps + B.boundaries = B'.cusps + B'.boundaries → B'.genus = B.genus := by
  let hz' : C • z ∈ cutOpen m.group J := hOpen ▸ mem_image_of_mem (fun w : ℍ => C • w) hz
  let B := bordered l.group F hf hs hd (factoryVertex l.group F z hz)
  let B' := bordered m.group J hf' hs' hd' (factoryVertex m.group J (C • z) hz')
  dsimp only
  intro hCount
  have hA := congrArg ENNReal.toReal
    (original_lifted_raw_factory_area_eq Γ Λ l m C hDeck F J hOpen hf hf' hs hd hs' hd' z hz)
  change (B.surface.area univ).toReal = (B'.surface.area univ).toReal at hA
  rw [B.gauss_bonnet,B'.gauss_bonnet,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.pi * (B.negativeEuler:ℝ)),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.pi * (B'.negativeEuler:ℝ))] at hA
  have hEuler := mul_left_cancel₀ (by positivity : (2*Real.pi:ℝ) ≠ 0) hA
  have hB : (B.negativeEuler:ℝ)+2 = 2*(B.genus:ℝ)+(B.cusps:ℝ)+(B.boundaries:ℝ) := by
    exact_mod_cast B.euler_eq
  have hB' : (B'.negativeEuler:ℝ)+2 = 2*(B'.genus:ℝ)+(B'.cusps:ℝ)+(B'.boundaries:ℝ) := by
    exact_mod_cast B'.euler_eq
  have hCountReal : (B.cusps:ℝ)+(B.boundaries:ℝ) = (B'.cusps:ℝ)+(B'.boundaries:ℝ) := by
    exact_mod_cast hCount
  exact_mod_cast (show (B'.genus:ℝ) = (B.genus:ℝ) by linarith)

end WP.V5.Stage1.DisjointCarriers
