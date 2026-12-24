import Papers.WP.Proof.Local.ActualCutComponentFamily.Marked
import Papers.WP.Proof.Local.BorderedSource.ActualCoarseCapMask
import Papers.WP.Proof.Local.BorderedSource.NativeFamily

/-! The actual coarse one-cuff cut realizes a point of the original
positive-length WP cap slice. Its value carries the original ambient mask. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Classical

namespace WP.V5.Local.BorderedSource

open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.CutComponentFamily WP.V5.Stage1.CoherentLift WP.V5.Local.CoreSL
open WP.V5.Spectral
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain GlobalFactory OriginalBD
open WP.Geometry.HyperbolicCusps

universe u v w
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hcA : CompleteAmbient A} {B₀ : SourceBundle A hcA} {W : ClassicalWPSource B₀}
  {M : HuangBorderedModuliFamily.{u,v,w} G}

variable (B : BorderedGeometry.{u,w}) (hc : B.surface.domain = univ)
  (h : DeckRegularity B.surface) (l : SL2Lift (sourceDeck B.surface))
local instance capMaskValuationDiscrete : DiscreteTopology l.group := source_lift_discrete B.surface l
local instance capMaskValuationFree : IsCancelSMul l.group ℍ := source_lift_free B.surface l

variable (C : Finset (Classes.Primitive l.group))
  (hs : ∀ c ∈ C, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
    (Ico 0 (Classes.length l.group c)))
  (hd : ∀ c ∈ C, ∀ d ∈ C, c ≠ d → Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
  (z : ℍ) (hz : z ∈ cutOpen l.group C)

local notation "hf" => source_lift_finite_area B.surface hc l
local notation "cap" => OriginalBD.borderedGeometry l.group C z hz hf hs hd
local notation "capSurface" => finiteCutQuotientSurface l.group hf C hs hd z hz

/-- The actual cusp count, planar genus, and sole boundary period of the
coarse cut place it on its literal cusp-first original WP slice. The WP
native cap's pulled-back mask has the same area as the corresponding
original fine chambers. -/
theorem exists_valued_WP_cap_with_original_refined_mask
    (N : ClassicalBorderedWPSource W M) (k : ℕ) (hst : Stable 0 (k+1))
    (L : ℝ) (hL : 0 < L)
    (β : Fin (cap).cusps ≃ ParabolicCuspClass (pieceGroup l.group C z))
    (hGenus : geometricGenus l.group C z hz hf hs hd = 0)
    (hCusps : (cap).cusps = k) (hBoundary : (cap).boundaries = 1)
    (hCuffLength : ∀ j, (nativeBoundary B hc h l C hs hd z hz).lengths j = L)
    (F : Finset (Classes.Primitive l.group)) (hCF : C ⊆ F)
    (K : Set (OrbitSurface l.group)) (hK : MeasurableSet K) (hAvoid : K ⊆ (cutTrace l.group F)ᶜ)
    {n : ℕ} (e : Components l.group F ≃ Fin n) :
    let x : Fin 1 → ℝ := fun _ => L
    ∃ (ρ : BorderedWP.MarkedRepresentation (W.typeData 0 (k+1) hst).referencePeripheral
        (carrierBoundaryLengths k x))
      (Ccut : CoreCoordinateRealization capSurface (BorderedWP.markedImage ρ)),
      let Y := nativeAt N.slices M 0 k 1 hst x (fun _ => hL) ρ
      let Ccap := N.native.core 0 k 1 hst x (fun _ => hL) ρ
      let nativeToAmbient := closedPieceAmbientMap l.group C z ∘ (Ccut.point ∘ Ccap.point.symm)
      Y.model.surface.area (nativeToAmbient ⁻¹' K) =
        ∑ i ∈ (Finset.univ : Finset (Fin n)).filter (fun i =>
          OrbitSurface.projection l.group (lift l.group F (e.symm i)) ∈ ambientComponentImage l.group C z),
          canonicalArea (pieceGroup l.group F (lift l.group F (e.symm i)))
            (pieceDomain l.group F (lift l.group F (e.symm i)))
            ((closedPieceAmbientMap l.group F (lift l.group F (e.symm i))) ⁻¹' K) := by
  let x : Fin 1 → ℝ := fun _ => L
  let Src := W.typeData 0 (k+1) hst
  let q : Fin ((cap).cusps + (cap).boundaries) ≃ Fin (k+1) :=
    finCongr (congrArg₂ Nat.add hCusps hBoundary)
  have hRead : carrierBoundaryLengths k x ∘ q =
      Fin.append (fun _ => 0) (nativeBoundary B hc h l C hs hd z hz).lengths := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · have hq : q (Fin.castAdd (cap).boundaries j) = Fin.castAdd 1 (finCongr hCusps j) := by
        apply Fin.ext
        rfl
      rw [Function.comp_apply,hq,carrierBoundaryLengths,Fin.append_left,Fin.append_left]
    · have hq : q (Fin.natAdd (cap).cusps j) = Fin.natAdd k (finCongr hBoundary j) := by
        apply Fin.ext
        change (cap).cusps + (j : ℕ) = k + (j : ℕ)
        rw [hCusps]
      rw [Function.comp_apply,hq,carrierBoundaryLengths,Fin.append_right,Fin.append_right,hCuffLength]
  have pants : WP.V5.Local.FN.ReferencePants Src.reference Src.referencePeripheral
      (geometricGenus l.group C z hz hf hs hd) := hGenus.symm ▸ Src.pants
  obtain ⟨_,ρ,Ccut,_,_⟩ := exists_native_labelled_marked_point B hc h l C hs hd z hz β
    Src.reference Src.referencePeripheral pants q (carrierBoundaryLengths k x) hRead
  refine ⟨ρ,Ccut,?_⟩
  exact actual_same_marked_core_cap_mask_area_eq_refinement l.group hf C F hCF hs hd z hz
    Ccut (N.native.core 0 k 1 hst x (fun _ => hL) ρ) K hK hAvoid e

end WP.V5.Local.BorderedSource
