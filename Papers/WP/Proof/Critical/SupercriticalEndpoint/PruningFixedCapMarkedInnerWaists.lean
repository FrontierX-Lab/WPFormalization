import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapMarkedBoundary
import Papers.WP.Proof.Local.BorderedSource.NativeMarkedCutCatalogue

/-! The same physical closed cap carries the original inner waists, with
their original lengths and exact preimages of the original traces. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000
open Set Topology
open scoped UpperHalfPlane MatrixGroups Classical

namespace WP.V5.Stage1.PruningAttachment

open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.V5.PreassignedCut WP.V5.EndpointCuts
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift
open WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain GlobalFactory

universe u v w z
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n r : ℕ} (o : T.Orbit g n r) (X : G.Moduli g n (fun _ => 0))
  (κ : Fin r → H.Primitive g n X) (ho : T.orbitMem o X κ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance capInnerWaistDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance capInnerWaistFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "E" i => cutClasses (BorderedGeometry.surface B) hc (BorderedGeometry.curves B) l
  (physicalCut A X (fun _ : Fin 1 => κ i))
local notation "hf" => source_lift_finite_area (BorderedGeometry.surface B) hc l

theorem original_marked_cap_inner_waists
    (i : Fin r) (U : Finset (Fin (T.cut o).components))
    (z : ℍ) (hz : z ∈ cutOpen l.group (E i))
    (hs : ∀ c ∈ E i, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
      (Ico 0 (Classes.length l.group c)))
    (hd : ∀ c ∈ E i, ∀ d ∈ E i, c ≠ d → Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
    (hOne : (OriginalBD.borderedGeometry l.group (E i) z hz hf hs hd).boundaries = 1)
    (hOpen : sourceImage B hc l (E i) z = pruningBlock (Cuts.cut o X κ ho) U \ pruningTrace A κ i)
    {Γ : WP.V5.Local.Representation.SurfaceGroup} {Y : BorderedGeometry.{u,w}}
    (Ccut : CoreCoordinateRealization (finiteCutQuotientSurface l.group hf (E i) hs hd z hz) Γ)
    (Cnative : CoreCoordinateRealization Y.surface Γ) :
    let J := {j : Fin r // pruningTrace A κ j ⊆
      pruningBlock (Cuts.cut o X κ ho) U \ pruningTrace A κ i}
    let φ := sourceIsometry (B).surface hc l
    let f := φ ∘ closedPieceAmbientMap l.group (E i) z ∘ (Ccut.point ∘ Cnative.point.symm)
    ∃ γ : J → Y.curves.Primitive, Function.Injective γ ∧
      ∀ j, Y.curves.trace (γ j) ⊆ intrinsicInterior Y ∧ SimpleTrace Y (γ j) ∧
        Y.curves.length (γ j) = H.length (κ j.val) ∧
        f ⁻¹' pruningTrace A κ j.val = Y.curves.trace (γ j) := by
  intro J φ f
  let a (j : Fin r) := A.primitiveEquiv g n X (κ j)
  let e₀ := primitiveEquiv (B).surface hc (B).curves l
  let d (j : Fin r) := e₀ (a j)
  have hTrace (j : Fin r) : φ '' Classes.trace l.group (d j) = pruningTrace A κ j :=
    primitiveEquiv_trace (B).surface hc (B).curves l (a j)
  have hInside (j : J) : Classes.trace l.group (d j.val) ⊆ ambientComponentImage l.group (E i) z := by
    have hj : pruningTrace A κ j.val ⊆ sourceImage B hc l (E i) z :=
      hOpen.symm ▸ j.property
    have hj' : φ '' Classes.trace l.group (d j.val) ⊆ φ '' ambientComponentImage l.group (E i) z :=
      (hTrace j.val).symm ▸ hj
    intro x hx
    obtain ⟨y,hy,he⟩ := hj' (mem_image_of_mem φ hx)
    exact φ.injective he ▸ hy
  let e := nativeMarkedCutPrimitiveEquiv l.group hf (E i) hs hd z hz Ccut Cnative
  let ψ (j : J) := e.symm ⟨d j.val,hInside j⟩
  have hψ (j : J) : (e (ψ j)).val = d j.val := by
    change (e (e.symm _)).val = _
    rw [e.apply_symm_apply]
  let γ (j : J) := (ψ j).val
  refine ⟨γ, ?_, ?_⟩
  · intro j k hjk
    apply Subtype.ext
    apply T.orbit_injective o X κ ho
    apply (A.primitiveEquiv g n X).injective
    apply e₀.injective
    change d j.val = d k.val
    rw [←hψ j,←hψ k,show ψ j = ψ k from Subtype.ext hjk]
  · intro j
    have h := nativeMarkedCutPrimitiveEquiv_geometry l.group hf (E i) hs hd z hz Ccut Cnative (ψ j)
    dsimp only at h
    change Classes.length l.group (e (ψ j)).val = Y.curves.length (γ j) ∧ _ at h
    rw [hψ j] at h
    refine ⟨(ψ j).property, ?_, ?_, ?_⟩
    · apply h.2.1.mp
      exact (PrimitiveTransport.primitiveEquiv_simple_iff (B).surface hc (B).curves l (a j.val)).mp
        ((AC.simple_iff g n X _).mp (T.orbit_simple o X κ ho j.val))
    · exact h.1.symm.trans
        ((primitiveEquiv_length (B).surface hc (B).curves l (a j.val)).trans (A.length_eq g n X _))
    · have hImage : f '' Y.curves.trace (γ j) = pruningTrace A κ j.val := by
        rw [←hTrace j.val,h.2.2,image_image]
        rfl
      rw [←hImage]
      have hEmb := (nativeMarkedCut_one_boundary_geometry l.group hf (E i) hs hd z hz
        Ccut Cnative hOne).1
      exact preimage_image_eq _ (φ.injective.comp hEmb.injective)

end WP.V5.Stage1.PruningAttachment
