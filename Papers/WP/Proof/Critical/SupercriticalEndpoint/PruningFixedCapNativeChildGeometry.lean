import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapChildSignature

/-! The chosen original marked child is the native one-waist quotient
on the same actual cut region, with its physical source lift. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4500000

open Set
open scoped UpperHalfPlane MatrixGroups Classical

namespace WP.V5.Stage1.PruningAttachment

open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift
open WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.OriginalMarkedCut
open WP.V5.EndpointCuts WP.V5.CutComponentFamily
open WP.V5.PreassignedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain GlobalFactory
open WP.Geometry.HyperbolicCusps

universe u v w

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (C : CompleteAmbient A)
  {g n : ℕ} (X : G.Moduli g n (fun _ => 0))

local notation "B" => A.model g n X
local notation "hc" => C g n X
local notation "l" => chosenSourceLift (BorderedGeometry.surface B)
local instance selectedChildDiscrete : DiscreteTopology (l).group := chosenSourceLift_discrete (B).surface
local instance selectedChildFree : IsCancelSMul (l).group ℍ := chosenSourceLift_free (B).surface
local notation "E" γ =>
  cutClasses (BorderedGeometry.surface B) hc (BorderedGeometry.curves B) l
    (physicalCut A X (fun _ : Fin 1 => γ))
local notation "hf" => source_lift_finite_area (BorderedGeometry.surface B) hc l

theorem original_marked_one_waist_child_native_geometry
    (β : Fin n ≃ ParabolicCuspClass (l).group) {d : ℝ}
    (σ : Window B 1 d) (v : Fin (descriptor B hc l β σ).components)
    (γ : H.Primitive g n X) (hWaist : σ.val 0 = A.primitiveEquiv g n X γ) :
    ∃ (z : ℍ) (hz : z ∈ cutOpen (l).group (E γ))
      (hs : ∀ c ∈ E γ,
        InjOn (OrbitSurface.projection (l).group ∘ (Classes.representative (l).group c).axis)
          (Ico 0 (Classes.length (l).group c)))
      (hd : ∀ c ∈ E γ, ∀ d ∈ E γ, c ≠ d →
        Disjoint (Classes.trace (l).group c) (Classes.trace (l).group d)),
      (piece B hc l β σ v).model.surface =
        IntrinsicULift.liftSurface.{u} (finiteCutQuotientSurface (l).group hf (E γ) hs hd z hz) ∧
      sourceImage B hc l (E γ) z =
        (piece B hc l β σ v).point '' intrinsicInterior (piece B hc l β σ v).model := by
  let f := nativeTuple B hc l σ
  let hi := nativeTuple_injective B hc l σ
  let hsim := nativeTuple_simple B hc l σ
  let hdis := nativeTuple_disjoint B hc l σ
  let F := MarkedCut.orderedCut (l).group f
  let z := componentPoint B hc l f hi hsim hdis β v
  let hs := MarkedCut.orderedCut_simple (l).group f hsim
  let hd := MarkedCut.orderedCut_disjoint (l).group f hdis
  have hz : z ∈ cutOpen (l).group F := lift_mem (l).group _ _
  have hF : F = E γ := by
    have hAll (i : Fin 1) : σ.val i = A.primitiveEquiv g n X γ :=
      Subsingleton.elim (0 : Fin 1) i ▸ hWaist
    ext c
    simp [F,f,MarkedCut.orderedCut,nativeTuple,physicalCut,cutClasses,hAll]
  have hRegion : sourceImage B hc l F z =
      (piece B hc l β σ v).point '' intrinsicInterior (piece B hc l β σ v).model := by
    change (sourceIsometry (B).surface hc l) '' ambientComponentImage (l).group F z =
      (pieceAt B hc l f hi hsim hdis β v).point '' intrinsicInterior
        (pieceAt B hc l f hi hsim hdis β v).model
    rw [pieceAt,IntrinsicULift.sourcePiece_image]
    exact congrArg ((sourceIsometry (B).surface hc l) '' ·)
      (IntrinsicBoundary.ambient_image_interior (l).group F z hz hf hs hd).symm
  let actual (J : Finset (Classes.Primitive (l).group)) :=
    ∃ (hz : z ∈ cutOpen (l).group J)
      (hs : ∀ c ∈ J,
        InjOn (OrbitSurface.projection (l).group ∘ (Classes.representative (l).group c).axis)
          (Ico 0 (Classes.length (l).group c)))
      (hd : ∀ c ∈ J, ∀ d ∈ J, c ≠ d →
        Disjoint (Classes.trace (l).group c) (Classes.trace (l).group d)),
      (piece B hc l β σ v).model.surface =
        IntrinsicULift.liftSurface.{u} (finiteCutQuotientSurface (l).group hf J hs hd z hz) ∧
      sourceImage B hc l J z =
        (piece B hc l β σ v).point '' intrinsicInterior (piece B hc l β σ v).model
  have hActual : actual F := ⟨hz,hs,hd,rfl,hRegion⟩
  obtain ⟨hz',hs',hd',hQ,hImage⟩ : actual (E γ) := hF ▸ hActual
  exact ⟨z,hz',hs',hd',hQ,hImage⟩

end WP.V5.Stage1.PruningAttachment
