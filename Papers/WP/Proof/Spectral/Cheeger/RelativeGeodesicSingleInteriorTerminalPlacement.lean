import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualAxialTerminalData

/-! A single actual interior primitive interface yields the original
terminal placement object, including its moved side and exact wall. -/

noncomputable section
set_option autoImplicit false
open Function Filter Set Topology
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.FreeLoops
open WP.External.ShortLoopStraighteningGeometry WP.Topology.SimpleLoopPrimitive WP.V5.Stage1.FermiCollar

namespace WP.Spectral.RelativeGeodesic

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "π" => OrbitSurface.projection Γ
local notation "X" => Space Γ C

include hf hs hd hz in
/-- The single positive-length smooth contour in the original finite cut
satisfies the exact terminal placement interface at its given nonboundary
wall. The stationary terminal family is fed to the original side and
neighborhood assembly. -/
theorem finiteCut_terminalPlacement_of_single_smooth_interior_contour
    (D : Set X) (f : ClosedLoop X) (hFront : frontier D = f.trace)
    (hSimple : f.Simple) (hSmooth : smoothClosedLoop Γ C f)
    (hInside : f.trace ⊆ relativeInterior Γ C)
    (hPositive : (closedPieceLoopInOrbit f).PositiveHomotopyLength)
    (c : Classes.Primitive Γ) (hc : ¬ Classes.trace Γ c ⊆ frontier (imageDomain Γ C))
    (hRep : (primitiveLoop Γ (Classes.representative Γ c)).UnorientedFreelyHomotopic (closedPieceLoopInOrbit f)) :
    Nonempty (CutTerminalPlacement D (fun _ : Fin 1 => f) (finiteCutTrace Δ hf F hs hd z hz c)) := by
  classical
  let fixed : Empty → ClosedLoop (OrbitSurface Γ) := Empty.elim
  obtain ⟨A,q,γ,w,hProj,hq,_,hDeck,hA,hWDeck,hw,_,_,hFinal,⟨hγ,hRange⟩,_⟩ :=
    exists_actual_smooth_interior_geodesic_placement Δ F z hz f hSimple hSmooth hInside hPositive
      c hc hRep fixed (fun i => i.elim) (fun i => i.elim) (fun i => i.elim) (fun i => i.elim) (fun i => i.elim)
  let P := conjugator γ hγ
  obtain ⟨tr,terminal,hDeckPoint,hInitial,hModel,hTerminal⟩ :=
    exists_actual_axial_terminal_data_of_original_lifts (γ : SL(2, ℝ)) hγ q hq hDeck
      (fun _ => w) (fun _ => hw) (fun _ => hWDeck) (fun _ => 0) tendsto_const_nhds
      (fun _ => hRange.subset)
  let wall : Set X := finiteCutTrace Δ hf F hs hd z hz c
  let S : Finset (Classes.Primitive Γ) := {c}
  let region (_ : Unit) (_ : ℕ) := Classes.trace Γ c
  let shift (_ : ℕ) (_ : Unit) : CompactCutIsotopy Γ C := CompactCutIsotopy.identity
  have hWall : (Subtype.val ⁻¹' Classes.trace Γ c : Set X) = wall := by
    have he : (Subtype.val '' wall : Set (OrbitSurface Γ)) = Classes.trace Γ c :=
      finiteCutTrace_values Δ hf F hs hd z hz c
    rw [← he]
    exact Set.preimage_image_eq wall Subtype.val_injective
  have hSelected : (⋃ c' ∈ S, finiteCutTrace Δ hf F hs hd z hz c') = wall := by simp [S,wall]
  have hPer : Periodic (π ∘ w) 1 := by
    intro t
    change π (w (t+1)) = π (w t)
    rw [hWDeck,OrbitSurface.projection_smul]
  have hClosed : IsClosed (Classes.trace Γ c) := by
    rw [← hFinal,← hPer.image_Icc zero_lt_one 0,zero_add]
    exact (isCompact_Icc.image ((OrbitSurface.continuous_projection Γ).comp
      (UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr hw.continuous))).isClosed
  have hLimit : (⋃ j, ⋂ k, Subtype.val ⁻¹' region j k : Set X) =
      (⋃ c' ∈ S, finiteCutTrace Δ hf F hs hd z hz c') ∪ ∅ := by
    rw [hSelected]
    calc
      _ = wall := by simpa only [region,iUnion_const,iInter_const] using hWall
      _ = wall ∪ (∅ : Set X) := (union_empty wall).symm
  change Nonempty (CutTerminalPlacement D (fun _ : Fin 1 => f) wall)
  rw [← hSelected]
  refine ⟨finiteCut_terminalPlacement_of_selected_walls Δ hf F hs hd z hz D (fun _ : Fin 1 => f)
    S ∅ ∅ Set.finite_empty (empty_subset _) (by simpa only [S,Finset.mem_singleton,forall_eq] using hc)
    (by simpa only [iUnion_const] using hFront) A shift region (fun _ => ()) (fun _ _ => hClosed)
    (fun _ _ _ _ => Subset.rfl) (fun _ _ _ _ _ hn => False.elim (hn (Subsingleton.elim _ _)))
    (fun _ _ _ _ _ => rfl) hLimit isClosed_empty (fun _ => tr) (fun _ => P) (fun _ => γ)
    (fun _ => hDeckPoint) ?_ (fun k _ => terminal k) (fun k _ => hModel k) ?_ ?_ ?_⟩
  · intro _ t
    rw [hInitial]
    exact hProj t
  · intro _ t
    rw [hInitial,hTerminal]
    exact (hA t.val).symm
  · intro k i t
    rw [hTerminal,hTerminal]
    exact (show CompactCutIsotopy Γ C from CompactCutIsotopy.identity).coverLift_eq_self_of_projected_fixed
      (w t.val) (fun _ => rfl) 1
  · intro k i t
    rw [hTerminal]
    change π (w t.val) ∈ Classes.trace Γ c
    exact hFinal ▸ mem_range_self t.val

end WP.Spectral.RelativeGeodesic
