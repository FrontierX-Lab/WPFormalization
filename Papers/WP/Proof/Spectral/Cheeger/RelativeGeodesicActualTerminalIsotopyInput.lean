import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualOriginalEssentialMotion
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualMixedNullTerminalPlacement

/-! The original terminal isotopy input on every actual finite cut.
All axial, peripheral and contractible contours use the same original
cut, ambient motion, and covering lift. -/

noncomputable section
set_option autoImplicit false
open Function Set Topology
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FreeLoops
open WP.External.ShortLoopStraighteningGeometry WP.Topology.SimpleLoopPrimitive

namespace WP.Spectral.RelativeGeodesic

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "X" => Space Γ C

/-- The original finite cut supports simultaneous regular terminal
placement of every finite family of original smooth simple contours. -/
theorem finiteCut_terminalIsotopyInput_actual :
    CutTerminalIsotopyInput Δ hf F hs hd z hz := by
  classical
  intro n D f _ _ hCurves hDis hFront rep hRep S hMem _ _
  let I := {i // basedClass (closedPieceLoopInOrbit (f i)) ≠ 1}
  let g (i : I) := f i.val
  let J := {j : I // (closedPieceLoopInOrbit (g j)).PositiveHomotopyLength}
  let toOrig (i : J) : {i // (closedPieceLoopInOrbit (f i)).PositiveHomotopyLength} :=
    ⟨i.val.val, i.property⟩
  let r (i : J) := rep (toOrig i)
  have hAxNonNull (i : Fin n) (hi : (closedPieceLoopInOrbit (f i)).PositiveHomotopyLength) :
      basedClass (closedPieceLoopInOrbit (f i)) ≠ 1 := by
    let f₀ := closedPieceLoopInOrbit (f i)
    obtain ⟨L,γ,hL,hEnd,hHyper⟩ := exists_hyperbolic_deck_lift_of_positiveHomotopyLength Γ f₀ hi
    have hNe : γ ≠ 1 := by
      intro he
      rw [he] at hHyper
      norm_num [Matrix.trace_fin_two] at hHyper
    exact WP.V5.Local.ConformalWitness.AnnulusTail.nonidentity_endpoint_basedClass_ne_one
      Γ f₀ L hL γ hEnd hNe
  have hNewMem (a : Classes.Primitive Γ) :
      a ∈ S ↔ (∃ i, r i = a) ∧ ¬ Classes.trace Γ a ⊆ frontier (imageDomain Γ C) := by
    rw [hMem]
    refine and_congr_left (fun _ => ?_)
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨⟨⟨i.val,hAxNonNull i.val i.property⟩,i.property⟩,hi⟩
    · rintro ⟨i,hi⟩
      exact ⟨toOrig i,hi⟩
  have hgDis : Pairwise (fun i j => Disjoint (g i).trace (g j).trace) :=
    fun _ _ he => hDis (fun h => he (Subtype.ext h))
  obtain ⟨ignored,hIgnored,hIgnoredClosed,⟨E⟩⟩ :=
    exists_actual_terminal_motion_of_original_nonnull_contours Δ hf F hs hd z hz g
      (fun i => hCurves i.val) hgDis (fun i => i.property) r (fun i => hRep (toOrig i)) S hNewMem
  exact finiteCut_terminalPlacement_of_original_essential_terminal_motion Δ hf F hs hd z hz
    D f hCurves hDis hFront S (fun a ha => ((hMem a).mp ha).2)
    ignored hIgnored hIgnoredClosed E.motion E.support E.support_antitone E.support_closed
    E.support_limit E.inverse_stable E.trace E.frame E.deck E.terminal
    E.deck_point E.initial_projection E.terminal_model E.endpoint E.terminal_mem

end WP.Spectral.RelativeGeodesic
