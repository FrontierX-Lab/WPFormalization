import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualCanonicalCuffBand
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualAxialClassTerminalBlock

/-! A whole original primitive cuff class gives terminal placement on
the same finite cut, with its limiting trace among the cuff remnants. -/

noncomputable section
set_option autoImplicit false
open Function Set Topology
open scoped MatrixGroups UpperHalfPlane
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
/-- Every nonempty original family of a single actual primitive cuff
class has exact terminal placement with an empty selected wall carrier.
The old interfaces retain their parameters while shrinking to the cuff. -/
theorem finiteCut_terminalPlacement_of_smooth_cuff_primitive_class
    {n : ℕ} (hn : 0 < n) (D : Set X) (f : Fin n → ClosedLoop X)
    (hFront : frontier D = ⋃ i, (f i).trace)
    (hSimple : ∀ i, (f i).Simple) (hSmooth : ∀ i, smoothClosedLoop Γ C (f i))
    (hInside : ∀ i, (f i).trace ⊆ relativeInterior Γ C)
    (hDis : Pairwise (fun i j => Disjoint (f i).trace (f j).trace))
    (c : Classes.Primitive Γ) (hc : Classes.trace Γ c ⊆ frontier (imageDomain Γ C))
    (hRep : ∀ i, (primitiveLoop Γ (Classes.representative Γ c)).UnorientedFreelyHomotopic (closedPieceLoopInOrbit (f i))) :
    Nonempty (CutTerminalPlacement D f (∅ : Set X)) := by
  classical
  obtain ⟨ε,hε,hεWidth,hHalf⟩ := exists_actual_cuff_representative_inward_fermi_band Δ F hs hd z hz c hc
    ∅ isCompact_empty (empty_subset _)
  have hεHalf : -ε < -(ε/2) := by linarith only [hε]
  let fixed : Empty → ClosedLoop (OrbitSurface Γ) := Empty.elim
  have hBlock : Nonempty (AxialClassTerminalBlock f c) := by
    rcases hHalf with hHalf | hHalf
    · obtain ⟨B,_⟩ :=
        exists_actual_axial_class_terminal_block Δ F z hz hn f hSimple hSmooth hInside hDis c hRep
          fixed (fun i => i.elim) (fun i => i.elim) (fun i => i.elim) (fun i => i.elim) (fun i => i.elim)
          (fun i => i.elim) ε 0 (ε/2) (ε/4) hε (neg_lt_zero.mpr hε) (by linarith only [hε])
          ⟨by linarith only [hε],by linarith only [hε]⟩ hεWidth (fun i => i.elim)
          (by
            intro r hr s
            refine ⟨(hHalf r ⟨hr.1,hr.2.trans (by linarith only [hε])⟩ s).1,?_⟩
            intro hm
            obtain ⟨i,_⟩ := mem_iUnion.mp hm
            exact i.elim)
          (by
            intro a ha ha' r hr s
            exact (hHalf (a*r) ⟨mul_pos ha hr.1,
              (mul_le_of_le_one_left hr.1.le ha').trans_lt (hr.2.trans (by linarith only [hε]))⟩ s).1)
      exact ⟨B⟩
    · obtain ⟨B,_⟩ :=
        exists_actual_axial_class_terminal_block Δ F z hz hn f hSimple hSmooth hInside hDis c hRep
          fixed (fun i => i.elim) (fun i => i.elim) (fun i => i.elim) (fun i => i.elim) (fun i => i.elim)
          (fun i => i.elim) ε (-(ε/2)) 0 (-(ε/4)) hε (by linarith only [hε]) hε
          ⟨by linarith only [hε],by linarith only [hε]⟩ hεWidth (fun i => i.elim)
          (by
            intro r hr s
            refine ⟨(hHalf r ⟨hεHalf.trans hr.1,hr.2⟩ s).1,?_⟩
            intro hm
            obtain ⟨i,_⟩ := mem_iUnion.mp hm
            exact i.elim)
          (by
            intro a ha ha' r hr s
            have he : r ≤ a*r := by simpa only [one_mul] using
              (mul_le_mul_of_nonpos_right ha' hr.2.le)
            have hLo : -ε < r := hεHalf.trans hr.1
            exact (hHalf (a*r) ⟨hLo.trans_le he,mul_neg_of_pos_of_neg ha hr.2⟩ s).1)
      exact ⟨B⟩
  obtain ⟨B⟩ := hBlock
  let ignored : Set X := Subtype.val ⁻¹' Classes.trace Γ c
  let region (_ : Unit) (k : ℕ) := B.region k
  let localMotion (k : ℕ) (_ : Unit) := B.localMotion k
  let S : Finset (Classes.Primitive Γ) := ∅
  have hSelected : (⋃ c' ∈ S, finiteCutTrace Δ hf F hs hd z hz c') = (∅ : Set X) := by
    simp [S]
    rfl
  have hLim : (⋃ j, ⋂ k, Subtype.val ⁻¹' region j k : Set X) =
      (⋃ c' ∈ S, finiteCutTrace Δ hf F hs hd z hz c') ∪ ignored := by
    rw [hSelected]
    calc
      _ = ignored := by
        change (⋃ _ : Unit, (⋂ k, Subtype.val ⁻¹' B.region k : Set X)) = _
        rw [iUnion_const,← preimage_iInter,B.region_limit]
      _ = (∅ : Set X) ∪ ignored := (empty_union _).symm
  have hIgnored : ignored ⊆ boundary Γ C ∪ ∅ := fun _ hx => Or.inl (hc hx)
  have hIgnoredClosed : IsClosed ignored := by
    change IsClosed (Subtype.val ⁻¹' Classes.trace Γ c : Set X)
    rw [← B.region_limit]
    exact (isClosed_iInter B.region_closed).preimage continuous_subtype_val
  rw [← hSelected]
  exact ⟨finiteCut_terminalPlacement_of_selected_walls Δ hf F hs hd z hz D f
    S ignored ∅ Set.finite_empty hIgnored (by simp [S]) hFront B.initialMotion localMotion region
    (fun _ => ()) (fun _ => B.region_closed) (fun _ => B.region_antitone)
    (fun _ _ _ _ _ hn => False.elim (hn (Subsingleton.elim _ _)))
    (fun k _ => B.local_fixed k) hLim hIgnoredClosed B.trace B.frame B.deck
    B.deck_point B.initial_projection B.terminal B.terminal_model B.initial_endpoint B.local_endpoint B.terminal_mem⟩

end WP.Spectral.RelativeGeodesic
