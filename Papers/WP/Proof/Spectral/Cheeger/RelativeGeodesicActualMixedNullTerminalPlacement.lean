import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualTransportedNullFamily
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicTransportedNullTerminalAssembly

/-! The original homotopically trivial interfaces are included in the
physical terminal placement of the entire original multicurve. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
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
local notation "π" => OrbitSurface.projection Γ
local notation "wall" => finiteCutTrace Δ hf F hs hd z hz

include hf hs hd hz in
/-- Given the actual terminal motion and lifted endpoint models of every
non-null contour, contract the original null loops in the moving cut
and obtain the full original terminal placement. -/
theorem finiteCut_terminalPlacement_of_original_essential_terminal_motion
    {n : ℕ} (D : Set X) (f : Fin n → ClosedLoop X)
    (hCurves : ∀ i, (f i).Simple ∧ smoothClosedLoop Γ C (f i) ∧
      (f i).trace ⊆ relativeInterior Γ C)
    (hDisj : Pairwise (fun i j => Disjoint (f i).trace (f j).trace))
    (hFront : frontier D = ⋃ i, (f i).trace)
    (S : Finset (Classes.Primitive Γ))
    (hInterior : ∀ c ∈ S, ¬ Classes.trace Γ c ⊆ frontier (imageDomain Γ C))
    (ignored : Set X) (hIgnored : ignored ⊆ boundary Γ C) (hIgnoredClosed : IsClosed ignored)
    (E : ℕ → CompactCutIsotopy Γ C) (R : ℕ → Set X)
    (hAnti : Antitone R) (hClosed : ∀ k, IsClosed (R k))
    (hLimit : (⋂ k, R k) = (⋃ c ∈ S, wall c) ∪ ignored)
    (hStable : ∀ n k, n ≤ k → ∀ x ∉ R n, ((E k).restrict 1).symm x = ((E n).restrict 1).symm x) :
    let I := {i // basedClass (closedPieceLoopInOrbit (f i)) ≠ 1}
    ∀ (traceE : I → StraighteningTrace) (frameE : I → SL(2, ℝ)) (deckE : I → Γ)
      (terminalE : ℕ → I → LiftedCurve),
      (∀ i r s, (deckE i : SL(2, ℝ)) • (frameE i • (traceE i).coordinatePoint r s) =
        frameE i • (traceE i).coordinatePoint r (s+(traceE i).initialCurve.displacement)) →
      (∀ i (t : unitInterval), π (frameE i • (traceE i).initialPoint t.val) = ((f i.val).map t).val) →
      (∀ k i, (traceE i).IsTerminalCurve k (terminalE k i)) →
      (∀ k i (t : unitInterval), (E k).coverLift (1,frameE i • (traceE i).initialPoint t.val) =
        frameE i • (traceE i).curvePoint (terminalE k i) t.val) →
      (∀ k i (t : unitInterval), ∃ x ∈ R k,
        x.val = π (frameE i • (traceE i).curvePoint (terminalE k i) t.val)) →
      Nonempty (CutTerminalPlacement D f (⋃ c ∈ S, wall c)) := by
  classical
  dsimp only
  intro traceE frameE deckE terminalE hDeckE hProjE hModelE hEndE hInE
  let null (i : Fin n) : Prop := basedClass (closedPieceLoopInOrbit (f i)) = 1
  obtain ⟨base,N,disks,traceN,terminalN,hDClosed,hDAnti,hDFinite,hDStable,hFixed,hDeckN,
    hProjN,hModelN,hEndN,hInN⟩ := exists_actual_transported_null_family Δ F z hz f hCurves hDisj E
  let trace (i : Fin n) := if h : null i then traceN ⟨i,h⟩ else traceE ⟨i,h⟩
  let frame (i : Fin n) := if h : null i then (1 : SL(2, ℝ)) else frameE ⟨i,h⟩
  let deck (i : Fin n) := if h : null i then (1 : Γ) else deckE ⟨i,h⟩
  let terminal (k : ℕ) (i : Fin n) := if h : null i then terminalN k ⟨i,h⟩ else terminalE k ⟨i,h⟩
  let motion (k : ℕ) := (base.followedBy (N k)).followedBy (E k)
  have hDeck (i : Fin n) (r s : ℝ) : (deck i : SL(2, ℝ)) • (frame i • (trace i).coordinatePoint r s) =
      frame i • (trace i).coordinatePoint r (s+(trace i).initialCurve.displacement) := by
    by_cases h : null i
    · simpa only [deck,frame,trace,dite_eq_left h,Subgroup.coe_one,one_smul] using hDeckN ⟨i,h⟩ r s
    · simpa only [deck,frame,trace,dite_eq_right h] using hDeckE ⟨i,h⟩ r s
  have hProj (i : Fin n) (t : unitInterval) :
      π (frame i • (trace i).initialPoint t.val) = ((f i).map t).val := by
    by_cases h : null i
    · simpa only [frame,trace,dite_eq_left h,one_smul] using hProjN ⟨i,h⟩ t
    · simpa only [frame,trace,dite_eq_right h] using hProjE ⟨i,h⟩ t
  have hModel (k : ℕ) (i : Fin n) : (trace i).IsTerminalCurve k (terminal k i) := by
    by_cases h : null i
    · simpa only [trace,terminal,dite_eq_left h] using hModelN k ⟨i,h⟩
    · simpa only [trace,terminal,dite_eq_right h] using hModelE k ⟨i,h⟩
  have hEnd (k : ℕ) (i : Fin n) (t : unitInterval) :
      (motion k).coverLift (1,frame i • (trace i).initialPoint t.val) =
        frame i • (trace i).curvePoint (terminal k i) t.val := by
    by_cases h : null i
    · simpa only [motion,frame,trace,terminal,dite_eq_left h,one_smul] using hEndN k ⟨i,h⟩ t
    · have he : (base.followedBy (N k)).coverLift (1,frame i • (trace i).initialPoint t.val) =
          frame i • (trace i).initialPoint t.val := hFixed i h k t _ (hProj i t)
      dsimp only [motion]
      rw [CompactCutIsotopy.coverLift_followedBy,he]
      simpa only [frame,trace,terminal,dite_eq_right h] using hEndE k ⟨i,h⟩ t
  have hAt (k : ℕ) (i : Fin n) (t : unitInterval) :
      ((motion k).restrict 1 ((f i).map t)).val =
        π (frame i • (trace i).curvePoint (terminal k i) t.val) := by
    have he := (motion k).coverLift_projected 1 (frame i • (trace i).initialPoint t.val)
    rw [hEnd,hProj] at he
    exact he.symm
  have hEnds (k : ℕ) (i : Fin n) :
      (motion k).restrict 1 '' (f i).trace ⊆ R k ∪ (E k).restrict 1 '' disks k := by
    rintro x ⟨_,⟨t,rfl⟩,rfl⟩
    by_cases h : null i
    · obtain ⟨y,hy,he⟩ := hInN k ⟨i,h⟩ t
      refine Or.inr ⟨y,hy,Subtype.ext ?_⟩
      rw [hAt]
      simpa only [frame,trace,terminal,dite_eq_left h,one_smul] using he
    · obtain ⟨y,hy,he⟩ := hInE k ⟨i,h⟩ t
      have hEqual : y = (motion k).restrict 1 ((f i).map t) := by
        apply Subtype.ext
        refine he.trans ?_
        rw [hAt]
        simp only [frame,trace,terminal,dite_eq_right h]
      exact Or.inl (hEqual ▸ hy)
  exact ⟨finiteCut_terminalPlacement_of_transported_null_supports Δ hf F hs hd z hz D f hFront
    S hInterior ignored hIgnored hIgnoredClosed base E N R disks hAnti hDAnti hClosed hDClosed hLimit
    hDFinite hStable hDStable
    (StraighteningAnnulus.of_actual_endpoints f motion trace frame deck hDeck hProj terminal hModel hEnd)
    hEnds⟩

end WP.Spectral.RelativeGeodesic
