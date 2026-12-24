import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualAxialTerminalPlacement
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualCanonicalCuffBand
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicGlobalPerimeter

/-! Select the original physical bands for the complete axial portion
of the original terminal placement problem. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
open Function Metric Set Topology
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
/-- The mutually disjoint primitive traces of the original axial interfaces
admit the simultaneous original terminal placement. Interior and cuff
classes can both occur and can each have repeated original contours. -/
theorem finiteCut_terminalPlacement_of_original_axial_classes
    {n m : ℕ} (nClass : Fin m → ℕ) (hn : ∀ j, 0 < nClass j)
    (idx : Fin n ≃ (Σ j : Fin m, Fin (nClass j)))
    (D : Set X) (f : Fin n → ClosedLoop X) (hFront : frontier D = ⋃ i, (f i).trace)
    (hSimple : ∀ i, (f i).Simple) (hSmooth : ∀ i, smoothClosedLoop Γ C (f i))
    (hInside : ∀ i, (f i).trace ⊆ relativeInterior Γ C)
    (hDis : Pairwise (fun i j => Disjoint (f i).trace (f j).trace))
    (c : Fin m → Classes.Primitive Γ) (hc : Injective c)
    (hRep : ∀ j i, (primitiveLoop Γ (Classes.representative Γ (c j))).UnorientedFreelyHomotopic
      (closedPieceLoopInOrbit (f (idx.symm ⟨j,i⟩))))
    (S : Finset (Classes.Primitive Γ))
    (hS : ∀ a, a ∈ S ↔ (∃ j, c j = a) ∧ ¬ Classes.trace Γ a ⊆ frontier (imageDomain Γ C)) :
    Nonempty (CutTerminalPlacement D f (⋃ a ∈ S, finiteCutTrace Δ hf F hs hd z hz a)) := by
  classical
  let raw (j : Fin m) := Classes.representative Γ (c j)
  let γ (j : Fin m) := (deckEquiv Γ).symm (raw j).deck
  have hRaw (j : Fin m) : (raw j).deck = deckEquiv Γ (γ j) :=
    ((deckEquiv Γ).apply_symm_apply (raw j).deck).symm
  let hγ (j : Fin m) := representedAxis_hyperbolic Γ (raw j) (γ j) (hRaw j)
  let P (j : Fin m) := conjugator (γ j) (hγ j)
  let width (j : Fin m) := Real.arsinh (1 / Real.sinh (translationLength (γ j : SL(2, ℝ)) / 2))
  let T (j : Fin m) := Classes.trace Γ (c j)
  have hAxis (j : Fin m) : π '' range (hyperbolicAxis (γ j) (hγ j)) = T j :=
    congrArg (fun A : Set ℍ => π '' A) (representedAxis_range_eq Γ (raw j) (γ j) (hγ j) (hRaw j)).symm
  have hCompact (j : Fin m) : IsCompact (T j) := by
    let ell := translationLength (γ j : SL(2, ℝ))
    let q (t : ℝ) := π (hyperbolicAxis (γ j) (hγ j) t)
    have hPer : Periodic q ell := by
      intro t
      change π (hyperbolicAxis (γ j) (hγ j) (t+ell)) = π (hyperbolicAxis (γ j) (hγ j) t)
      rw [← hyperbolicAxis_translates (γ j) (hγ j)]
      exact OrbitSurface.projection_smul Γ (γ j) _
    rw [← hAxis j,← range_comp]
    change IsCompact (range q)
    rw [← hPer.image_Icc (translationLength_pos (γ j) (hγ j)) 0]
    exact isCompact_Icc.image ((OrbitSurface.continuous_projection Γ).comp
      (isometry_hyperbolicAxis (γ j) (hγ j)).continuous)
  have hOrbitSimple (i : Fin n) : (closedPieceLoopInOrbit (f i)).Simple :=
    fun _ ha _ hb h => hSimple i ha hb (Subtype.ext h)
  have hOrbitDis : Pairwise (fun i j => Disjoint (closedPieceLoopInOrbit (f i)).trace
      (closedPieceLoopInOrbit (f j)).trace) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨s,rfl⟩ ⟨t,ht⟩
    exact disjoint_left.mp (hDis hij) (mem_range_self s) ⟨t,Subtype.ext ht⟩
  have hTraceDis : Pairwise (Disjoint on T) := by
    intro j l hjl
    let i : Fin (nClass j) := ⟨0,hn j⟩
    let k : Fin (nClass l) := ⟨0,hn l⟩
    have he : idx.symm ⟨j,i⟩ ≠ idx.symm ⟨l,k⟩ := by
      intro h
      exact hjl (congrArg Sigma.fst (idx.symm.injective h))
    exact primitiveClass_traces_disjoint_of_ne Γ (c j) (c l) (hc.ne hjl) _ _
      (hOrbitSimple _) (hOrbitSimple _) (hRep j i) (hRep l k) (hOrbitDis he)
  obtain ⟨sep,hSep,hSepDis⟩ := exists_pairwise_disjoint_chart_thickenings T hCompact hTraceDis
  have hW (j : Fin m) : 0 < width j := Real.arsinh_pos_iff.mpr
    (one_div_pos.mpr (Real.sinh_pos_iff.mpr (half_pos (translationLength_pos (γ j) (hγ j)))))
  have hSide (j : Fin m) : ∃ ε, 0 < ε ∧ ε ≤ width j ∧
      ((∀ r ∈ Ioo 0 ε, ∀ s : ℝ, π (P j • fermiPoint r s) ∈ interior (imageDomain Γ C)) ∨
        ∀ r ∈ Ioo (-ε) 0, ∀ s : ℝ, π (P j • fermiPoint r s) ∈ interior (imageDomain Γ C)) := by
    by_cases hCuff : T j ⊆ frontier (imageDomain Γ C)
    · obtain ⟨ε,hε,hWidth,h⟩ := exists_actual_cuff_representative_inward_fermi_band Δ F hs hd z hz
        (c j) hCuff ∅ isCompact_empty (empty_subset _)
      exact ⟨ε,hε,hWidth,h.elim (fun h => Or.inl (fun r hr s => (h r hr s).1))
        (fun h => Or.inr (fun r hr s => (h r hr s).1))⟩
    · have hAxisIn := interiorCutPrimitive_axis_subset Δ F z hz ⟨c j,hCuff⟩
      have hT : T j ⊆ interior (imageDomain Γ C) := by
        rw [← componentOrbitImage_eq_domain_interior Δ F z hz]
        exact image_mono hAxisIn
      have hZero (s : ℝ) : π (P j • fermiPoint 0 s) ∈ interior (imageDomain Γ C) := by
        have h : fermiPoint 0 s = axis s := by
          apply UpperHalfPlane.ext
          apply Complex.ext <;> simp [fermiPoint,axis]
        have he : P j • fermiPoint 0 s = hyperbolicAxis (γ j) (hγ j) s := by rw [h]; rfl
        rw [he]
        exact hT (hAxis j ▸ mem_image_of_mem π (mem_range_self s))
      obtain ⟨a,b,_,hb,h0,hBand⟩ := exists_actual_open_protected_fermi_band Γ (γ j) (hγ j)
        0 (width j) (by simpa only [abs_zero] using hW j) _ isOpen_interior hZero
      exact ⟨b,h0.2,hb.le,Or.inl fun r hr s => hBand r ⟨h0.1.trans hr.1,hr.2⟩ s⟩
  choose ε hε hεWidth hSide using hSide
  let ρ (j : Fin m) := min (ε j / 2) (sep j / 2)
  have hρPos (j : Fin m) : 0 < ρ j := lt_min (half_pos (hε j)) (half_pos (hSep j))
  have hρε (j : Fin m) : ρ j < ε j :=
    (min_le_left _ _).trans_lt (half_lt_self (hε j))
  have hρWidth (j : Fin m) : ρ j ≤ width j := (hρε j).le.trans (hεWidth j)
  have hOuterDis : Pairwise (fun j l => Disjoint (cthickening (ρ j) (T j)) (cthickening (ρ l) (T l))) := by
    refine fun j l hjl => (hSepDis hjl).mono ?_ ?_
    · exact cthickening_subset_thickening' (hSep j) ((min_le_right _ _).trans_lt (half_lt_self (hSep j))) _
    · exact cthickening_subset_thickening' (hSep l) ((min_le_right _ _).trans_lt (half_lt_self (hSep l))) _
  have hBand (j : Fin m) : ∃ lo hi R₀ : ℝ, -(ρ j) < lo ∧ hi < ρ j ∧ R₀ ∈ Ioo lo hi ∧
      ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ r ∈ Ioo lo hi, ∀ s : ℝ,
        π (P j • fermiPoint (a*r) s) ∈ interior (imageDomain Γ C) := by
    have hHalf : ρ j / 2 < ε j := (half_lt_self (hρPos j)).trans (hρε j)
    rcases hSide j with h | h
    · refine ⟨0,ρ j/2,ρ j/4,neg_lt_zero.mpr (hρPos j),half_lt_self (hρPos j),
        ⟨by linarith only [hρPos j],by linarith only [hρPos j]⟩,?_⟩
      intro a ha ha' r hr s
      exact h (a*r) ⟨mul_pos ha hr.1,
        (mul_le_of_le_one_left hr.1.le ha').trans_lt (hr.2.trans hHalf)⟩ s
    · refine ⟨-(ρ j/2),0,-(ρ j/4),by linarith only [hρPos j],hρPos j,
        ⟨by linarith only [hρPos j],by linarith only [hρPos j]⟩,?_⟩
      intro a ha ha' r hr s
      have hLower : -ε j < r := (neg_lt_neg hHalf).trans hr.1
      have he : r ≤ a*r := by simpa only [one_mul] using mul_le_mul_of_nonpos_right ha' hr.2.le
      exact h (a*r) ⟨hLower.trans_le he,mul_neg_of_pos_of_neg ha hr.2⟩ s
  choose lo hi R₀ hLo hHi hR₀ hScaled using hBand
  exact finiteCut_terminalPlacement_of_original_axial_bands Δ hf F hs hd z hz nClass hn idx D f hFront
    hSimple hSmooth hInside hDis c hc hRep S hS ρ lo hi R₀ hρPos hLo hHi hR₀ hρWidth hOuterDis hScaled

end WP.Spectral.RelativeGeodesic
