import Papers.WP.Proof.Geometry.ActualFiniteCutCuspTails
import Papers.WP.Proof.Local.ConformalWitness.AnnulusTail.ActualPeripheral
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicCutExteriorPaths

/-! The original non-null, non-positive contour has a genuine high
horocyclic reference and an annulus contained in the same cut. -/

noncomputable section
set_option autoImplicit false

open Set Topology
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge FreeLoops
open WP.Geometry.HyperbolicModel.Axial.AxisClassification WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicMargulis
open WP.External.ShortLoopStraighteningGeometry WP.Topology.SimpleLoopPrimitive
open WP.V5.Local.ConformalWitness.ParabolicLoops WP.V5.Local.ConformalWitness.CuspEscape

namespace WP.Spectral.RelativeGeodesic

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "π" => OrbitSurface.projection Γ

/-- Choose a true horocycle beyond the original compact contour family.
The original simple peripheral contour and this horocycle bound an
embedded annulus entirely within the original cut interior. -/
theorem exists_actual_cut_parabolic_reference_annulus
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (hfInside : f.trace ⊆ interior (imageDomain Γ C))
    (hNonNull : basedClass f ≠ 1) (hNonPositive : ¬ f.PositiveHomotopyLength)
    (K : Set (OrbitSurface Γ)) (hK : IsCompact K) (hfK : f.trace ⊆ K) :
    ∃ (γ : Γ) (P : SL(2, ℝ)) (q : ℝ) (_hq : q ≠ 0)
      (_hForm : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q)
      (hAct : ∀ x : ℍ, (γ : SL(2, ℝ)) • (P • x) = P • (unipotent q • x))
      (H : ℝ) (_hHigh : cuspCutHeight q (finiteCutCuspDepth Δ F z hz / 2) < H),
      γ ∈ primitiveParabolics Γ ∧
      let g := horizontalLoop Γ γ P q hAct (Real.exp H) (Real.exp_pos _)
      g.Simple ∧ Disjoint K g.trace ∧ g.trace ⊆ interior (imageDomain Γ C) ∧
      ∃ A : AnnulusBetween f g, range A.map ⊆ interior (imageDomain Γ C) := by
  obtain ⟨L, γ, hL, hEnd⟩ := FreeLoops.exists_deck_lift Γ f
  have hγ := WP.V5.Local.ConformalWitness.EssentialLoops.sl_lift_endpoint_ne_one Γ
    f hNonNull L hL γ hEnd
  have hPar : |Matrix.trace (γ : SL(2, ℝ)).val| = 2 := by
    rcases eq_or_lt_of_le (FreeLoops.abs_trace_ge_two Γ γ) with h | h
    · exact h.symm
    · exact (hNonPositive (positiveHomotopyLength_of_hyperbolic_lift Γ f L hL γ hEnd h)).elim
  obtain ⟨hPrim, P, q, hq, hForm, hAct, hHom⟩ :=
    simple_parabolic_horizontal_representatives Γ f hf L hL γ hEnd hγ hPar
  have hPrimitive : γ ∈ primitiveParabolics Γ := ⟨hγ, hPar, hPrim⟩
  let d := finiteCutCuspDepth Δ F z hz
  let ε := d / 2
  have hd : 0 < d := finiteCutCuspDepth_pos Δ F z hz
  have hε : 0 < ε := by positivity
  have hεQuarter : ε < 1 / 4 := by
    dsimp [ε, d]
    linarith [finiteCutCuspDepth_lt_quarter Δ F z hz, finiteCutCuspDepth_pos Δ F z hz]
  let T := actualClosedTail Γ γ P q hForm ε
  have hT := actualClosedTail_isClosedEmbedding Γ γ hPrimitive P q hForm hq ε hε hεQuarter
  have hTInside : range T ⊆ interior (imageDomain Γ C) := by
    change range (actualClosedTail Γ γ P q hForm ε) ⊆ _
    rw [range_actualClosedTail Γ γ P q hForm hq ε hε]
    change closure (π '' displacementRegion γ ε) ⊆ _
    rw [closure_cuspRegion Γ γ P q hForm hq ε hε]
    rintro _ ⟨x, hx, rfl⟩
    change x ∈ π ⁻¹' interior (imageDomain Γ C)
    rw [preimage_interior Γ C (pieceDomain_invariant Δ F z), pieceDomain_interior_eq_component Δ F z hz]
    apply (finiteCutCuspRegion_inside Δ F z hz γ hγ hPar).2
    change dist x ((γ : SL(2, ℝ)) • x) < 2 * d
    change dist x ((γ : SL(2, ℝ)) • x) ≤ 2 * ε at hx
    dsimp only [ε] at hx
    linarith only [hx, hd]
  obtain ⟨H, hHigh, hEscape⟩ := closed_strip_escapes_compact (cuspCutHeight q ε) T hT K hK
  let g := horizontalLoop Γ γ P q hAct (Real.exp H) (Real.exp_pos _)
  let atH (s : LoopCircle) : AddCircle q × Ici (cuspCutHeight q ε) :=
    (signedCircle q hq s, ⟨H, hHigh.le⟩)
  have hGraph (s : LoopCircle) : g.circleMap s = T (atH s) :=
    horizontalLoop_tail_height_graph Γ γ P q hq hForm hAct ε H hHigh.le s
  have hgSimple : g.Simple := WP.V5.Local.ConformalWitness.LoopSeparation.simple_of_circleMap_injective _
    (fun s t h => (signedCircle q hq).injective
      (congrArg Prod.fst (hT.injective ((hGraph s).symm.trans (h.trans (hGraph t))))))
  have hgDisj : Disjoint K g.trace := by
    apply disjoint_left.mpr
    intro x hx
    rintro ⟨t, rfl⟩
    have hMap := hGraph (Quot.mk loopCircleEndpoint t)
    change g.map t = T (atH (Quot.mk loopCircleEndpoint t)) at hMap
    exact hEscape (atH (Quot.mk loopCircleEndpoint t)) le_rfl (hMap ▸ hx)
  have hgInside : g.trace ⊆ interior (imageDomain Γ C) := by
    rintro _ ⟨t, rfl⟩
    have hMap := hGraph (Quot.mk loopCircleEndpoint t)
    change g.map t = T (atH (Quot.mk loopCircleEndpoint t)) at hMap
    rw [hMap]
    exact hTInside (mem_range_self _)
  have hA := exists_annulus_between_disjoint_contours_in_cut_interior Δ F z hz f g hf hgSimple
    hfInside hgInside hNonNull (Or.inl (hHom _ (Real.exp_pos H))) (hgDisj.mono_left hfK)
  exact ⟨γ, P, q, hq, hForm, hAct, H, hHigh, hPrimitive, hgSimple, hgDisj, hgInside, hA⟩

end WP.Spectral.RelativeGeodesic
