import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPantsClosedLiftRetwist
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.CoincidentAxisParameters
import Papers.WP.Proof.Topology.ActualFiniteCutSideCatalogEquivalence

/-! The actual closed pants retwist can be prescribed in the arclength
parameters of fixed named original sides, regardless of the chosen
representative of the same true physical cuff. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.BoundaryRelabelProposal

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet
open PrimitiveAxisBridge FiniteCut ConvexDomain FiniteCut.OriginalBD FiniteCut.PhysicalCuspLabels
open FiniteCut.MarkedCut

variable (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)
  (hf : OrbitSurface.area Δ univ ≠ ⊤)
  (hs : ∀ i ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ i).axis)
    (Ico 0 (Classes.length Δ i)))
  (hd : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (Classes.trace Δ i) (Classes.trace Δ j))

local notation "D" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "B" => borderedGeometry Δ F z hz hf hs hd
local notation "K" => ConnectedComponents (ConvexDomain.boundary D C)

/-- The normalized real arclength along a specific original named lift. -/
def namedPantsPhysicalAxis (i : BoundaryCutLift Δ F z) (t : ℝ) : C :=
  ⟨cutLiftAxis Δ i.val.1.val i.val.2 t,
    (pieceDomain_closed Δ F z).frontier_subset
      (i.property ((mem_axisLift Δ _ _ _).mpr ⟨t,rfl⟩))⟩

omit [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] in
theorem namedPantsPhysicalAxis_isometry (i : BoundaryCutLift Δ F z) :
    Isometry (namedPantsPhysicalAxis Δ F z i) :=
  cutLiftAxis_isometry Δ i.val.1.val i.val.2

/-- A named lift of a physical cuff differs from its normalized lift by
an actual vertex deck map preserving the entire real parameter. -/
theorem named_pants_axis_eq_deck_canonical (i : BoundaryCutLift Δ F z) :
    ∃ a : D, ∀ t, (a : SL(2,ℝ)) •
      (retainedPantsPhysicalAxis Δ F z hz hs hd (boundaryCutLiftComponent Δ F z i) t).val =
      (namedPantsPhysicalAxis Δ F z i t).val := by
  let k := boundaryCutLiftComponent Δ F z i
  let j := boundaryComponentLift Δ F hs hd z hz k
  have hSig := signature_eq_of_component Δ F hs hd z hz j i
    (boundaryComponentLift_spec Δ F hs hd z hz k)
  have hc : j.val.1.val = i.val.1.val := congrArg (fun p : F × Bool => p.1.val) hSig
  have hSide : cutLiftSide Δ z i.val.1.val j.val.2 = cutLiftSide Δ z i.val.1.val i.val.2 := by
    have h := congrArg Prod.snd hSig
    change cutLiftSide Δ z j.val.1.val j.val.2 = _ at h
    rwa [hc] at h
  have hJ := j.property
  rw [hc] at hJ
  let a : D := ⟨(i.val.2 * j.val.2⁻¹ : Δ), Subgroup.mem_map.mpr ⟨_,
    cutLift_same_side_mem_pieceStabilizer Δ F hs hd z hz i.val.1.val i.val.1.property
      j.val.2 i.val.2 hJ i.property hSide,rfl⟩⟩
  refine ⟨a,fun t => ?_⟩
  change ((i.val.2 * j.val.2⁻¹ : Δ) : SL(2,ℝ)) • cutLiftAxis Δ j.val.1.val j.val.2 t =
    cutLiftAxis Δ i.val.1.val i.val.2 t
  rw [hc]
  simp only [cutLiftAxis,Subgroup.smul_def,Subgroup.coe_mul,Subgroup.coe_inv,mul_smul,inv_smul_smul]

/-- Each of the actual named physical sides can be given an independent
real phase in its own unit-speed parameter, even when distinct sides
come from the same downstairs waist. -/
theorem exists_actual_pants_named_axis_retwist
    (hG : (B).genus = 0) (hB : (B).cusps + (B).boundaries = 3)
    {J : Type*} (ι : J → BoundaryCutLift Δ F z)
    (hInj : Injective fun i => boundaryCutLiftComponent Δ F z (ι i))
    (α : J → ℝ → C) (hIso : ∀ i, Isometry (α i))
    (hRange : ∀ i, range (α i) = range (namedPantsPhysicalAxis Δ F z (ι i))) :
    ∃ V : Set C, IsOpen V ∧ V.Nonempty ∧
      ∀ u : J → ℝ, ∃ H : unitInterval → C ≃ₜ C,
        Continuous (fun b : unitInterval × C => H b.1 b.2) ∧
        (∀ x, H 0 x = x) ∧ (∀ b x, x ∈ V → H b x = x) ∧
        (∀ (b : unitInterval) (a : D) (x : C),
          H b ⟨(a : SL(2,ℝ)) • x.val,pieceDomain_invariant Δ F z a _ x.property⟩ =
            ⟨(a : SL(2,ℝ)) • (H b x).val,pieceDomain_invariant Δ F z a _ (H b x).property⟩) ∧
        ∀ (b : unitInterval) (i : J) (t : ℝ), H b (α i t) = α i (t + b.val * u i) := by
  classical
  let label (i : J) := boundaryCutLiftComponent Δ F z (ι i)
  let β (i : J) := namedPantsPhysicalAxis Δ F z (ι i)
  have hPar (i : J) := coincident_axes_transport_translation (β i) (α i)
    (namedPantsPhysicalAxis_isometry Δ F z (ι i)) (hIso i) (hRange i).symm
  choose sign hSign hPar using hPar
  have hSq (i : J) : sign i * sign i = 1 := by rcases hSign i with h | h <;> simp [h]
  obtain ⟨V,hV,hNonempty,hFamily⟩ := exists_actual_pants_closed_lift_retwist Δ F z hz hf hs hd hG hB
  refine ⟨V,hV,hNonempty,fun u => ?_⟩
  let phase : K → ℝ := fun k => if h : ∃ i, label i = k then sign h.choose * u h.choose else 0
  have hPhase (i : J) : phase (label i) = sign i * u i := by
    let h : ∃ j, label j = label i := ⟨i,rfl⟩
    rw [show phase (label i) = sign h.choose * u h.choose by exact dite_eq_left h]
    rw [hInj h.choose_spec]
  obtain ⟨H,hCont,hZero,hFix,hDeck,hNamed⟩ := hFamily phase
  refine ⟨H,hCont,hZero,hFix,hDeck,fun b i t => ?_⟩
  have hβ (s : ℝ) : H b (β i s) = β i (s + b.val * phase (label i)) := by
    obtain ⟨a,ha⟩ := named_pants_axis_eq_deck_canonical Δ F z hz hs hd (ι i)
    let E : C → C := fun y => ⟨(a : SL(2,ℝ)) • y.val,pieceDomain_invariant Δ F z a _ y.property⟩
    let W := retainedPantsPhysicalAxis Δ F z hz hs hd (label i)
    have hE (s : ℝ) : E (W s) = β i s := Subtype.ext (ha s)
    rw [← hE s,← hE (s + b.val * phase (label i))]
    change H b (E (W s)) = E (W (s + b.val * phase (label i)))
    exact (hDeck b a (W s)).trans (congrArg E (hNamed b (label i) s))
  rw [hPar i (H b) _ hβ t,hPhase]
  have he : sign i * (b.val * (sign i * u i)) = b.val * u i := by
    calc
      _ = (sign i * sign i) * (b.val * u i) := by ring
      _ = _ := by rw [hSq,one_mul]
  rw [he]

#print axioms namedPantsPhysicalAxis_isometry
#print axioms named_pants_axis_eq_deck_canonical
#print axioms exists_actual_pants_named_axis_retwist

end WP.V5.BoundaryRelabelProposal
