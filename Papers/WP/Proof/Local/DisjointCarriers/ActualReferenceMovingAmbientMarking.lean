import Papers.WP.Proof.Local.DisjointCarriers.ActualReferenceMovingPieces
import Papers.WP.Proof.Local.DisjointCarriers.ActualMovingReferenceCofiniteMarking
import Papers.WP.Proof.Local.DisjointCarriers.ReferenceNativeMarkedDescriptor
import Papers.WP.Proof.Local.DisjointCarriers.ReferencePantsGraphGerms

/-! The continuous original graph of varying physical pieces has a
positive ambient comparison of the literal based deck groups. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Filter Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Stage1.DisjointCarriers.ReferencePantsGraphFrames

open WP WP.External WP.External.HyperbolicPacking WP.V5.GenuineChildCut
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.CutNielsen WP.V5.Local.CutTree WP.V5.Local.MarkedReference
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicModel.Axial PhysicalCuspLabels WP.Geometry.HyperbolicCusps
open WP.V5.BoundaryRelabelProposal WP.V5.Stage1.CoherentLift WP.V5.Spectral.ActualCuspCountProof
open GraphSeam FiniteCut.GlobalFactory

variable {n r : ℕ} {D : MulticurveCutData n r}
  {Rᵥ : Fin D.components → CofiniteSurfaceGroup}
  {Pᵥ : ∀ c, PeripheralSystem (Rᵥ c).val (D.boundaryCount c)}
  {X : Type*} [TopologicalSpace X] {x : X → PositiveLengths r}
  {ρ : ∀ t c, BorderedWP.MarkedRepresentation (Pᵥ c) (D.boundaryLengths (x t).val c)}
  {τ : X → Fin r → ℝ}
  (F : ∀ t, ReferencePantsGraphFrames D (x t) Pᵥ (ρ t) (τ t))
  (hρ : ∀ c (a : Deck (Rᵥ c).val),
    Continuous fun t => (ρ t c).val.hom a)
  (hF : ∀ e, Continuous fun t => (F t).motion e)
  (σ : Fin r × Fin 2 → ℤ) (hσ : ∀ t e, (F t).sign e.1 e.2 = σ e)
  (q : Fin D.components → C(X, PSL2)) (root : Fin D.components)
  (hPaths : ∀ a b, ∃ w : Word (continuousReferenceLengthAlgebra F hρ hF σ hσ q) a b, w.eval = 1)

local notation "qAt[" t "]" => (fun c => q c t)
local notation "DeckAt[" t "]" => generated ((F t).nativeAlgebra qAt[t])
local notation "E[" s ";" t "]" => referenceLengthGraphBetween F hρ hF σ hσ q root hPaths s t

set_option maxHeartbeats 1100000 in
-- The native lift, actual labelled cut and all chamber readouts are dependent on the parameter.
/-- The original varying length and phase data supply the positive
ambient comparison for all parameters of the exact original graph. -/
theorem exists_actual_prescribed_moving_length_ambient_marking_with_axes
    (stock : ∀ c, ReferencePants (Rᵥ c) (Pᵥ c) (D.genus c))
    (hRoot : q root = 1)
    (hFrame : ∀ t i j, prescribedReferenceCuffDeck D (x t) Pᵥ (ρ t) i j ^ (F t).sign i j =
      physicalAxisTranslation ((F t).frame i j) ((x t).val i))
    (s t : X) :
    ∃ H : ℍ ≃ₜ ℍ, IsotopicToIdentity H ∧
      (∀ (a : DeckAt[s]) y, H (a.val • y) = (E[s;t] a).val • H y) ∧
      ∀ (i : Fin r) (a : ℝ),
        H (q (D.edgeVertex (i,1)) s • conjugateAxis ((F s).frame i 1) a) =
          q (D.edgeVertex (i,1)) t • conjugateAxis ((F t).frame i 1)
            (((x t).val i / (x s).val i) * a + τ t i - ((x t).val i / (x s).val i) * τ s i) := by
  have hP (u : X) := continuous_reference_length_identity_paths F hρ hF σ hσ q hPaths u
  have hR (u : X) : q root u = 1 := congrArg (fun a : C(X, PSL2) => a u) hRoot
  choose Γ cut hDeck _hCore _hArea hSimple hAxis C P hC hP' using fun u =>
    (F u).actual_cofinite_parent_marked_geometry qAt[u] (actual_childCuffAtlas (ρ := ρ u))
      root (hR u) (hP u)
  let l (u : X) := surfaceLift (Γ u).val
  let _ : ∀ u : X, DiscreteTopology (l u).group := fun u => lift_discrete (Deck (Γ u).val) (l u)
  let _ : ∀ u : X, IsCancelSMul (Deck (Γ u).val) ℍ := fun u =>
    native_free_of_torsionFree (Deck (Γ u).val) (Γ u).val.property.2
  let _ : ∀ u : X, IsCancelSMul (l u).group ℍ := fun u => lift_free (Deck (Γ u).val) (l u)
  let κ (u : X) := prescribedNativeTuple (Γ u).val (l u) (cut u)
  let K (u : X) := orderedCut (l u).group (κ u)
  choose hi hs hd using fun u =>
    prescribedNativeTuple_simple_disjoint (Γ u).val (l u) (cut u) (hSimple u)
  have hf (u : X) := actual_reference_native_finite_area (Γ u) (l u)
  choose z hz using fun (u : X) (c : Fin D.components) =>
    componentRegion_nonempty (Γ u).val (cut u) (C u c)
  have hzK (u : X) (c : Fin D.components) : z u c ∈ FiniteCut.cutOpen (l u).group (K u) := by
    rw [prescribedNativeTuple_cutOpen]
    exact (hz u c).1
  choose I hI using fun u => (F u).exists_prescribed_native_marked_descriptor
    qAt[u] (Γ u).val (l u) (cut u) (C u) (hDeck u) (hSimple u) (hP u)
    (fun i => (hAxis u i).2.1) (fun i => (hAxis u i).2.2) (fun i => (hC u i).1) root
    (P u) (hP' u) stock (hi u) (hs u) (hd u) (hf u)
  let Q (u : X) (c : Fin D.components) := Classical.choice
    ((F u).exists_prescribed_placed_native_readout qAt[u] (Γ u).val (l u) (cut u)
      (hDeck u) (fun i => (hAxis u i).2.1) (C u) (fun i => (hC u i).1)
      (fun i => (hC u i).2.2) (hi u) (hs u) (hd u) (hf u)
      (peripheralCuspClassEquiv (Γ u).val (l u) (P u)) c (z u c) (I u) (hz u c) (hzK u c)
      (hI u c (z u c) (hz u c) (hzK u c)))
  have hO (u : X) (c : Fin D.components) :
      cutComponent (l u).group (K u) (z u c) = ((F u).nativeGeometry qAt[u]).interior c :=
    (prescribedNativeTuple_chamber_eq (Γ u).val (l u) (cut u) (C u c) (hz u c)).trans (hC u c).1
  have hClosed (u : X) (c : Fin D.components) := congrArg closure (hO u c)
  have hInterior (u : X) (c : Fin D.components) :
      interior (pieceDomain (l u).group (K u) (z u c)) = ((F u).nativeGeometry qAt[u]).interior c :=
    (pieceDomain_interior_eq_component (l u).group (K u) (z u c) (hzK u c)).trans (hO u c)
  have hSign (s t : X) (i : Fin r) (j : Fin 2) := (hσ s (i,j)).trans (hσ t (i,j)).symm
  obtain ⟨H,G₀,hG₀,hM,p,hp,hGerm⟩ := exists_actual_prescribed_moving_closed_pieces
    F q (fun u => (Γ u).val) l cut hs hd hf P z hzK Q stock hClosed hInterior
     (fun u i => (hAxis u i).1) hFrame hSign hP' root s t
  have hGerms (u : X) : @ReferenceClosedChamberGerms (Fin D.components) (Fin r × Fin 2)
      ((F u).nativeAlgebra qAt[u]) ((F u).nativeGeometry qAt[u]) := by
    intro y
    have hAxes := (F u).downstairsCut_eq_projectedSideAxes qAt[u] (Γ u).val (cut u)
      (fun i => (hAxis u i).2.1) (fun i => (hAxis u i).2.2)
    exact (F u).actual_prescribed_two_closed_piece_germs qAt[u] (Γ u).val (cut u)
      (hDeck u) (hP u) hAxes (hSimple u) root y
  obtain ⟨T,hT,hMatch,hDeckT⟩ := exists_actual_reference_moving_regluing_from_closed_homeomorphs
    F hρ hF σ hσ q root hPaths hGerms s t H hM G₀ hG₀ p hp hGerm
  refine ⟨T,hT,hDeckT,fun i a => ?_⟩
  let c := D.edgeVertex (i,1)
  let y := q c s • conjugateAxis ((F s).frame i 1) a
  have hy : y ∈ closure (((F s).nativeGeometry qAt[s]).interior c) := by
    change y ∈ closure (placedInterior (ρ := ρ s) qAt[s] c)
    rw [placedInterior_closure]
    exact (F s).placedAxis_subset_closedCore qAt[s] (i,1) ⟨_,mem_range_self a,rfl⟩
  exact (hMatch c hy).trans (hM.sideOne i a)

/-- The varying positive lengths and phases give the ambient marking
for the exact comparison of original based deck groups. -/
theorem exists_actual_prescribed_moving_length_ambient_marking
    (stock : ∀ c, ReferencePants (Rᵥ c) (Pᵥ c) (D.genus c))
    (hRoot : q root = 1)
    (hFrame : ∀ t i j, prescribedReferenceCuffDeck D (x t) Pᵥ (ρ t) i j ^ (F t).sign i j =
      physicalAxisTranslation ((F t).frame i j) ((x t).val i))
    (s t : X) :
    ∃ H : ℍ ≃ₜ ℍ, IsotopicToIdentity H ∧
      ∀ (a : DeckAt[s]) y, H (a.val • y) = (E[s;t] a).val • H y := by
  obtain ⟨H,hH,hAct,_⟩ := exists_actual_prescribed_moving_length_ambient_marking_with_axes
    F hρ hF σ hσ q root hPaths stock hRoot hFrame s t
  exact ⟨H,hH,hAct⟩

/-- The same moving exact word identifies the original marked peripheral
systems and all parabolic elements of the two actual cofinite parents. -/
theorem actual_prescribed_moving_length_parabolics
    (s t : X) (Γ Λ : SurfaceGroup) (P : PeripheralSystem Γ n) (Q : PeripheralSystem Λ n)
    (hΓ : Deck Γ = DeckAt[s]) (hΛ : Deck Λ = DeckAt[t])
    (hP : ∀ j, (P.generator j : PSL2) = placedCuspDeck (ρ := ρ s) qAt[s] j)
    (hQ : ∀ j, (Q.generator j : PSL2) = placedCuspDeck (ρ := ρ t) qAt[t] j) :
    let e := (MulEquiv.subgroupCongr hΓ).trans ((E[s;t]).trans (MulEquiv.subgroupCongr hΛ.symm))
    (∀ j, e (P.generator j) = Q.generator j) ∧
      ∀ d : Deck Γ, IsParabolicPSL (d : PSL2) ↔ IsParabolicPSL (e d : PSL2) := by
  intro e
  have hGen (j : Fin n) : e (P.generator j) = Q.generator j := by
    let b := (MulEquiv.subgroupCongr hΓ) (P.generator j)
    have hb : b = movingPlacedCusp F q s j := Subtype.ext (hP j)
    apply Subtype.ext
    change (E[s;t] b).val = (Q.generator j : PSL2)
    rw [hb,referenceLengthGraphBetween_moving_cusp]
    exact (hQ j).symm
  refine ⟨hGen,fun d => ?_⟩
  rw [P.complete d,Q.complete (e d)]
  constructor
  · rintro ⟨j,b,z,hz,hd⟩
    exact ⟨j,e b,z,hz,by rw [hd,map_mul,map_mul,map_zpow,map_inv,hGen]⟩
  · rintro ⟨j,b,z,hz,hd⟩
    refine ⟨j,e.symm b,z,hz,?_⟩
    apply e.injective
    rwa [map_mul,map_mul,map_inv,map_zpow,MulEquiv.apply_symm_apply,hGen]

/-- The continuous moving graph realizes the original fully marked
cofinite family from its given based marked starting surface. -/
theorem exists_actual_prescribed_marked_moving_cofinite_graph
    (stock : ∀ c, ReferencePants (Rᵥ c) (Pᵥ c) (D.genus c))
    (hRoot : q root = 1)
    (hFrame : ∀ t i j, prescribedReferenceCuffDeck D (x t) Pᵥ (ρ t) i j ^ (F t).sign i j =
      physicalAxisTranslation ((F t).frame i j) ((x t).val i))
    (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val n)
    (s : X) (e : Deck R.val ≃* DeckAt[s])
    (H : ℍ ≃ₜ ℍ) (hH : IsotopicToIdentity H)
    (hBase : ∀ (a : Deck R.val) z, H ((a : PSL2) • z) = (e a).val • H z)
    (hCusp : ∀ i : Fin n, ∃ b : DeckAt[s],
      e (P.generator i) = b * movingPlacedCusp F q s i * b⁻¹ ∨
      e (P.generator i) = b * (movingPlacedCusp F q s i)⁻¹ * b⁻¹) :
    ∃ f : X → FN.MarkedRepresentation P, Continuous f ∧
      ∀ t, (f t).val = continuousReferenceLengthRepresentation F hρ hF σ hσ q R
        root hPaths s e t :=
  exists_actual_marked_continuous_cofinite_graph F hρ hF σ hσ q root hPaths
    R P hRoot s e H hH hBase hCusp
    (exists_actual_prescribed_moving_length_ambient_marking F hρ hF σ hσ q root hPaths stock
      hRoot hFrame s)

end WP.V5.Stage1.DisjointCarriers.ReferencePantsGraphFrames
