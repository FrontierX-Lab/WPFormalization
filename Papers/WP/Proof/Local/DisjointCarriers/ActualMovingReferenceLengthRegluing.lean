import Papers.WP.Proof.Local.DisjointCarriers.ContinuousReferencePantsGraph
import Papers.WP.Proof.Local.DisjointCarriers.ReferenceLengthClosedSeamCrossing
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ClosedSeamHomeomorphism
import Papers.WP.Proof.Local.DisjointCarriers.ReferencePantsGraphClosedCore
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalOrientedLiftGerm

/-! Pointwise reglue the varying physical pieces with the same moving
graph word, maintaining the positive orientation of the given piece germs. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Filter Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers.ReferencePantsGraphFrames

open WP WP.External WP.External.HyperbolicPacking WP.V5.GenuineChildCut
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.CoreCover WP.V5.Local.BorderedSource WP.V5.Local.MarkedReference
open WP.Topology.PlaneIsotopy
open WP.Geometry.HyperbolicModel.Axial GraphSeam

/-- Every point has a neighborhood covered by at most two closed pieces
translated by the exact developed deck group. -/
def ReferenceClosedChamberGerms {V E : Type*} {J : GraphSeam.Algebra V E PSL2}
    (p : GraphSeam.Geometry J ℍ) : Prop :=
  ∀ z : ℍ, ∃ (a b : V) (j k : GraphSeam.generated J),
    (Homeomorph.smul j.val) '' closure (p.interior a) ∪
      (Homeomorph.smul k.val) '' closure (p.interior b) ∈ 𝓝 z

variable {n r : ℕ} {D : MulticurveCutData n r}
  {R : Fin D.components → CofiniteSurfaceGroup}
  {P : ∀ c, PeripheralSystem (R c).val (D.boundaryCount c)}
  {X : Type*} [TopologicalSpace X] {x : X → PositiveLengths r}
  {ρ : ∀ t c, BorderedWP.MarkedRepresentation (P c) (D.boundaryLengths (x t).val c)}
  {τ : X → Fin r → ℝ}
  (F : ∀ t, ReferencePantsGraphFrames D (x t) P (ρ t) (τ t))
  (hρ : ∀ c (a : Deck (R c).val),
    Continuous fun t => (ρ t c).val.hom a)
  (hF : ∀ e, Continuous fun t => (F t).motion e)
  (σ : Fin r × Fin 2 → ℤ) (hσ : ∀ t e, (F t).sign e.1 e.2 = σ e)
  (q : Fin D.components → C(X, PSL2))

local notation "Q[" t "]" => (fun c => q c t)
local notation "A₀" => continuousReferenceLengthAlgebra F hρ hF σ hσ q
local notation "B[" t "]" => (F t).nativeAlgebra Q[t]
local notation "G[" t "]" => (F t).nativeGeometry Q[t]
local notation "K[" t ";" c "]" => closure ((G[t]).interior c)
local notation "V[" e "]" => D.edgeVertex e
local notation "L[" t ";" e ";" a "]" => (q (V[e]) t • conjugateAxis ((F t).frame e.1 e.2) a)
local notation "U[" t ";" c ";" a "]" => (q c t * (ρ t c).val.hom a * (q c t)⁻¹)

variable (root : Fin D.components)
  (hPaths : ∀ a b, ∃ z : Word (continuousReferenceLengthAlgebra F hρ hF σ hσ q) a b, z.eval = 1)

local notation "m[" t "]" => continuousReferenceLengthEquiv F hρ hF σ hσ q root hPaths t

/-- Two developed groups are compared by evaluation of the same
continuous marked words in their actual raw coordinate frames. -/
def referenceLengthGraphBetween (s t : X) : generated B[s] ≃* generated B[t] :=
  (m[s]).symm.trans (m[t])

/-- The same marked vertex word has its own evaluated holonomy at both parameters. -/
theorem referenceLengthGraphBetween_vertex (s t : X) (c : Fin D.components)
    (d : Deck (R c).val) :
    let g : (B[s]).group c := ⟨U[s;c;d],⟨_,⟨d,rfl⟩,rfl⟩⟩
    (referenceLengthGraphBetween F hρ hF σ hσ q root hPaths s t
      (vertexInGenerated c g) : PSL2) = U[t;c;d] := by
  let f := continuousReferenceVertex hρ q c d
  let u : generated (A₀) :=
    ⟨f,Subgroup.subset_closure (Or.inl ⟨c,⟨d,rfl⟩⟩)⟩
  have he : (m[s]).symm (vertexInGenerated c ⟨U[s;c;d],⟨_,⟨d,rfl⟩,rfl⟩⟩) = u := by
    apply (m[s]).injective
    rw [MulEquiv.apply_symm_apply]
    exact Subtype.ext rfl
  change ((m[t]) ((m[s]).symm (vertexInGenerated c ⟨U[s;c;d],⟨_,⟨d,rfl⟩,rfl⟩⟩)) : PSL2) = _
  rw [he]
  rfl

private theorem referenceLengthGraphBetween_transition (s t : X) (e : Fin r × Fin 2) :
    (referenceLengthGraphBetween F hρ hF σ hσ q root hPaths s t
      (seamInGenerated (A := B[s]) e) : PSL2) = (B[t]).transition e := by
  let u := seamInGenerated (A := A₀) e
  have he : (m[s]).symm (seamInGenerated (A := B[s]) e) = u := by
    apply (m[s]).injective
    rw [MulEquiv.apply_symm_apply]
    apply Subtype.ext
    obtain ⟨i,j⟩ := e
    fin_cases j <;> rfl
  change ((m[t]) ((m[s]).symm (seamInGenerated (A := B[s]) e)) : PSL2) = _
  rw [he]
  obtain ⟨i,j⟩ := e
  fin_cases j <;> rfl

/-- The literal directed seam is represented by the same continuous word
at the two physical parameters. -/
theorem referenceLengthGraphBetween_seam (s t : X) (e : Fin r × Fin 2) :
    (referenceLengthGraphBetween F hρ hF σ hσ q root hPaths s t
      (seamInGenerated (A := B[s]) e) : PSL2) = (B[t]).transition e :=
  referenceLengthGraphBetween_transition F hρ hF σ hσ q root hPaths s t e

variable (s t : X) (M : Fin D.components → ℍ → ℍ)

/-- An actual map on each closed original piece retains its based vertex
word and the exact arclength transport on both directed incidences. -/
structure MovingReferencePieceMaps : Prop where
  continuous : ∀ c, ContinuousOn (M c) K[s;c]
  mapsTo : ∀ c, MapsTo (M c) K[s;c] K[t;c]
  vertex : ∀ c (d : Deck (R c).val)
      z, z ∈ K[s;c] → M c (U[s;c;d] • z) = U[t;c;d] • M c z
  sideZero : ∀ (e : Fin r) (a : ℝ), M (V[(e,0)]) L[s;(e,0);a] =
    L[t;(e,0);((x t).val e / (x s).val e) * a]
  sideOne : ∀ (e : Fin r) (a : ℝ), M (V[(e,1)]) L[s;(e,1);a] =
    L[t;(e,1);((x t).val e / (x s).val e) * a + τ t e - ((x t).val e / (x s).val e) * τ s e]

private theorem exists_reference_moving_length_closed_map
    (hGerms : ∀ u : X, @ReferenceClosedChamberGerms (Fin D.components) (Fin r × Fin 2)
      ((F u).nativeAlgebra (fun c => q c u)) ((F u).nativeGeometry (fun c => q c u)))
    (hM : MovingReferencePieceMaps F q s t M) :
    let G := referenceLengthGraphBetween F hρ hF σ hσ q root hPaths s t
    ∃ f : ℍ → ℍ,
      (∀ (c : Fin D.components) (j : generated B[s]) (z : ℍ), z ∈ K[s;c] →
        f (j.val • z) = (G j).val • M c z) ∧
      ∀ (j : generated B[s]) (z : ℍ), f (j.val • z) = (G j).val • f z := by
  intro i
  let m := (generated B[t]).subtype.comp i.toMonoidHom
  have hCover (z : ℍ) :
      ∃ (a : Fin D.components) (j : generated B[s]) (p : ℍ), p ∈ K[s;a] ∧ j.val • p = z := by
    obtain ⟨a,b,j,k,hG⟩ := hGerms s z
    rcases mem_of_mem_nhds hG with ⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩
    · exact ⟨a,j,p,hp,rfl⟩
    · exact ⟨b,k,p,hp,rfl⟩
  refine exists_equivariant_closed_regluing (G[s]) m M ((F s).nativeClosedHalfplaneSeparation Q[s])
    (continuous_reference_length_identity_paths F hρ hF σ hσ q hPaths s) ?_ ?_ hCover
  · intro c k z hz
    obtain ⟨_,⟨d,rfl⟩,hd⟩ := Subgroup.mem_map.mp k.property
    have hk : (⟨U[s;c;d],⟨_,⟨d,rfl⟩,rfl⟩⟩ : (B[s]).group c) = k := Subtype.ext hd
    rw [← hk]
    change M c (U[s;c;d] • z) =
      (i (vertexInGenerated (A := B[s]) c ⟨U[s;c;d],⟨_,⟨d,rfl⟩,rfl⟩⟩)).val • M c z
    rw [referenceLengthGraphBetween_vertex F hρ hF σ hσ q root hPaths s t c d]
    exact hM.vertex c d z hz
  · intro e z hz hw
    change M (V[e]) ((F s).directed Q[s] e • z) =
      (i (seamInGenerated (A := B[s]) e)).val • M (V[(e.1,e.2.rev)]) z
    rw [referenceLengthGraphBetween_transition F hρ hF σ hσ q root hPaths s t e]
    apply variable_length_directed_closed_crossings (F s) (F t) Q[s] Q[t] M hM.sideZero hM.sideOne
    · rwa [placedClosedCore,← placedInterior_closure (ρ := ρ s) Q[s]]
    · rwa [placedClosedCore,← placedInterior_closure (ρ := ρ s) Q[s]]

/-- Compatible actual moving piece maps give a positive ambient plane
homeomorphism, equivariant for the same exact evaluated deck words. -/
theorem exists_actual_reference_moving_length_regluing
    (hGerms : ∀ u : X, @ReferenceClosedChamberGerms (Fin D.components) (Fin r × Fin 2)
      ((F u).nativeAlgebra (fun c => q c u)) ((F u).nativeGeometry (fun c => q c u)))
    (N : Fin D.components → ℍ → ℍ)
    (hM : MovingReferencePieceMaps F q s t M) (hN : MovingReferencePieceMaps F q t s N)
    (hNM : ∀ c, EqOn (N c ∘ M c) id K[s;c]) (hMN : ∀ c, EqOn (M c ∘ N c) id K[t;c])
    (P₀ : ℍ ≃ₜ ℍ) (hP₀ : IsotopicToIdentity P₀)
    (z : ℍ) (hz : z ∈ (G[s]).interior root)
    (hGerm : ∀ᶠ y in 𝓝 z, M root y = P₀ y) :
    let E := referenceLengthGraphBetween F hρ hF σ hσ q root hPaths s t
    ∃ H : ℍ ≃ₜ ℍ, IsotopicToIdentity H ∧ (∀ c, EqOn H (M c) K[s;c]) ∧
      ∀ (j : generated B[s]) (z : ℍ), H (j.val • z) = (E j).val • H z := by
  let E := referenceLengthGraphBetween F hρ hF σ hσ q root hPaths s t
  obtain ⟨f,hf,hEquiv⟩ := exists_reference_moving_length_closed_map
    F hρ hF σ hσ q root hPaths s t M hGerms hM
  obtain ⟨g,hg,_⟩ := exists_reference_moving_length_closed_map
    F hρ hF σ hσ q root hPaths t s N hGerms hN
  have hg' (c : Fin D.components) (j : generated B[t]) (z : ℍ) (hz : z ∈ K[t;c]) :
      g (j.val • z) = (E.symm j).val • N c z := hg c j z hz
  obtain ⟨H,hH,hDeck⟩ := exists_closed_regluing_homeomorph (G[s]) (G[t]) E M N f g
    hM.continuous hN.continuous hM.mapsTo hN.mapsTo hNM hMN hf hg'
    (hGerms s) (hGerms t) hEquiv
  have hClosed (c : Fin D.components) : EqOn H (M c) K[s;c] := by
    intro z hz
    refine (hH z).trans ?_
    simpa only [Subgroup.coe_one,one_smul,map_one] using hf c 1 z hz
  have hOpen : IsOpen ((G[s]).interior root) :=
    (Homeomorph.smul (q root s)).isOpenMap _ isOpen_interior
  have hEq : ∀ᶠ y in 𝓝 z, (H.trans P₀.symm) y = y := by
    filter_upwards [hOpen.mem_nhds hz,hGerm] with y hy hyEq
    change P₀.symm (H y) = y
    rw [hClosed root (subset_closure hy),hyEq,P₀.symm_apply_apply]
  have hIso := plane_isotopicToIdentity_composition
    (isotopicToIdentity_of_eventuallyEq (H.trans P₀.symm) z hEq) hP₀
  have hCancel : (H.trans P₀.symm).trans P₀ = H :=
    Homeomorph.ext fun y => P₀.apply_symm_apply (H y)
  exact ⟨H,hCancel ▸ hIso,hClosed,hDeck⟩

end WP.V5.Stage1.DisjointCarriers.ReferencePantsGraphFrames
