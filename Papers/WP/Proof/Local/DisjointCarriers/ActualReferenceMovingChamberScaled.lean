import Papers.WP.Proof.Local.DisjointCarriers.ActualReferenceMovingAmbientMarking
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.PrescribedChamberRetwistSubfamily
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCofiniteChamberPeriodicEnds

/-! Read the physical arclength rescaling on the actual retained walls
of the original moving graph, including varying positive exterior lengths. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers.ReferencePantsGraphFrames

open WP WP.External WP.External.HyperbolicPacking WP.V5.GenuineChildCut
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.CutNielsen WP.V5.BoundaryRelabelProposal GraphSeam
open WP.Geometry.HyperbolicModel.Axial

variable {n r : ℕ} {D : MulticurveCutData n r}
  {Rᵥ : Fin D.components → CofiniteSurfaceGroup}
  {Pᵥ : ∀ c, PeripheralSystem (Rᵥ c).val (D.boundaryCount c)}
  {X : Type*} [TopologicalSpace X] {x : X → PositiveLengths r}
  {ρ : ∀ t c, BorderedWP.MarkedRepresentation (Pᵥ c) (D.boundaryLengths (x t).val c)}
  {τ : X → Fin r → ℝ} (F : ∀ t, ReferencePantsGraphFrames D (x t) Pᵥ (ρ t) (τ t))
  (hρ : ∀ c (a : Deck (Rᵥ c).val), Continuous fun t => (ρ t c).val.hom a)
  (hF : ∀ e, Continuous fun t => (F t).motion e)
  (σ : Fin r × Fin 2 → ℤ) (hσ : ∀ t e, (F t).sign e.1 e.2 = σ e)
  (q : Fin D.components → C(X, PSL2)) (root : Fin D.components)
  (hPaths : ∀ a b, ∃ w : Word (continuousReferenceLengthAlgebra F hρ hF σ hσ q) a b, w.eval = 1)

local notation "Q[" t "]" => (fun c => q c t)
local notation "J[" t "]" => (F t).nativeAlgebra Q[t]
local notation "A[" t ";" i ";" u "]" =>
  q (D.edgeVertex (i, 1)) t • conjugateAxis ((F t).frame i 1) u
local notation "E[" s ";" t "]" => referenceLengthGraphBetween F hρ hF σ hσ q root hPaths s t

/-- The actual positive moving plane marking preserves retained chamber
stabilizers, and rescales arclength on each named wall by its true length ratio. -/
theorem actual_reference_moving_chamber_subfamily_scaled
    (stock : ∀ c, ReferencePants (Rᵥ c) (Pᵥ c) (D.genus c))
    (hRoot : q root = 1)
    (hFrame : ∀ t i j, prescribedReferenceCuffDeck D (x t) Pᵥ (ρ t) i j ^ (F t).sign i j =
      physicalAxisTranslation ((F t).frame i j) ((x t).val i))
    (s t : X) (Γ Λ : SurfaceGroup) (c₀ : Fin r → PSLAxis Γ) (c₁ : Fin r → PSLAxis Λ)
    (hΓ : Deck Γ = generated J[s]) (hΛ : Deck Λ = generated J[t])
    (hA : ∀ i, range (c₀ i).axis = (F s).placedAxis Q[s] (i, 1))
    (hB : ∀ i, range (c₁ i).axis = (F t).placedAxis Q[t] (i, 1))
    {k : ℕ} (ι : Fin k → Fin r) :
    let e := (MulEquiv.subgroupCongr hΓ).trans (E[s;t].trans (MulEquiv.subgroupCongr hΛ.symm))
    ∃ (H : ℍ ≃ₜ ℍ) (K : Vertex Γ (c₀ ∘ ι) ≃ Vertex Λ (c₁ ∘ ι)),
      IsotopicToIdentity H ∧
      (∀ (g : Deck Γ) (z : ℍ), H ((g : PSL2) • z) = (e g : PSL2) • H z) ∧
      (∀ i, H '' range (c₀ i).axis = range (c₁ i).axis) ∧
      (∀ i z w, z ∈ range (c₀ (ι i)).axis → w ∈ range (c₀ (ι i)).axis →
        dist (H z) (H w) = ((x t).val (ι i) / (x s).val (ι i)) * dist z w) ∧
      (∀ v, H '' componentRegion Γ (c₀ ∘ ι) v = componentRegion Λ (c₁ ∘ ι) (K v)) ∧
      ∀ v, (componentStabilizer Γ (c₀ ∘ ι) v).map e.toMonoidHom =
        componentStabilizer Λ (c₁ ∘ ι) (K v) := by
  dsimp only
  let e := (MulEquiv.subgroupCongr hΓ).trans (E[s;t].trans (MulEquiv.subgroupCongr hΛ.symm))
  obtain ⟨H,hH,hEquiv,hPhase⟩ := exists_actual_prescribed_moving_length_ambient_marking_with_axes
    F hρ hF σ hσ q root hPaths stock hRoot hFrame s t
  have hAct (g : Deck Γ) (z : ℍ) : H ((g : PSL2) • z) = (e g : PSL2) • H z :=
    hEquiv (MulEquiv.subgroupCongr hΓ g) z
  have hs (i : Fin r) : range (c₀ i).axis = range (fun a : ℝ => A[s;i;a]) := by
    rw [hA,placedAxis,← range_comp]
    rfl
  have ht (i : Fin r) : range (c₁ i).axis = range (fun a : ℝ => A[t;i;a]) := by
    rw [hB,placedAxis,← range_comp]
    rfl
  have hWall (i : Fin r) : H '' range (c₀ i).axis = range (c₁ i).axis := by
    rw [hs,ht]
    let d := (x t).val i / (x s).val i
    have hd : d ≠ 0 := (div_pos ((x t).property i) ((x s).property i)).ne'
    let b := τ t i - d * τ s i
    have hRead (a : ℝ) : H A[s;i;a] = A[t;i;d * a + b] := by
      rw [hPhase]
      congr 2
      dsimp [b,d]
      ring
    ext z
    constructor
    · rintro ⟨_,⟨a,rfl⟩,rfl⟩
      exact ⟨d * a + b,(hRead a).symm⟩
    · rintro ⟨a,rfl⟩
      let u := (a-b) / d
      have hu : d * u + b = a := by
        dsimp only [u]
        field_simp [hd]
        ring
      exact ⟨A[s;i;u],mem_range_self u,(hRead u).trans (congrArg (fun p => A[t;i;p]) hu)⟩
  obtain ⟨K,_,hK,hStab⟩ := original_wall_homeomorph_chambers_and_stabilizers c₀ c₁ H e hAct hWall ι
  refine ⟨H,K,hH,hAct,hWall,?_,hK,hStab⟩
  intro j z w hz hw
  rw [hs] at hz hw
  obtain ⟨a,rfl⟩ := hz
  obtain ⟨b,rfl⟩ := hw
  let k := (x t).val (ι j) / (x s).val (ι j)
  have hk : 0 < k := div_pos ((x t).property (ι j)) ((x s).property (ι j))
  rw [hPhase,hPhase]
  simp only [(isometry_smul ℍ (q (D.edgeVertex (ι j, 1)) t)).dist_eq,
    (isometry_conjugateAxis ((F t).frame (ι j) 1)).dist_eq,
    (isometry_smul ℍ (q (D.edgeVertex (ι j, 1)) s)).dist_eq,
    (isometry_conjugateAxis ((F s).frame (ι j) 1)).dist_eq,Real.dist_eq]
  change |k * a + τ t (ι j) - k * τ s (ι j) - (k * b + τ t (ι j) - k * τ s (ι j))| =
    k * |a - b|
  rw [show k * a + τ t (ι j) - k * τ s (ι j) - (k * b + τ t (ι j) - k * τ s (ι j)) =
    k * (a-b) by ring, abs_mul, abs_of_pos hk]

end WP.V5.Stage1.DisjointCarriers.ReferencePantsGraphFrames
