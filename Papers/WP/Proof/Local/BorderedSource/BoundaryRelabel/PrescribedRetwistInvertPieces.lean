import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.PrescribedRetwistDevelopingHomeomorphism

/-! The inverse maps of the literal closed piece homeomorphisms have
the opposite real seam parameters and the reverse vertex marking. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.GenuineChildCut WP.Geometry.HyperbolicModel.Axial GraphSeam

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {A : HyperbolicCurveGeometry.{u,v,w} G} {B : AmbientRealization A}
  {hc : CompleteAmbient B} {S : SourceBundle B hc} {W₀ : ClassicalWPSource S}
  {n r : ℕ} {D : MulticurveCutData n r} {st : ∀ c, Stable (D.genus c) (D.boundaryCount c)}
  {x : PositiveLengths r}
  {ρ : ∀ c, PieceRepresentation W₀ D st x.val c} {τ : Fin r → ℝ}

variable (F : PrescribedGraphFrames W₀ D st x ρ τ) (q : Fin D.components → C(Fin r → ℝ, PSL2))

local notation "X" => (Fin r → ℝ)
local notation "Q[" s "]" => (fun c => q c s)
local notation "F[" s "]" => (F.physicalRetwist s)
local notation "J[" s "]" => ((F[s]).nativeAlgebra Q[s])
local notation "P[" s "]" => ((F[s]).nativeGeometry Q[s])
local notation "K[" s ";" c "]" => closure ((P[s]).interior c)
local notation "V[" e "]" => D.edgeVertex e
local notation "L[" s ";" e ";" a "]" => (q (V[e]) s • conjugateAxis (F.frame e.1 e.2) a)
local notation "B[" s ";" c ";" a "]" => (q c s * a * (q c s)⁻¹)

private theorem named_placed_axis_mem_closed_core (s : X) (e : Fin r × Fin 2) (a : ℝ) :
    L[s;e;a] ∈ K[s;V[e]] := by
  have h : L[s;e;a] ∈ (F[s]).placedAxis Q[s] e := ⟨_,mem_range_self a,rfl⟩
  have h' := (F[s]).placedAxis_subset_closedCore Q[s] e h
  change L[s;e;a] ∈ closure (placedInterior (ρ := ρ) Q[s] (V[e]))
  rw [placedInterior_closure]
  exact h'

/-- Inverting the actual closed piece maps reverses the full marking,
including the shift of the original named second half-side. -/
theorem closed_retwist_piece_maps_inverse
    (s t : X) (M N : Fin D.components → ℍ → ℍ)
    (hM : F.ClosedRetwistPieceMaps q s t M)
    (hContN : ∀ c, ContinuousOn (N c) K[t;c]) (hMapN : ∀ c, MapsTo (N c) K[t;c] K[s;c])
    (hNM : ∀ c, EqOn (N c ∘ M c) id K[s;c]) (hMN : ∀ c, EqOn (M c ∘ N c) id K[t;c]) :
    F.ClosedRetwistPieceMaps q t s N := by
  refine ⟨hContN,hMapN,?_,?_,?_⟩
  · intro c a y hy
    let z := N c y
    have hz := hMapN c hy
    let j : (J[s]).group c := ⟨B[s;c;a.val],⟨a.val,a.property,rfl⟩⟩
    have hJ := Word.closed_core_preserved (P[s]) c j hz
    have hMY : M c z = y := hMN c hy
    have h := hM.vertex c a z hz
    rw [hMY] at h
    rw [← h]
    exact hNM c hJ
  · intro e a
    rw [← hM.sideZero e a]
    exact hNM _ (F.named_placed_axis_mem_closed_core q s (e,0) a)
  · intro e a
    let b := a+s e-t e
    have h := hM.sideOne e b
    rw [show b+t e-s e = a by dsimp only [b]; ring] at h
    rw [← h]
    exact hNM _ (F.named_placed_axis_mem_closed_core q s (e,1) b)

#print axioms closed_retwist_piece_maps_inverse

end WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames
