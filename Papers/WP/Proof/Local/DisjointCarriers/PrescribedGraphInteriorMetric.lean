import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphGeometry

/-! The original child quotient and the sewn parent have the same metric
on small neighborhoods of the original child interior. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 300000
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BorderedWP WP.V5.Local.CoreCover
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.GenuineChildCut GraphSeam

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {A : HyperbolicCurveGeometry.{u,v,w} G} {B : AmbientRealization A}
  {hc : CompleteAmbient B} {S : SourceBundle B hc} {W₀ : ClassicalWPSource S}
  {n r : ℕ} {D : MulticurveCutData n r} {st : ∀ c, Stable (D.genus c) (D.boundaryCount c)}
  {x : PositiveLengths r}
  {ρ : ∀ c, PieceRepresentation W₀ D st x.val c} {τ : Fin r → ℝ}

namespace PrescribedGraphFrames

variable (F : PrescribedGraphFrames W₀ D st x ρ τ) (q : Fin D.components → PSL2)
  (Γ : SurfaceGroup)

local notation "Child[" c "]" => markedImage (ρ c)

/-- On a ball in the placed interior, every parent deck element that
could shorten the child quotient distance is already a child deck element. -/
theorem orbitDistance_placed_child_of_ball
    (hDeck : Deck Γ = GraphSeam.generated (F.nativeAlgebra q))
    (hPaths : ∀ a b : Fin D.components, ∃ w : Word (F.nativeAlgebra q) a b, w.eval = 1)
    (c : Fin D.components)
    (z w : ℍ) (ε : ℝ) (hBall : Metric.ball (q c • z) ε ⊆ (F.nativeGeometry q).interior c)
    (hw : q c • w ∈ (F.nativeGeometry q).interior c) (hNear : dist (q c • z) (q c • w) < ε) :
    orbitDistance Γ (q c • z) (q c • w) = orbitDistance (Child[c]) z w := by
  have hMove (a : PSL2) : (MulAut.conj (q c)) a • (q c • w) = q c • (a • w) := by
    simp only [MulAut.conj_apply,mul_smul,inv_smul_smul]
  unfold orbitDistance
  apply le_antisymm
  · apply (Metric.le_infDist ⟨w,MulAction.mem_orbit_self w⟩).mpr
    intro y hy
    obtain ⟨a,rfl⟩ := MulAction.mem_orbit_iff.mp hy
    let g := (MulAut.conj (q c)) (a : PSL2)
    have hVertex : g ∈ (F.nativeAlgebra q).group c := ⟨a,a.property,rfl⟩
    let d : Deck Γ := ⟨g,hDeck.symm ▸ Subgroup.subset_closure (Or.inl ⟨c,hVertex⟩)⟩
    have hAt : d • (q c • w) = q c • (a • w) := hMove a
    calc
      _ ≤ dist (q c • z) (d • (q c • w)) :=
        Metric.infDist_le_dist_of_mem (MulAction.mem_orbit_iff.mpr ⟨d,rfl⟩)
      _ = dist z (a • w) := by rw [hAt]; exact (isometry_smul ℍ (q c)).dist_eq _ _
  · apply (Metric.le_infDist ⟨q c • w,MulAction.mem_orbit_self (q c • w)⟩).mpr
    intro y hy
    obtain ⟨d,rfl⟩ := MulAction.mem_orbit_iff.mp hy
    by_cases hSmall : dist (q c • z) (d • (q c • w)) < ε
    · have hInside := hBall (by rw [Metric.mem_ball,dist_comm]; exact hSmall)
      have hIn : (d : PSL2) ∈ GraphSeam.generated (F.nativeAlgebra q) := hDeck ▸ d.property
      obtain ⟨a,ha,hEq⟩ := (GraphSeam.ambient_interior_return (F.nativeGeometry q) hPaths hIn hw hInside).2
      let b : Deck (Child[c]) := ⟨a,ha⟩
      have hAt : d • (q c • w) = q c • (b • w) := by
        change (d : PSL2) • (q c • w) = q c • (a • w)
        change (MulAut.conj (q c)) a = (d : PSL2) at hEq
        rw [← hEq]
        exact hMove a
      rw [hAt,(isometry_smul ℍ (q c)).dist_eq]
      exact Metric.infDist_le_dist_of_mem (MulAction.mem_orbit_iff.mpr ⟨b,rfl⟩)
    · have hId : Metric.infDist z (MulAction.orbit (Deck (Child[c])) w) ≤ dist z w :=
        Metric.infDist_le_dist_of_mem (MulAction.mem_orbit_self w)
      rw [← (isometry_smul ℍ (q c)).dist_eq z w] at hId
      exact hId.trans (hNear.le.trans (le_of_not_gt hSmall))

/-- In a neighborhood of each original interior lift, the placement
preserves the quotient distance for every pair of projected points. -/
theorem exists_placed_child_quotientDistance_neighborhood
    (hDeck : Deck Γ = GraphSeam.generated (F.nativeAlgebra q))
    (hPaths : ∀ a b : Fin D.components, ∃ w : Word (F.nativeAlgebra q) a b, w.eval = 1)
    (c : Fin D.components)
    (o : ℍ) (ho : o ∈ interior (coreDomain (ρ c).val.hom.range)) :
    ∃ δ > 0, ∀ z ∈ Metric.ball o δ, ∀ w ∈ Metric.ball o δ,
      quotientDistance Γ (projection Γ (q c • z)) (projection Γ (q c • w)) =
        quotientDistance (Child[c]) (projection (Child[c]) z) (projection (Child[c]) w) := by
  have hOpen : IsOpen ((F.nativeGeometry q).interior c) :=
    (Homeomorph.smul (q c)).isOpenMap _ isOpen_interior
  obtain ⟨ε,hε,hBall⟩ := Metric.isOpen_iff.mp hOpen _ ⟨o,ho,rfl⟩
  refine ⟨ε/3,by positivity,?_⟩
  intro z hz w hw
  have hz' : dist (q c • z) (q c • o) < ε/3 := by
    rw [(isometry_smul ℍ (q c)).dist_eq]
    exact hz
  have hw' : dist (q c • w) (q c • o) < ε/3 := by
    rw [(isometry_smul ℍ (q c)).dist_eq]
    exact hw
  have hwIn : q c • w ∈ (F.nativeGeometry q).interior c := hBall (lt_trans hw' (by linarith))
  have hSub : Metric.ball (q c • z) (2*ε/3) ⊆ (F.nativeGeometry q).interior c := by
    intro y hy
    apply hBall
    change dist y (q c • o) < ε
    have hT := dist_triangle y (q c • z) (q c • o)
    have hY : dist y (q c • z) < 2*ε/3 := hy
    linarith
  have hNear : dist (q c • z) (q c • w) < 2*ε/3 := by
    have hT := dist_triangle (q c • z) (q c • o) (q c • w)
    rw [dist_comm (q c • o) (q c • w)] at hT
    linarith
  simpa only [quotientDistance_projection] using
    F.orbitDistance_placed_child_of_ball q Γ hDeck hPaths c z w (2*ε/3) hSub hwIn hNear

end PrescribedGraphFrames
end WP.V5.Stage1.DisjointCarriers
