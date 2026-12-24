import Papers.WP.Proof.Local.ConformalWitness.CompactTopology.Exhaustion
import Papers.WP.Proof.Topology.StandardOrientableGenus

/-! A given actual compact geometric surface pair is transported, with all
points and boundary points, into a genuine finite deck-gluing model. -/

noncomputable section

open Set Topology
open scoped UpperHalfPlane

namespace WP.V5.Local.ConformalWitness.Handles

open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.Compact
open WP.V5.Local.ConformalWitness.CompactTopology
open WP.Topology.StandardOrientable

/-- Transport the original geometric pair along the actual embedding's
range homeomorphism. The genus and boundary indices are unchanged. -/
def imagePairModel {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {B : Set X} {p b : ℕ} (E : PairModel X B p b) {f : X → Y} (hf : IsEmbedding f) :
    PairModel (range f) (hf.toHomeomorph '' B) p b where
  homeomorph := hf.toHomeomorph.symm.trans E.homeomorph
  mem_boundary_iff := by
    intro y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply] using
        (E.mem_boundary_iff x).mp hx
    · intro hy
      exact ⟨hf.toHomeomorph.symm y, (E.mem_boundary_iff _).mpr hy,
        hf.toHomeomorph.apply_symm_apply y⟩

theorem imagePairModel_point {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {B : Set X} {p b : ℕ} (E : PairModel X B p b) {f : X → Y} (hf : IsEmbedding f) (x : X) :
    (imagePairModel E hf).homeomorph (hf.toHomeomorph x) = E.homeomorph x := by
  exact congrArg E.homeomorph (hf.toHomeomorph.symm_apply_apply x)

theorem image_boundary_point {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (B : Set X) {f : X → Y} (hf : IsEmbedding f) (x : X) :
    hf.toHomeomorph x ∈ hf.toHomeomorph '' B ↔ x ∈ B := by
  constructor
  · rintro ⟨y, hy, he⟩
    exact hf.toHomeomorph.injective he ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- The SAME original compact subset and its given PairModel have a genuine
finite-window realization. No positive-genus existence conclusion is supplied
as a new interface or an extra hypothesis on the ambient group. -/
theorem compact_pair_window_model (Gamma : SurfaceGroup) {K : Set (OrbitSurface Gamma)}
    (hK : IsCompact K) {B : Set K} {p b : ℕ} (E : PairModel K B p b) :
    ∃ n : ℕ, ∃ F : K → WindowGluing Gamma (Metric.closedBall UpperHalfPlane.I (n : ℝ)) n,
      ∃ hF : IsEmbedding F,
        Nonempty (PairModel (range F) (hF.toHomeomorph '' B) p b) ∧
        (∀ x : K, (closedBallWindowHomeomorph Gamma n (F x)).val = x.val) ∧
        (∀ x : K, (imagePairModel E hF).homeomorph (hF.toHomeomorph x) = E.homeomorph x) ∧
        (∀ x : K, hF.toHomeomorph x ∈ hF.toHomeomorph '' B ↔ x ∈ B) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨n, F, hF, he⟩ :=
    exists_compact_embedding_lift Gamma (Subtype.val : K → OrbitSurface Gamma) IsEmbedding.subtypeVal
  exact ⟨n, F, hF, ⟨imagePairModel E hF⟩, he,
    imagePairModel_point E hF, image_boundary_point B hF⟩

end WP.V5.Local.ConformalWitness.Handles
