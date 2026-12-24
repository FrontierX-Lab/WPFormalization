import Papers.WP.Proof.External.ShortSupportingPieceGeometry
import Mathlib.Logic.Relation

/-! Literal complete geodesic lines, their intersection chains, and isometry
transport. No carrier, counting or probabilistic conclusion is a field. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set Topology
open scoped UpperHalfPlane Classical
namespace WP.V5.Local.ClusterHulls
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry

abbrev LineFamily := Set (Set ℍ)
def IsLine (L : Set ℍ) : Prop := ∃ a : ℝ → ℍ, Isometry a ∧ range a = L
def lineUnion (A : LineFamily) : Set ℍ := ⋃ L ∈ A, L
def IntersectionConnected (A : LineFamily) : Prop :=
  ∀ L ∈ A, ∀ K ∈ A, Relation.ReflTransGen
    (fun L K => L ∈ A ∧ K ∈ A ∧ (L ∩ K).Nonempty) L K

def moveFamily (e : ℍ ≃ᵢ ℍ) (A : LineFamily) : LineFamily :=
  (fun L : Set ℍ => e '' L) '' A

theorem isLine_image (e : ℍ ≃ᵢ ℍ) {L : Set ℍ} (hL : IsLine L) : IsLine (e '' L) := by
  obtain ⟨a, ha, rfl⟩ := hL
  exact ⟨fun t => e (a t), e.isometry.comp ha, by
    ext x
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨a t, mem_range_self t, rfl⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact mem_range_self t⟩

theorem lineUnion_move (e : ℍ ≃ᵢ ℍ) (A : LineFamily) :
    lineUnion (moveFamily e A) = e '' lineUnion A := by
  ext x
  simp only [lineUnion, moveFamily, mem_iUnion, mem_image]
  constructor
  · rintro ⟨_, ⟨L, hL, rfl⟩, y, hy, rfl⟩
    exact ⟨y, ⟨L, hL, hy⟩, rfl⟩
  · rintro ⟨y, ⟨L, hL, hy⟩, rfl⟩
    exact ⟨e '' L, ⟨L, hL, rfl⟩, y, hy, rfl⟩

theorem intersectionConnected_move (e : ℍ ≃ᵢ ℍ) {A : LineFamily}
    (hA : IntersectionConnected A) : IntersectionConnected (moveFamily e A) := by
  rintro _ ⟨L, hL, rfl⟩ _ ⟨K, hK, rfl⟩
  exact Relation.ReflTransGen.lift (r := fun U V => U ∈ A ∧ V ∈ A ∧ (U ∩ V).Nonempty)
    (fun U : Set ℍ => e '' U) (by
    rintro U V ⟨hU, hV, x, hxU, hxV⟩
    exact ⟨⟨U, hU, rfl⟩, ⟨V, hV, rfl⟩, e x, ⟨x, hxU, rfl⟩, ⟨x, hxV, rfl⟩⟩) L K (hA L hL K hK)

end WP.V5.Local.ClusterHulls
